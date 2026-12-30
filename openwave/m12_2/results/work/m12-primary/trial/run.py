"""Offline driver. Each operation writes to a new directory and preserves failed jobs."""
from pathlib import Path
import json
import os
import re
import sys
import subprocess
import signal
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import locks as L

for key in L.THREADS:
    os.environ[key] = "1"

import build_variants

ROOT = L.HERE.parent
SRC = L.HERE.name


def rel(p):
    return Path(os.path.relpath(p,ROOT)).as_posix()


def scrub(data):
    text = data.decode("utf8",errors="backslashreplace")
    for path, replacement in ((str(ROOT),"<root>"),(sys.prefix,"<python>"),
                               (str(Path.home()),"<home>"),(os.environ.get("TMPDIR"),"<temp>/")):
        if path:
            text = text.replace(path,replacement)
    return text


def job(out, name, args):
    logs = out/"jobs"
    logs.mkdir(exist_ok=True)
    cmd = ["python","-I","-B","-u", *map(str,args)]
    start, tick = L.now(),time.perf_counter()
    print("START", name, start, flush=True)
    metadata = dict(start_utc=start,command=cmd,stdout=name+".stdout",stderr=name+".stderr")
    L.save(logs/(name+".start.json"),metadata)
    stdout,stderr = logs/metadata["stdout"],logs/metadata["stderr"]
    proc = None
    interrupted = False
    try:
        # Keep child output even if the coordinator is interrupted.
        with stdout.open("xb") as a, stderr.open("xb") as b:
            proc = subprocess.Popen([sys.executable,*cmd[1:]],cwd=ROOT,stdout=a,stderr=b)
            try:
                proc.wait()
            except BaseException:
                interrupted = True
                if proc.poll() is None:
                    proc.send_signal(signal.SIGINT)
                    try:
                        proc.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()
                raise
    finally:
        duration = time.perf_counter()-tick
        for path in (stdout,stderr):
            if path.exists():
                raw = path.read_bytes()
                safe = scrub(raw).encode()
                if safe != raw:
                    path.write_bytes(safe)
        code = proc.returncode if proc is not None else None
        L.save(logs/(name+".json"),dict(metadata,end_utc=L.now(),seconds=duration,
            exit_code=code,interrupted=interrupted,
            stdout_bytes=stdout.stat().st_size if stdout.exists() else None,
            stderr_bytes=stderr.stat().st_size if stderr.exists() else None))
    print("END",name,round(duration,3),code,flush=True)
    if code:
        print(stderr.read_text()[-2500:], file=sys.stderr)
        raise RuntimeError("job "+name+" failed")
    return stdout.read_text()


def registration():
    """Bind the external registration identifier to the run without querying a forge."""
    path = ROOT / "OPENWAVE_COMMIT"
    if L.PHASE == "design":
        L.check(not path.exists() and not path.is_symlink(), "unexpected registration in design")
        return None
    L.check(path.is_file() and not path.is_symlink(), "missing accepted registration")
    raw = path.read_bytes()
    L.check(re.fullmatch(rb"[0-9a-f]{40}\n", raw) and int(raw, 16), "invalid accepted registration")
    return raw[:-1].decode("ascii")


def static(out, pin):
    src = L.source_check(pin)
    env = L.environment()
    input_checks = {tag:L.input_proof(L.HERE/"inputs",tag) for tag in L.SHAPES}
    index = build_variants.verify()
    L.save(out/"preflight.json", dict(utc=L.now(),phase=L.PHASE,task_id="M12.2",
        accepted_at=registration(),
        source_manifest_sha256=pin,source_files=len(src),
        environment=env,inputs=input_checks,variant_index=index,solver_sha256=L.CORE,
        table_sha256=L.TABLE,rules_sha256=L.RULES))
    job(out,"preflight_tests",[SRC+"/preflight_tests.py"])
    tests = job(out,"decisions",[SRC+"/protocol/06_TEST_DECISIONS.py"])
    mutations = job(out,"decision_mutations",[SRC+"/protocol/07_TEST_MUTATIONS.py"])
    L.check("Total: 699" in tests and "34 / 34" in mutations, "numeric rule probes")
    print("Static checks complete.", L.PHASE, *L.SHAPES, flush=True)


def collect(out,pin):
    static(out,pin)
    raw = out/"raw"
    raw.mkdir()
    seals = {}
    for family,script in (("candidate","candidate.py"),("reference","taylor.py")):
        arm = raw/family
        arm.mkdir()
        reports = {}
        for tag in L.SHAPES:
            target = arm/tag
            L.source_check(pin)
            text = job(out,f"{family}_{tag}",[SRC+"/"+script,SRC+"/inputs",tag,rel(target)])
            info = json.loads(text,object_pairs_hook=L.unique)
            L.check(info["tag"] == tag and info["source_sha256"] == L.sha(L.HERE/script)
                    and info["input_sha256"] == L.PINS[tag] and info["output_sha256"] == L.files(target),
                    "producer report mismatch")
            if family == "candidate":
                L.check(info["core_sha256"] == L.CORE,"core hash")
            reports[tag] = info
        seal = out/(family+".json")
        L.save(seal,dict(created_utc=L.now(),family=family,source_manifest_sha256=pin,
                         reports=reports,assets=L.files(arm)))
        seals[family] = L.sha(seal)
        print("SEALED", family, seals[family], flush=True)
    L.source_check(pin)
    L.save(out/"handoff.json", dict(completed_utc=L.now(),seals=seals,
           source_manifest_sha256=pin,preflight_sha256=L.sha(out/"preflight.json"),
           job_files=L.files(out/"jobs")))
    print("HANDOFF",L.sha(out/"handoff.json"),flush=True)


def authorize(record,pin,anchor):
    L.source_check(pin)
    L.check(L.sha(record/"handoff.json") == anchor,"handoff anchor")
    hand = L.read(record/"handoff.json")
    L.check(hand["source_manifest_sha256"] == pin and hand["preflight_sha256"] == L.sha(record/"preflight.json")
            and hand["job_files"] == L.files(record/"jobs"),"preflight or job mismatch")
    pre = L.read(record/"preflight.json")
    L.check(pre["task_id"] == "M12.2" and pre["phase"] == L.PHASE
            and pre["accepted_at"] == registration(), "registration or phase mismatch")
    L.check(pre["environment"] == L.environment() and pre["source_manifest_sha256"] == pin
            and pre["variant_index"] == build_variants.verify(),"execution environment or edits")
    L.check(pre["inputs"] == json.loads(json.dumps({tag:L.input_proof(L.HERE/"inputs",tag)
                                                  for tag in L.SHAPES})),"input record")
    for name in ("preflight_tests","decisions","decision_mutations",
                 *(f"{family}_{tag}" for family in ("candidate","reference") for tag in L.SHAPES)):
        L.check(L.read(record/"jobs"/(name+".json"))["exit_code"] == 0,"prior job failure")
    L.check("Total: 699" in (record/"jobs/decisions.stdout").read_text() and
            "34 / 34" in (record/"jobs/decision_mutations.stdout").read_text(),"rule tests")
    L.check({p.name for p in (record/"raw").iterdir()} == {"candidate","reference"},"families")
    result = {}
    for kind in ("candidate","reference"):
        p = record/(kind+".json")
        L.check(hand["seals"][kind] == L.sha(p),"producer seal")
        r = L.read(p)
        L.check(r["source_manifest_sha256"] == pin and r["family"] == kind,"producer source")
        L.check(r["assets"] == L.files(record/"raw"/kind) and
                {p.name for p in (record/"raw"/kind).iterdir()} == set(L.SHAPES),"producer file set")
        result[kind] = {}
        for tag in L.SHAPES:
            report = r["reports"][tag]
            L.check(report["tag"] == tag and report["input_sha256"] == L.PINS[tag],"producer tag")
            L.check(report == L.read(record/"jobs"/(kind+"_"+tag+".stdout")),"job output")
            result[kind][tag] = report["output_sha256"]
    return result


def compare_standalone(record,out):
    import numpy as np
    from integrity import identity, LEVELS
    folder = out/"standalone"
    job(out,"standalone",[SRC+"/solver/openwave/m12/replay.py",rel(folder)])
    check = {}
    for tag in L.SHAPES:
        for m in LEVELS:
            item = folder/f"{tag}_m{m}.npz"
            with np.load(item,allow_pickle=False) as fresh, np.load(
                    record/"raw"/"candidate"/tag/f"C_m{m}.npz",allow_pickle=False) as first:
                L.check(set(fresh.files) == {"z","A","E","tag","n","h","rho_bar"}, "standalone keys")
                L.check(all(identity(first[k],fresh[k]) for k in fresh.files),"standalone differs")
                check[item.name] = {"sha256":L.sha(item),"byte_equal_arrays":len(fresh.files),
                                    "state_entries":sum(fresh[k].size for k in ("z","A","E")),
                                    "max_absolute":0.0,"max_relative":0.0,"nonzero_location":None}
    L.check(set(check) == {p.name for p in folder.iterdir()},"standalone output set")
    L.save(out/"standalone.json",check)


def assess(record,out,pin,anchor):
    authorize(record,pin,anchor)
    args = [rel(record),rel(out),pin,anchor]
    job(out,"reader",[SRC+"/grade.py",*args])
    for tag in L.SHAPES:
        job(out,"eigen_"+tag,[SRC+"/audit_eigen.py",SRC+"/inputs",rel(record/"raw"),tag,
                               rel(out/("eigen_"+tag+".json"))])
    if L.PHASE == "design":
        compare_standalone(record,out)
    authorize(record,pin,anchor)
    outcome = L.read(out/"verdict.json")
    L.check(outcome["scope"] == L.PHASE and set(outcome["cases"]) == set(L.SHAPES)
            and outcome["source_manifest_sha256"] == pin and outcome["handoff_sha256"] == anchor
            and outcome["rule_sha256"] == L.RULES, "verdict identity")
    print("NUMERICAL VERDICT",outcome["phase"],flush=True)
    L.save(out/"analysis.json",dict(completed_utc=L.now(),handoff_sha256=anchor,
                                   source_manifest_sha256=pin,assets=L.files(out)))


def main():
    if len(sys.argv) not in (4,6):
        raise SystemExit("run.py collect NEW_DIR SOURCE_PIN | run.py assess NEW_DIR SOURCE_PIN RECORD HANDOFF_PIN")
    mode, arg, pin, *extra = sys.argv[1:]
    L.check((mode,len(extra)) in (("collect",0),("assess",2)),"operation")
    L.check(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*",arg) is not None, "fresh sibling directory required")
    out = ROOT/arg
    out.mkdir()
    try:
        if mode == "collect":
            collect(out,pin)
        else:
            record,anchor = extra
            L.check(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*",record) is not None,"record name")
            assess(ROOT/record,out,pin,anchor)
            verdict = L.read(out/"verdict.json")["phase"]
            if verdict != "PASS":
                return {"INCONCLUSIVE": 2, "FAIL": 3, "INVALID": 4}[verdict]
    except BaseException as e:
        L.save(out/"incident.json",dict(outcome="INVALID",utc=L.now(),operation=mode,
               reason=scrub(repr(e).encode()),note="Retain partial evidence. No automatic rerun."))
        if mode == "assess" and "anchor" in locals():
            try:
                import partial
                L.save(out/"partial.json",partial.rescue(ROOT/record,pin,anchor))
            except Exception as block:
                L.save(out/"partial_blocked.json",dict(outcome="INVALID",utc=L.now(),
                    reason=scrub(repr(block).encode()),note="No unauthenticated data accepted"))
        raise


if __name__ == "__main__":
    sys.exit(main())
