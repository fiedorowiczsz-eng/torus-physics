"""After handoff, check the records, challenge the reader and run the archived verdict code."""
from pathlib import Path
import runpy
import sys
import json
import os

sys.path.insert(0,str(Path(__file__).resolve().parent))
import run as driver
import locks as L
import integrity
import measure
import witnesses
import numpy as np

rules = runpy.run_path(str(L.HERE/"protocol/05_VERDICT.py"))


def align():
    """The reader cannot silently choose other numeric thresholds or clocks."""
    thresholds = dict(first=measure.FIRST_LIMIT, stages=measure.STAGE_LIMIT,
                      b1=measure.IMPULSE_LIMIT, b2=measure.IMPULSE_LIMIT,
                      track=measure.TRACK_LIMIT,reverse=measure.RETURN_LIMIT,
                      gauge=measure.GAUGE_LIMIT, gauss=measure.GAUSS_LIMIT,
                      norm=measure.NORM_LIMIT)
    L.check(thresholds == rules["LIMITS"] and measure.FLOOR == rules["FLOOR"] and
            measure.REFERENCE_LIMIT == rules["HIGH"]["reference_gap"],"reader thresholds")
    L.check(measure.STEPS==integrity.LEVELS and measure.GRIDS==L.SHAPES and
            list(measure.STAGES)==integrity.STAGES and measure.MUTANTS==integrity.MUTANTS and
            measure.KAPPA==measure.LAMBDA==measure.CHARGE==0.5,"reader settings")
    L.check(measure.SCALE==1.001 and measure.ADD==1e-5 and len(list(measure._edits()))==40,
            "reader perturbations")


def trace_digest(data):
    return {(m,f,k):L.digest(x.tobytes()) for m,level in data.items()
            for f,arr in level.items() for k,x in arr.items()}


def structural_tests(tag, data, blob):
    """Additional isolated, post-hash checks on step metadata and execution records."""
    initial = integrity.clean_state(blob,tag)
    results = {}
    for name,arm,key,pos,value,reason in (
            ("time","C","h",(),0.0125,"tag or h"),
            ("order","C","n",2,4,"step schedule"),
            ("degree","R16","degree",(),12,"Taylor degree"),
            ("background","R12","rho_bar",(),0.,"initial background"),
            ("input","C","A",(0,0,0,0,0),0.,"start A"),
            ("label","C","tag",(),next(t for t in L.SHAPES if t != tag),"tag or h"),
            ("stage","C","stages",3,"Y","stages or axes"),
            ("axis","R12","axes",4,0,"stages or axes"),
            ("magnetic_before","C","B_before",(0,0,0,0,0),0.,"B snapshot identity"),
            ("magnetic_after","BS","B_after",(1,0,0,0,0),0.,"B snapshot identity"),
            ("force","R12","b",(0,0,0,0),100.,"reference force evidence"),
            ("integral","R12","Q",(5,0,0,0),100.,"reference integrated current evidence"),
            ("mutant_endpoint","X","trace_A",(-1,0,0,0,0),100.,"trace equality A"),
            ("fault","S2","fault",(),"X","mutant label")):
        arr = {k:v.copy() for k,v in data[6][arm].items()}
        arr[key][pos] = value
        observed = None
        try:
            integrity.inspect(arr,tag,6,arm,initial)
        except ValueError as exc:
            observed = str(exc)
        results[name] = dict(expected=reason,observed=observed,detected=reason == observed)
    return results


def grade(record,out,pin,anchor):
    align()
    seals = driver.authorize(record,pin,anchor)
    rows = {}
    for tag in L.SHAPES:
        folder = L.HERE/"inputs"
        raw = record/"raw"
        blob,data,inspect = integrity.load(folder,raw,tag,seals)
        before = trace_digest(data)
        L.save(out/(tag+"_integrity.json"),inspect)
        bad_files = integrity.challenges(folder,raw,tag,seals)
        bad_struct = structural_tests(tag,data,blob)
        L.save(out/(tag+"_storage_tests.json"),dict(files=bad_files,structure=bad_struct))
        row,extra = measure.analyze(tag,blob,data)
        L.save(out/(tag+"_diagnostics.json"),extra)
        L.save(out/(tag+"_witnesses.json"),witnesses.analyze(data))
        journal = out/(tag+"_edits.jsonl")
        with journal.open("x",encoding="utf-8") as stream:
            def checkpoint(entry):
                stream.write(json.dumps(entry,sort_keys=True,allow_nan=False)+"\n")
                stream.flush()
                os.fsync(stream.fileno())
            edited,details = measure.challenges(tag,blob,data,on_edit=checkpoint)
        L.check([json.loads(s) for s in journal.read_text().splitlines()] == details["edits"]
                and len(details["edits"]) == 40,"edit log integrity")
        L.save(out/(tag+"_numeric_tests.json"),details)
        L.check(before == trace_digest(data),"reader modified its original arrays")
        integrity.inventory(raw,tag,seals)
        receipts = row["receipts"]
        my_keys = {"source_and_inputs","schedule_and_arrays","precision","fault_injection_traces",
                   "deleted_reference","edited_input","swapped_case","missing_level",
                   "trace_coverage","trace_identity","refinement_comparison","scalar_challenges"}
        L.check(set(edited) == set(rules["RECEIPTS"])-my_keys,"numerical challenge coverage")
        receipts.update(edited)
        receipts.update({k:v["detected"] for k,v in bad_files.items() if k in rules["RECEIPTS"]})
        # Processing reaches here only after verifying the two seals, the runtime,
        # all shapes, execution records, byte comparisons and synthetic rule jobs.
        receipts.update(source_and_inputs=extra["starts_match"] and L.digest(blob)==L.PINS[tag],
                        schedule_and_arrays=all(v["detected"] for v in [*bad_files.values(),*bad_struct.values()]),
                        precision=True, fault_injection_traces=True, trace_coverage=True,
                        trace_identity=True,scalar_challenges=True)
        receipts["refinement_comparison"] = validate_refinement(row,extra,data)
        L.check(set(receipts)==set(rules["RECEIPTS"]), "incomplete receipts")
        rows[tag] = row
        L.save(out/(tag+"_summary.json"),row)
        print(tag,json.dumps(rules["case"](tag,row)),flush=True)
    label,findings = rules["assess"](L.PHASE,rows)
    L.save(out/"verdict.json",dict(phase=label,scope=L.PHASE,
                                   cases=findings,rule_sha256=L.RULES,
                                   source_manifest_sha256=pin,handoff_sha256=anchor))
    driver.authorize(record,pin,anchor)
    print(L.PHASE,label,flush=True)


def validate_refinement(row,extra,data):
    """Match both reported refinement tables to raw endpoints and the exact decision code."""
    report = extra["refinement"]
    changed = {}
    def dist(a,b):
        return max(float(np.max(np.abs(a[k][-1]-b[k][-1]))) for k in ("z","A","E"))
    for arm in ("C","R12"):
        tab = report[arm]
        e = {}
        for m in (6,12,24):
            k = str(m)
            obs = extra["levels"][k]["ordinary"]["snapshots"]
            e[m] = abs(obs[-1]["states"][arm]["H"]/obs[0]["states"][arm]["H"] - 1)
            if tab["energy"][k]["value"] != e[m]:
                return False
            if arm == "C" and row["levels"][k]["energy"] != e[m]:
                return False
        d = {m:dist(data[m][arm],data[2*m][arm]) for m in (6,12)}
        for m in d:
            if d[m] != tab["state_diff"][str(m)]["peak"]["value"]:
                return False
            if arm == "C" and row["state_diff"][str(m)] != d[m]:
                return False
        for key,x,y in (("energy_6_12",e[6],e[12]), ("energy_12_24",e[12],e[24]),
                        ("state_6_12",d[6],d[12])):
            want = {"x":x, "y":y, "ratio":x/y if y>rules["FLOOR"] else None,
                    "floor":rules["FLOOR"], "decision":rules["rate"](x,y)}
            if tab["pairs"][key] != want:
                return False
            changed[key] = (report["C"]["pairs"][key]["decision"] !=
                            report["R12"]["pairs"][key]["decision"])
    for m in (6,12,24):
        k = str(m)
        ep = report["endpoints"][k]
        diff = report["C"]["energy"][k]["value"]-report["R12"]["energy"][k]["value"]
        if (ep["candidate_gap"]["peak"]["value"] != dist(data[m]["C"],data[m]["R12"]) or
                ep["e_C_minus_e_R12"] != diff or ep["absolute_difference"] != abs(diff)):
            return False
    return (report["decision_changed"] == changed and
            report["sensitive_to_implementation"] is any(changed.values()))


if __name__ == "__main__":
    if len(sys.argv)!=5:
        raise SystemExit("Internal reader. Use run.py assess.")
    grade(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3],sys.argv[4])
