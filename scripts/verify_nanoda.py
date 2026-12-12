#!/usr/bin/env python3
"""Replay all theorem roots from the 2.6.0 additions, with their transitive closure.

From a built checkout run python3 scripts/verify_nanoda.py. Use --lean-root
to select a separate compiled tree and --output to save the evidence.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, tempfile
MODULES = (
    "TorusPhysics.Branch3_EmergentPhysics.PrimordialReconstruction",
    "TorusPhysics.Branch3_EmergentPhysics.PrimordialGeneration",
    "TorusPhysics.Branch2_CarryCollision.PastenFibre",
    "TorusPhysics.Branch2_CarryCollision.ConditionalComparisons",
)
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path, default=Path(__file__).resolve().parents[1]/"lean4")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--paper1", action="store_true", help="Replay the separate Paper 1 theorem group")
    args = parser.parse_args()
    ld = args.lean_root.resolve()
    dump_path = ld/"narzedzia/graf-aktualny-lean.json"
    d = json.loads(dump_path.read_bytes())
    modules = ("TorusPhysics.Branch1_CarryFree.SkolemSL2Z",) if args.paper1 else MODULES
    expected = [9] if args.paper1 else [13,44,6,16]
    roots = {mod: sorted(a["nazwa"] for a in d["twierdzenia"]
        if a["modul"] == mod and a["rodzaj"] == "twierdzenie") for mod in modules}
    if list(map(len,roots.values())) != expected:
        raise SystemExit("Unexpected theorem counts by module")
    names = sorted(n for group in roots.values() for n in group)
    if len(set(names)) != sum(expected):
        raise SystemExit("Invalid set of names")
    settings = dict(use_stdin=True, num_threads=2, permitted_axioms=AXIOMS,
                    unpermitted_axiom_hard_error=True, nat_extension=True,
                    string_extension=True, print_success_message=True, pp_output_path=os.devnull)
    with tempfile.TemporaryDirectory() as work:
        cfg = Path(work)/"nanoda.json"
        cfg.write_text(json.dumps(settings))
        with tempfile.TemporaryFile(dir=work) as f:
            subprocess.run(["lake","env","leanexport","LekcjaModulo","--",*names],
                           stdout=f,cwd=ld,check=True)
            size = f.tell()
            f.seek(0)
            h = hashlib.sha256()
            for chunk in iter(lambda: f.read(1024**2), b""):
                h.update(chunk)
            f.seek(0)
            result = subprocess.run(["lake","env","nanoda_bin",str(cfg)], cwd=ld, stdin=f,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    print(result.stdout.strip())
    ok = re.search(r"^Checked ([1-9][0-9]*) declarations with no errors$", result.stdout, re.M)
    if result.returncode or not ok:
        raise SystemExit("nanoda did not report success")
    data = dict(roots=roots, declarations=int(ok[1]), allowed_axioms=AXIOMS, export_bytes=size,
                export_sha256=h.hexdigest(), lean_dump_sha256=digest(dump_path),
                source_sha256={m:digest(ld/(m.replace(".", "/")+".lean")) for m in modules},
                toolchain=(ld/"lean-toolchain").read_text().strip(),
                tools={k:digest(Path(subprocess.check_output(["lake","env","which",k],text=True,cwd=ld).strip()))
                       for k in ("leanexport","nanoda_bin")})
    if args.output:
        args.output.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n")
    print(f"Verified the closure of {len(names)} assigned theorem roots. Export SHA-256 {h.hexdigest()}")

if __name__=="__main__":
    main()
