"""Rebuild the integrated module and replay its public declarations in nanoda."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

repo = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]
lean_dir = repo / "lean4"
module = "TorusPhysics.QuantumGravity"
subprocess.run(["lake", "-q", "--log-level=error", "build", module], cwd=lean_dir, check=True)

enumerator = """import TorusPhysics.QuantumGravity
import Lean
open Lean
#eval show MetaM Unit from do
  let env ← getEnv
  let mut names : Array String := #[]
  for (n, ci) in env.constants.toList do
    if (`TorusPhysics.QuantumGravity).isPrefixOf n && !n.isInternal && !n.isInternalDetail then
      match ci with
      | .thmInfo _ => names := names.push ("THM " ++ n.toString)
      | .defnInfo _ => names := names.push ("DEF " ++ n.toString)
      | _ => pure ()
  for line in names.qsort (· < ·) do IO.println line
"""
critical_names = (
    "supported_masses_entangle", "equal_area_clock_gap", "TidalCurvature.tidal_tendsto_atBot",
    "clock_entangles_in_window", "collinear_clock_witness", "finite_fringe_unbounded_radial_response",
    "radialLine_acceleration_tendsto_atTop", "mediator_entangles_plusPlus",
    "Radiation.same_full_radiation", "TensorMode.ordering_detectable",
    "TidalDetector.two_pulse_transition_weights",
)
with tempfile.TemporaryDirectory() as work:
    tmp = Path(work)
    script = tmp / "Enumerate.lean"
    script.write_text(enumerator, encoding="utf-8")
    run = subprocess.run(["lake", "env", "lean", str(script)], cwd=lean_dir,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if run.returncode:
        sys.exit(run.stdout)
    records = re.findall(r"^(THM|DEF) (TorusPhysics\.QuantumGravity\.[^\s]+)$", run.stdout, re.M)
    names = [name for kind, name in records]
    required = {module + "." + name for name in critical_names}
    if not required.issubset(names) or len(set(names)) != len(names):
        raise SystemExit("Invalid declaration list. Missing " + str(required.difference(names)))
    counts = {kind: sum(tag == kind for tag, _ in records) for kind in ("THM", "DEF")}
    print(f"Public declaration roots: {len(names)} (THM {counts['THM']} DEF {counts['DEF']})", flush=True)
    print("Permitted axioms: propext, Classical.choice, Quot.sound")
    for kind, name in sorted(records):
        print(kind, name)

    config = tmp / "nanoda.json"
    config.write_text(json.dumps({
        "use_stdin": True, "num_threads": 2,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True,
        "print_success_message": True, "pp_output_path": "/dev/null",
    }))

    with tempfile.TemporaryFile() as output:
        subprocess.run(["lake", "env", "leanexport", module, "--", *names],
                       cwd=lean_dir, stdout=output, check=True)
        print("Export bytes:", output.tell(), flush=True)
        output.seek(0)
        digest = hashlib.sha256()
        for block in iter(lambda: output.read(1024 * 1024), b""):
            digest.update(block)
        print("SHA256:", digest.hexdigest(), flush=True)
        output.seek(0)
        run = subprocess.run(["lake", "env", "nanoda_bin", str(config)], cwd=lean_dir,
                             stdin=output, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(run.stdout, end="")
        run.check_returncode()
        if not re.search(r"^Checked [1-9][0-9]* declarations with no errors$", run.stdout, re.M):
            raise SystemExit("Independent checker did not issue a success verdict")
