"""Eksport i niezależne sprawdzenie wszystkich świadków grafu, 28 celów i 9 kalibracji Wave 2.0."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("repo", type=Path)
parser.add_argument("--wszystkie-nazwane", action="store_true")
options = parser.parse_args()
repo = options.repo.resolve()
audit = Path(__file__).resolve().parent
graph = json.loads((repo / "proof_graph/proof_graph_ssot.json").read_bytes())
release_proof_log = (audit / "weryfikacja.log").read_text()
edge_names = [e["twierdzenie"] for e in graph["krawedzie"]]
goal_names = re.findall(r"^\s*\[OK\]\s+(\S+)", release_proof_log, re.M)
cal_names = re.findall(r"^\s*\[CAL\]\s+(\S+)", release_proof_log, re.M)
assert (len(set(edge_names)), len(set(goal_names)), len(set(cal_names))) == (129, 28, 9)
roots = list(dict.fromkeys(edge_names + goal_names + cal_names))
print(f"Wave 2.0: 129 świadków krawędzi, 28 twierdzeń Main, 9 kalibracji. Różnych korzeni: {len(roots)}", flush=True)
if options.wszystkie_nazwane:
    dump = json.loads((repo / "lean4/narzedzia/graf-aktualny-lean.json").read_bytes())
    all_names = [d["nazwa"] for key in ["twierdzenia", "zewnetrzne_twierdzenia"] for d in dump[key]]
    assert len(set(all_names)) == 2556
    roots = list(dict.fromkeys(roots + all_names))
    print(f"Dołączono wszystkie 2556 nazwanych deklaracji z eksportu wydania. Różnych korzeni: {len(roots)}", flush=True)
args = ["lake", "env", "leanexport", "TorusPhysics.Main", "LekcjaModulo", "--", *roots]
with tempfile.TemporaryFile() as output:
    subprocess.run(args, cwd=repo/"lean4", stdout=output, check=True)
    print(f"Rozmiar eksportu w bajtach: {output.tell()}", flush=True)
    output.seek(0)
    digest=hashlib.sha256()
    for chunk in iter(lambda: output.read(1024*1024), b""):
        digest.update(chunk)
    print("SHA-256 NDJSON:", digest.hexdigest(), flush=True)
    output.seek(0)
    result = subprocess.run(["lake", "env", "nanoda_bin", str(audit/"nanoda.json")],
                            cwd=repo/"lean4", stdin=output, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    print(result.stdout, end="")
    result.check_returncode()
    if not re.search(r"^Checked [1-9][0-9]* declarations with no errors$", result.stdout, re.M):
        raise SystemExit("Brak potwierdzenia pełnego sprawdzenia bez błędów.")
