"""Try to break the decision tests, never the M12 solver.

Only four review files are copied into a fresh temporary directory.
A mutant counts as detected only for a verdict-test error, never a syntax error.
"""
from pathlib import Path
import tempfile
import subprocess
import sys

BASE = Path(__file__).resolve().parent
TRIALS = (
    ("swap priorities", '("PASS", "INCONCLUSIVE", "FAIL", "INVALID")',
                        '("PASS", "FAIL", "INCONCLUSIVE", "INVALID")'),
    ("ignore other case", 'return max(labels, key=PRIORITY.index, default="INVALID")',
                          'return next(iter(labels),"INVALID")'),
    ("floor is success", 'return "INCONCLUSIVE" if x <=', 'return "PASS" if x <='),
    ("floor excludes equality", 'if y <= FLOOR:', 'if y < FLOOR:'),
    ("floor hides large error", 'if x <= 4.5*FLOOR', 'if x <= 1e99'),
    ("low rate strict", 'if 3.5 <= float(x)', 'if 3.5 < float(x)'),
    ("high rate strict", '/float(y) <= 4.5', '/float(y) < 4.5'),
    ("step bound inclusive", 'elif m[k] >= limit:', 'elif m[k] > limit:'),
    ("weaker trajectory gate", 'track=3e-11', 'track=3e-7'),
    ("ignore second ratio", '[("6","12"),("12","24")]', '[("6","12")]'),
    ("ignore state order", 'rate(state.get("6"),state.get("12"))', '"PASS"'),
    ("weaken activation", 'k in LOW and v <= LOW[k]', 'k in LOW and v < LOW[k]'),
    ("weaken reference", 'k in HIGH and v >= HIGH[k]', 'k in HIGH and v > HIGH[k]'),
    ("ignore disarmed witness", 'or item["gap"] <= lim', ''),
    ("conduct no sign check", 'if signed and (not', 'if False and (not'),
    ("accept stale evidence", 'if rec.get(key) is not True:', 'if False:'),
    ("skip pin", 'if row.get("pin") != PINS[tag]:', 'if False:'),
    ("skip count", 'and v == int(n)+1', ''),
    ("ignore wrong maximum", 'and m["first"] > m["track"]:', 'and False:'),
    ("ignore trace maximum", 'and m["first"] > m["stages"]:', 'and False:'),
    ("ignore stage error", 'stages=3e-12', 'stages=3e-5'),
    ("ignore first impulse", 'b1=3e-12', 'b1=3e-5'),
    ("ignore second impulse", 'b2=3e-12', 'b2=3e-5'),
    ("weaken first split gap", 'b1_gap=1e-7', 'b1_gap=1e-20'),
    ("weaken second split gap", 'b2_gap=1e-7', 'b2_gap=1e-20'),
    ("ignore first split sign", 'b1_residual=3e-11', 'b1_residual=3e-5'),
    ("ignore second split sign", 'b2_residual=3e-11', 'b2_residual=3e-5'),
    ("ignore split endpoint", 'endpoint=3e-12', 'endpoint=3e-5'),
    ("ignore BS versus reference", 'and bs["reference"] >= LIMITS["first"]', 'and False'),
    ("accept borderline BS", 'bs["reference"] >= LIMITS["first"]', 'bs["reference"] > LIMITS["first"]'),
    ("blur activation error", 'm["gauge0"] >= 2e-11:', 'm["gauge0"] > 2e-11:'),
    ("ignore impossible gauge", 'and m["gauge0"] > m["gauge"]', 'and False'),
    ("drop partial observations", 'return obj if type(obj) is dict else {}',
                                  'return obj if exact_keys(obj, names) else {}'),
    ("ignore surplus cases", 'if not exact_keys(rows, PHASE[phase]):', 'if False:'),
)

def main():
    with tempfile.TemporaryDirectory() as name:
        sandbox = Path(name)
        for file in ("03_INPUTS.csv","04_INPUTS.py","05_VERDICT.py","06_TEST_DECISIONS.py"):
            (sandbox/file).write_bytes((BASE/file).read_bytes())
        def trial():
            return subprocess.run([sys.executable,"-I","-B","06_TEST_DECISIONS.py"],
                                  cwd=sandbox, capture_output=True, text=True, timeout=30)
        initial = trial()
        if initial.returncode or "Total:" not in initial.stdout:
            raise SystemExit("Unmodified decision tests did not finish")
        p = sandbox/"05_VERDICT.py"
        clean = p.read_text(encoding="utf-8")
        for label, src, dst in TRIALS:
            if clean.count(src) != 1:
                raise SystemExit("Changed target: "+label)
            variant = clean.replace(src,dst)
            compile(variant,"<rule test>","exec")
            p.write_text(variant,encoding="utf-8")
            result = trial()
            if result.returncode == 0 or not result.stderr.strip().split("\n")[-1].startswith("ValueError: "):
                raise SystemExit("Undetected or unsupported rule change: "+label)
        print("Decision-rule mutations detected:",len(TRIALS),"/",len(TRIALS))
        print("Only static files and synthetic summaries were used. No field evolution.")
if __name__=="__main__":
    main()
