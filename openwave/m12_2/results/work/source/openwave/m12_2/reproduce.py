"""Replay D4/D5 only and compare archived numbers and arrays with the design record."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_bytes())


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(root):
    expected = read(HERE / "design.json")
    record, report = root / "record", root / "analysis"
    summary = read(report / "verdict.json")
    require(summary["scope"] == "design" and summary["phase"] == "PASS", "invalid design outcome")
    require(summary["cases"] == {t: ["PASS", []] for t in ("D4", "D5")}, "wrong pair")
    require(summary["source_manifest_sha256"] == sha(root / "CODE.sha256")
            == read(HERE / "source_pins.json")["design"], "source inventory")
    require(summary["handoff_sha256"] == sha(record / "handoff.json"), "handoff")
    require(summary["rule_sha256"] == expected["decision_sha256"], "decision function")
    files = {f.relative_to(root).as_posix(): sha(f)
             for path in (record / "raw", report / "standalone") for f in path.rglob("*.npz")}
    require(len(files) == 38 and files.keys() == expected["arrays"].keys(), "missing or extra arrays")
    different = [name for name, h in files.items() if h != expected["arrays"][name]]
    print("Matching NPZ digests", len(files) - len(different), "of", len(files), flush=True)
    for tag in ("D4", "D5"):
        row = read(report / f"{tag}_summary.json")
        reference = expected["cases"][tag]
        measured = max(level["track"] for level in row["levels"].values())
        print(tag, "maximum full-state distance", measured,
              "BS endpoint", row["faults"]["BS"]["endpoint"],
              "BS first impulse gap", row["faults"]["BS"]["b1_gap"], flush=True)
        require(row == reference["summary"], "recorded design summary differs for " + tag)
        spectral = read(report / f"eigen_{tag}.json")["summary"]
        require(spectral["arrays_compared"] == 237 and spectral["issue_count"] == 0
                and spectral["all_counts_match"], "spectral audit coverage")
        require(spectral["max_absolute"] == reference["spectral_maximum"],
                "different independent audit maximum for " + tag)
    require(not different, "different NPZ bytes in " + ", ".join(sorted(different)))
    print("D4/D5 exact replay matched the stored design summaries and arrays.")


def main(root):
    if not (sys.flags.isolated and sys.flags.dont_write_bytecode and not sys.flags.optimize):
        raise SystemExit("use python3 -IB without optimization")
    sys.path.insert(0, str(HERE))
    from prepare import stage
    pin = stage(root, "design")
    require((root / "trial/phase.txt").read_bytes() == b"design\n", "design pair required")
    require({p.name for p in (root / "trial/inputs").iterdir()} == {"D4.csv", "D5.csv"},
            "unexpected design input")
    cmd = [sys.executable, "-IB", "trial/run.py"]
    subprocess.run([*cmd, "collect", "record", pin], cwd=root, check=True)
    anchor = sha(root / "record/handoff.json")
    subprocess.run([*cmd, "assess", "analysis", pin, "record", anchor], cwd=root, check=True)
    check(root)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -IB reproduce.py NEW_DIRECTORY")
    main(Path(sys.argv[1]).resolve())
