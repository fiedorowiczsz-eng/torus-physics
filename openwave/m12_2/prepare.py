"""Materialize a fresh M12.2 source tree. No field evolution or network access."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "m12"
PROTOCOL = HERE / "protocol"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(files):
    return "".join(f"{digest(blob)}  {k}\n" for k, blob in sorted(files.items())).encode()


def require(test, message):
    if not test:
        raise ValueError(message)


def folder(path):
    result = {}
    for p in path.iterdir():
        if p.name == "__pycache__" and p.is_dir() and not p.is_symlink():
            continue
        require(p.is_file() and not p.is_symlink(), "unexpected entry " + p.name)
        result[p.name] = p.read_bytes()
    return result


def sources(phase):
    """Select a pair without importing either evolution program."""
    tables = folder(PROTOCOL)
    inputs = runpy.run_path(str(PROTOCOL / "04_INPUTS.py"))
    rules = runpy.run_path(str(PROTOCOL / "05_VERDICT.py"))
    raw = tables["03_INPUTS.csv"]
    require(inputs["check"](raw) == 660 and inputs["PINS"] == rules["PINS"], "input pins")
    tags = rules["PHASE"][phase]
    head, *rows = raw.splitlines(keepends=True)
    trial = folder(HERE / "src")
    trial["phase.txt"] = (phase + "\n").encode()
    trial.update({"protocol/" + n: b for n, b in tables.items()})
    solver = folder(CORE)
    require(solver.pop("SHA256SUMS") == manifest(solver), "standalone source inventory")
    for tag in ("D4", "D5"):
        require(digest(solver.pop(tag + ".csv")) == rules["PINS"][tag], "development input")
    for tag in tags:
        data = head + b"".join(row for row in rows if row.startswith(tag.encode() + b","))
        require(digest(data) == inputs["PINS"][tag], "selected bytes " + tag)
        trial["inputs/" + tag + ".csv"] = solver[tag + ".csv"] = data
    # In a primary workspace only the loader's two labels and digests change.
    # No changes to the FFT source, numerical functions or thresholds.
    if phase == "primary":
        driver = solver["replay.py"]
        for old, new in zip(("D4", "D5"), tags, strict=True):
            for a, b in ((old, new), (rules["PINS"][old], rules["PINS"][new])):
                require(driver.count(a.encode()) == 1, "ambiguous loader binding")
                driver = driver.replace(a.encode(), b.encode())
        solver["replay.py"] = driver
    # The standalone documentation describes D replay at checkout, not the staged tree.
    del solver["README.md"]
    solver["SHA256SUMS"] = manifest(solver)
    trial.update({"solver/openwave/m12/" + n: b for n, b in solver.items()})
    variants = runpy.run_path(str(HERE / "src" / "build_variants.py"))
    # The generator is pure except for reading its pinned base file.
    patches = variants["generate"](CORE / "m12.py")
    trial.update({"variants/" + n: b for n, b in patches.items()})
    return trial


def stage(where, phase, accepted=None):
    if phase == "primary":
        require(accepted and re.fullmatch("[0-9a-f]{40}", accepted) and int(accepted, 16),
                "supply the accepted OpenWave commit only after registration")
    elif phase != "design" or accepted is not None:
        raise ValueError("invalid phase or approval metadata")
    where = where.resolve()
    require(not where.is_relative_to(HERE.parent.parent), "use a fresh directory outside this checkout")
    trial = sources(phase)
    pin = digest(manifest(trial))
    expected = json.loads((HERE / "source_pins.json").read_bytes())[phase]
    require(pin == expected, "source pin mismatch")
    where.mkdir()
    for name, blob in trial.items():
        dest = where / "trial" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as f:
            f.write(blob)
    (where / "CODE.sha256").write_bytes(manifest(trial))
    if accepted:
        (where / "OPENWAVE_COMMIT").write_text(accepted + "\n", encoding="ascii")
    return pin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("inventory", "design", "primary"))
    parser.add_argument("destination", type=Path, nargs="?")
    parser.add_argument("--accepted-at", help="record an independently verified merge SHA, without network lookup")
    opts = parser.parse_args()
    require(sys.flags.isolated and sys.flags.dont_write_bytecode and not sys.flags.optimize, "use python3 -IB")
    if opts.phase == "inventory":
        require(opts.destination is None and not opts.accepted_at, "inventory takes no other arguments")
        actual = {k: digest(manifest(sources(k))) for k in ("design", "primary")}
        require(actual == json.loads((HERE / "source_pins.json").read_bytes()), "source pins")
        print(json.dumps(actual, indent=2))
    else:
        require(opts.destination, "give a fresh destination directory")
        print(stage(opts.destination, opts.phase, opts.accepted_at))


if __name__ == "__main__":
    main()
