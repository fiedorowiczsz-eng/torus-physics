"""Release and evidence contract for M12.3.

Collection is a separate, explicit post-registration action. The release digest
comes from the author's separate decision. This module has no network access.
"""

from pathlib import Path
import re
from datetime import datetime, timezone
import platform
import sys
import subprocess
import numpy as np
from measure_m12_3 import read_bytes, require, parse_json, out_json, sha, decode
from reader_m12_3 import schedule

SOURCE = Path(__file__).resolve().parent
ENGINE = "7641caddc1433788650543033de7fcb9d2f00238ca84da4905b7bd7af9ed6f98"
FLAGS = [
    "-std=c++17",
    "-O2",
    "-ffp-contract=off",
    "-fno-fast-math",
    "-Wall",
    "-Wextra",
    "-Wpedantic",
]
INPUT_PINS = {
    "C-A_18.bin": "e68dc6278d330194ed5fc51ae809922537bd1d5ae27d44f9df8e81083da0cdee",
    "C-A_24.bin": "250ffa5ffe3a9ec9c2189909cb94c34f8e9b2f9dd7ab74f9613b81e61d28f784",
    "C-R_18.bin": "01c9b0d8051cc794a99112c22371db4e5d363d78be1b7bf2007b59b0063660d7",
    "C-R_24.bin": "4e2e2451bd8e5557e9aa3fe01c5df03e4f638fb5fa4e040672d21735d056f13b",
    "F_18.bin": "0519df6ca59f27d806988c8e5b707fa922296ba2989e43a8b7725cba4494dfd1",
    "F_24.bin": "9a7c594b12ee607ff3d39bc4170f3fa587520a1e52f2217b2cbc074c8b13aded",
    "rest_18.bin": "994ff5da3893fd65e9cada617cdafcf7b615b4718f58065249d35e340121840c",
    "rest_24.bin": "49ba5ef9d95af072b0b077c401d41802c33cd60e33d17114787786766614cdae",
}


def digest_ok(s, length=64):
    return (
        type(s) is str
        and re.fullmatch("[a-f0-9]{" + str(length) + "}", s)
        and len(set(s)) > 1
    )


def source_files():
    return [
        "solver_v2.cpp",
        "torphy.py",
        "reference.py",
        "smoke.py",
        "README.md",
        "measure_m12_3.py",
        "prepare_m12_3.py",
        "reader_m12_3.py",
        "record_m12_3.py",
        "verdict_m12_3.py",
        "development_m12_3.py",
        "test_m12_3.py",
        "m12_3_design_log.md",
        "qualification.json",
        "inputs/static.json",
    ] + ["" + k if k.startswith("rest") else "inputs/" + k for k in INPUT_PINS]


def verified_sources():
    raw = read_bytes(SOURCE / "SOURCE_SHA256SUMS")
    catalog = {}
    for line in raw.decode("ascii").splitlines():
        h, k = line.split("  ", 1)
        require(k not in catalog and digest_ok(h), "source inventory")
        catalog[k] = h
    require(
        set(catalog) == set(source_files()) and catalog["solver_v2.cpp"] == ENGINE,
        "source membership",
    )
    for k, h in catalog.items():
        require(sha(read_bytes(SOURCE / k)) == h, "source mismatch " + k)
    return sha(raw)


def iso():
    return datetime.now(timezone.utc).isoformat()


def instant(value):
    dt = datetime.fromisoformat(value)
    require(dt.tzinfo is not None, "missing time zone")
    return dt


def release_contract(root, release_sha):
    require(digest_ok(release_sha), "missing independent release digest")
    raw = read_bytes(root / "release.json")
    require(sha(raw) == release_sha, "release digest")
    r = parse_json(raw)
    require(
        r["task"] == "M12.3"
        and r["author_release"] is True
        and r["early_access"] is False
        and r["prior_qualification"] is True
        and r["architect_approval"] is True,
        "release conditions",
    )
    require(
        digest_ok(r["torus_commit"], 40)
        and digest_ok(r["openwave_merge"], 40)
        and digest_ok(r["executable_sha256"]),
        "missing immutable revisions",
    )
    require(
        instant(r["merge_utc"]) <= instant(r["release_utc"]), "release precedes merge"
    )
    require(r["source_manifest_sha256"] == verified_sources(), "unregistered sources")
    task = read_bytes(root / "registration.md")
    require(
        r["registration_sha256"] == sha(task)
        and all(
            t.encode() in task
            for t in ("M12.3", ENGINE, r["source_manifest_sha256"], r["torus_commit"])
        ),
        "registered text and pins",
    )
    require(
        r["flags"] == FLAGS
        and isinstance(r["compiler"], str)
        and r["compiler"].strip(),
        "compiler identification",
    )
    return r


def pinned_inputs():
    from prepare_m12_3 import check_start

    data = {}
    for n in (18, 24):
        rest = f"rest_{n}.bin"
        raw = read_bytes(SOURCE / rest)
        require(sha(raw) == INPUT_PINS[rest], "rest digest")
        h = check_start(raw, n, "rest")["H"]
        for arm in ("C-R", "C-A", "F"):
            name = f"{arm}_{n}.bin"
            buf = read_bytes(SOURCE / "inputs" / name)
            decode(buf, n)
            require(sha(buf) == INPUT_PINS[name], "initial digest")
            check_start(buf, n, arm, h)
            data[name] = buf
    return data


def fingerprint(root, spec):
    out = root / spec.label
    require(
        out.is_dir()
        and not out.is_symlink()
        and {f.name for f in out.iterdir()} == spec.filenames(),
        "incomplete output " + spec.label,
    )
    hashes = "".join(
        sha(read_bytes(out / f)) + "  " + f + "\n" for f in sorted(spec.filenames())
    )
    return sha(hashes.encode())


def cli_arguments(name, spec):
    return [
        str(spec.n),
        str(spec.count),
        str(spec.h),
        str(spec.every),
        str(spec.sector),
        "inputs/" + name,
        spec.label,
    ] + (["--control-no-L"] if spec.omit else [])


def collect(root, release_sha, binary):
    """Call only after an approved public registration and a separate release."""
    r = release_contract(root, release_sha)
    require(
        set(p.name for p in root.iterdir()) == {"registration.md", "release.json"},
        "fresh record required",
    )
    binary = binary.resolve(strict=True)
    require(sha(read_bytes(binary)) == r["executable_sha256"], "binary digest")
    require(instant(iso()) >= instant(r["release_utc"]), "release in future")
    inputs = pinned_inputs()
    log = root / "execution.jsonl"
    with log.open("x", encoding="utf-8") as f:

        def emit(obj):
            f.write(out_json(obj).replace("\n", "") + "\n")
            f.flush()

        for name, spec in schedule():
            path = SOURCE / "inputs" / name
            require(
                read_bytes(path) == inputs[name]
                and sha(read_bytes(binary)) == r["executable_sha256"],
                "changed input or executable",
            )
            argv = cli_arguments(name, spec)
            emit(
                dict(
                    event="start",
                    utc=iso(),
                    label=spec.label,
                    input=sha(inputs[name]),
                    binary=r["executable_sha256"],
                    argv=argv,
                )
            )
            # The logged final two paths are portable names relative to source and record.
            proc = subprocess.run(
                [str(binary), *argv[:5], str(path), str(root / spec.label), *argv[7:]],
                capture_output=True,
            )
            emit(
                dict(
                    event="end",
                    utc=iso(),
                    label=spec.label,
                    exit=proc.returncode,
                    stdout=proc.stdout.decode(errors="replace"),
                    stderr=proc.stderr.decode(errors="replace"),
                    output=fingerprint(root, spec) if proc.returncode == 0 else None,
                )
            )
            require(proc.returncode == 0, "stopped run, preserve this record")
    closed = dict(
        release=release_sha,
        execution=sha(read_bytes(log)),
        python=sys.version,
        platform=platform.platform(),
        numpy=np.__version__,
        closed_utc=iso(),
    )
    with (root / "closed.json").open("x", encoding="utf-8") as f:
        f.write(out_json(closed))


def verified_record(root, release_sha):
    r = release_contract(root, release_sha)
    closed = read_bytes(root / "closed.json")
    c = parse_json(closed)
    log = read_bytes(root / "execution.jsonl")
    require(
        sha(log) == c["execution"] and c["release"] == release_sha, "record binding"
    )
    require(
        all(type(c[k]) is str and c[k] for k in ("python", "numpy", "platform")),
        "runtime identification",
    )
    entries = [parse_json(row) for row in log.splitlines()]
    specs = list(schedule())
    require(len(entries) == 2 * len(specs), "execution count")
    require(
        {p.name for p in root.iterdir()}
        - {
            "release.json",
            "registration.md",
            "execution.jsonl",
            "closed.json",
            "review.json",
        }
        == {spec.label for _, spec in specs},
        "record membership",
    )
    last = instant(r["release_utc"])
    for j, (name, spec) in enumerate(specs):
        start, end = entries[2 * j : 2 * j + 2]
        require(
            start["event"] == "start"
            and end["event"] == "end"
            and start["label"] == end["label"] == spec.label
            and start["binary"] == r["executable_sha256"]
            and start["input"] == INPUT_PINS[name]
            and start["argv"] == cli_arguments(name, spec),
            "execution identity",
        )
        require(last <= instant(start["utc"]) <= instant(end["utc"]), "execution order")
        last = instant(end["utc"])
        require(
            type(end["exit"]) is int
            and end["exit"] == 0
            and not end["stdout"]
            and not end["stderr"]
            and end["output"] == fingerprint(root, spec),
            "execution result",
        )
    require(last <= instant(c["closed_utc"]), "close time")
    return pinned_inputs(), dict(
        release=release_sha,
        closed=sha(closed),
        torus_commit=r["torus_commit"],
        openwave_merge=r["openwave_merge"],
        execution=c["execution"],
        steps=sum(s.count for _, s in specs),
    )


def reviewed(root, release_sha):
    r = parse_json(read_bytes(root / "review.json"))
    require(
        r["closed"] == sha(read_bytes(root / "closed.json"))
        and r["release"] == release_sha
        and r["no_early_access"] is True
        and r["audit_complete"] is True
        and r["unresolved_error"] is False
        and isinstance(r["reviewer"], str)
        and r["reviewer"].strip(),
        "missing audit or unresolved error",
    )
    return sha(read_bytes(root / "review.json"))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    parser.add_argument("--release-sha256", required=True)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument(
        "--collect-after-author-release", action="store_true", required=True
    )
    args = parser.parse_args()
    collect(args.record, args.release_sha256, args.binary)
