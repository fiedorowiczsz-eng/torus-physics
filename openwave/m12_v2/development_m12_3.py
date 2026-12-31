"""Disjoint M12.3 development fixtures. Only n=8 and n=12, no input files."""

import os

for key in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "OMP_NUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ[key] = "1"

import argparse
from pathlib import Path
import platform
import sys
import time
import numpy as np
from measure_m12_3 import (
    XYZ,
    sha,
    read_bytes,
    encode,
    require,
    out_json,
    fields,
    charges,
    peaks,
)
from torphy import run
from reference import project, transpose, gauss_field


def general():
    """Unconstrained texture fluctuations with both link variables active."""
    n = 8
    rng = np.random.Generator(np.random.PCG64(390241))
    u = np.array([1.0, 0.0, 0.0, 0.0]) + 0.029 * rng.standard_normal((n, n, n, 4))
    u /= np.linalg.norm(u, axis=-1, keepdims=True)
    p = 0.002 * project(u, rng.standard_normal(u.shape))
    t = 0.013 * rng.standard_normal((3, n, n, n))
    b = charges(u)[1]
    e = gauss_field(b) + 0.009 * transpose(rng.standard_normal(t.shape))
    return u, p, t, e


def unit_texture():
    """A compact hedgehog with a linear radial angle, unrelated to a rest profile."""
    n = 12
    x = np.arange(n) + 0.5
    x = np.where(x > 6, x - n, x)
    v = np.moveaxis(np.array(np.meshgrid(x, x, x, indexing="ij")), 0, -1)
    r = np.linalg.norm(v, axis=-1)
    f = np.pi * np.maximum(0.0, 1 - r / 6)
    u = np.concatenate((np.cos(f)[..., None], -v * (np.sin(f) / r)[..., None]), axis=-1)
    t = np.zeros((3, n, n, n))
    b = charges(u)[1]
    return u, np.zeros_like(u), t, gauss_field(b)


def stationary():
    """A spatially varying flat gauge on a constant neutral texture."""
    n = 12
    z = np.zeros((n, n, n, 4))
    z[..., 0] = 1.0
    x = np.indices((n,) * 3)
    v = ((x[0] + 2 * x[1] + 3 * x[2]) % 5) / 64
    t = np.stack([v - np.roll(v, -1, i) for i in XYZ])
    return z, np.zeros_like(z), t, np.zeros_like(t)


def plane():
    """A two-site pulse on the e0,e1 circle, with no charge quadrature."""
    n = 12
    u = np.zeros((n, n, n, 4))
    u[..., 0] = 1.0
    p = np.zeros_like(u)
    p[0, 0, 0, 1] = 0.021
    p[0, 0, 1, 1] = -0.021
    t = np.zeros((3, n, n, n))
    return u, p, t, t.copy()


def fixture(binary, root, events, states, key, make, sector):
    z = make()
    n = len(z[0])
    require(n in (8, 12), "development dimensions only")
    raw = encode(z)
    inp = root / (key + ".bin")
    with inp.open("xb") as f:
        f.write(raw)
    b, h, low, checks = fields(z, sector)
    if sector:
        checks["scores"] = peaks(b, h, low, z[-1], sector)["scores"]
    states[key] = dict(n=n, sha256=sha(raw), static=checks)
    cases = {
        "plane": [("sheet", 1, 0.01, 1, False)],
        "flat": [("once", 1, 0.01, 1, False), ("block", 9, 0.01, 9, False)],
        "mix": [("ordinary", 1, 0.01, 1, False), ("omission", 1, 0.01, 1, True)],
        "unit": [("coarse", 1, 0.0005, 1, False), ("fine", 2, 0.00025, 2, False)],
    }
    for label, count, hval, every, fault in cases[key]:
        dest = root / label
        require(
            n in (8, 12)
            and sha(read_bytes(inp)) == sha(encode(z))
            and len(raw) == 112 * n**3,
            "development boundary",
        )
        start = time.perf_counter()
        rows = run(
            binary,
            inp,
            dest,
            n=n,
            steps=count,
            h=hval,
            every=every,
            sector=sector,
            control_no_L=fault,
        )
        elapsed = time.perf_counter() - start
        if key == "flat":
            require(
                read_bytes(dest / f"state-{count}.bin") == raw,
                "flat background drift",
            )
        events.append(
            dict(
                fixture=key,
                n=n,
                steps=count,
                h=hval,
                every=every,
                fault=fault,
                run=label,
                seconds=elapsed,
                last_state=sha(read_bytes(dest / f"state-{count}.bin")),
                windows=len(rows),
            )
        )


def exercise(binary, root):
    require(not root.exists(), "development destination must be new")
    binary = Path(binary).resolve(strict=True)
    root.mkdir()
    events = []
    states = {}
    for key, make, sector in (
        ("flat", stationary, 0),
        ("mix", general, 0),
        ("unit", unit_texture, 1),
        ("plane", plane, 0),
    ):
        fixture(binary, root, events, states, key, make, sector)
    wall = events[0]["seconds"]
    delta = (events[1]["seconds"] - wall) / 8
    result = dict(
        machine=platform.machine(),
        python=sys.version.split()[0],
        numpy=np.__version__,
        solver_binary=sha(read_bytes(binary)),
        states=states,
        measurements=events,
        steps=sum(v["steps"] for v in events),
        flat_12_single_cli_s=wall,
        flat_12_differential_s=delta,
        interpretation="Single CLI wall time includes setup and both readouts. The signed difference (t9-t1)/8 has identical output counts but is unreliable under cold start. Use the density-write intervals in the test report. One sample, no scaling claim.",
    )
    (root / "development.json").write_text(out_json(result), encoding="utf-8")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    print(out_json(exercise(args.binary, args.destination)), end="")
