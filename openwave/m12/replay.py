"""Small standalone driver for the two M12 development fixtures. CPU only."""
from pathlib import Path
import hashlib
import itertools
import json
import math
import os
import platform
import runpy
import sys

THREADS = ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS",
           "BLIS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS")
for key in THREADS:
    os.environ[key] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
CORE = "03e3c3e3960c145cf9680c9c591ec9220e4a1c80fbdaca44fb6fb20b048bd75b"
CASES = {
    "D4": ((4, 5, 6), "42bfb0dfc7c2639faaeca67393e47abe28336d05daa9dcd9d3ab3dc096807c12"),
    "D5": ((5, 6, 7), "830d64fd5d4227bbf427182887c22ee7d22064bdc6ac901b65ae6aea56035378"),
}
LEVELS = {6: 1.0/40, 12: 1.0/80, 24: 1.0/160}
FIELDS = ("z", "A", "E")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def preflight():
    require(platform.python_implementation() == "CPython" and
            platform.python_version() == "3.12.16" and np.__version__ == "2.3.5",
            "CPython 3.12.16 and NumPy 2.3.5 required")
    require(sys.float_info.rounds == 1 and np.dtype('<f8').isnative, "binary64 platform")
    core = HERE / "m12.py"
    require(not core.is_symlink() and hashlib.sha256(core.read_bytes()).hexdigest() == CORE,
            "solver pin mismatch")
    model = runpy.run_path(str(core))["Model"]()
    require(model.q == model.kappa == model.lam == 0.5, "unexpected model constants")
    return model


def initial(folder, tag):
    shape, pin = CASES[tag]
    p = folder / (tag + ".csv")
    raw = p.read_bytes()
    require(not p.is_symlink() and hashlib.sha256(raw).hexdigest() == pin, "case pin")
    rows = raw.decode("ascii").splitlines()[1:]
    table = np.empty((*shape, 11), dtype=np.int64)
    for r, line in zip(itertools.product(*map(range, shape)), rows, strict=True):
        label, x, y, z, *items = line.split(",")
        require(label == tag and (int(x), int(y), int(z)) == r and len(items) == 11,
                "case label or coordinate")
        table[r] = [int(i) for i in items]
    vol = math.prod(shape)
    psi = (table[..., :4:2] + 1j * table[..., 1:4:2]) / 128.
    A = np.ascontiguousarray(np.moveaxis(table[..., 4:7], -1, 0), dtype=np.float64) / 64.
    E = np.ascontiguousarray(np.moveaxis(table[..., 7:10], -1, 0), dtype=np.float64) / (32768*vol)
    background = int(np.sum(table[..., :4]**2)) / (16384*vol)
    return (psi, A, E), table[..., -1] / 32., background


def export(state):
    """The solver keeps link direction first. Evidence stores it last."""
    z, A, E = state
    return (z.copy(order="C"), np.moveaxis(A, 0, -1).copy(order="C"),
            np.moveaxis(E, 0, -1).copy(order="C"))


def forward(model, start, m):
    h = LEVELS[m]
    state = tuple(a.copy() for a in start)
    records = [export(state)]
    for _ in range(m):
        state = model.step(*state, h, omit_first_x=False)
        records.append(export(state))
    return {f: np.stack(arr) for f, arr in zip(FIELDS, zip(*records), strict=True)}


def main(destination):
    model = preflight()
    destination.mkdir(exist_ok=False)
    for tag in CASES:
        for m, h in LEVELS.items():
            state, _, background = initial(HERE, tag)
            arrays = forward(model, state, m)
            require(all(np.isfinite(a).all() for a in arrays.values()), "nonfinite")
            result = destination / f"{tag}_m{m}.npz"
            with result.open("xb") as f:
                np.savez(f, **arrays, tag=tag, h=h, n=np.arange(m+1, dtype=np.int64),
                         rho_bar=background)
            print(json.dumps({"file": result.name, "steps": m, "h": h,
                              "sha256": hashlib.sha256(result.read_bytes()).hexdigest()}))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python -I -B replay.py NEW_DIRECTORY")
    main(Path(sys.argv[1]))
