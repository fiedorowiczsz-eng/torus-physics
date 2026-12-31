"""Small NumPy bridge to the standalone C++17 command. No solver code here."""

from pathlib import Path
import json
import subprocess
import numpy as np


def write_state(file, state):
    """Write U, P, theta and E as consecutive little-endian arrays."""
    if len(state) != 4:
        raise ValueError("state takes four arrays")
    n = len(state[0])
    cube = (n,) * 3
    shapes = (cube + (4,),) * 2 + ((3,) + cube,) * 2
    arrays = []
    for a, shape in zip(state, shapes):
        if np.iscomplexobj(a):
            raise ValueError("real state required")
        x = np.asarray(a, dtype="<f8", order="C")
        if x.shape != shape or not np.isfinite(x).all():
            raise ValueError("bad shape or non-finite value")
        arrays.append(x)
    with Path(file).open("xb") as target:
        for x in arrays:
            x.tofile(target)
    return n


def read_state(file, n):
    if Path(file).stat().st_size != 8 * 14 * n**3:
        raise ValueError("incorrect state length")
    z = np.fromfile(file, dtype="<f8")
    cube = (n,) * 3
    return tuple(
        z[i * n**3 : (i + k) * n**3].reshape(cube + (4,) if k == 4 else (3,) + cube)
        for i, k in ((0, 4), (4, 4), (8, 3), (11, 3))
    )


def run(executable, source, output, *, n, steps, h, every, sector, control_no_L=False):
    """Require a fresh destination and a successful, complete exit."""
    for v in (n, steps, every, sector):
        if type(v) is not int:
            raise TypeError("integer grid, steps, cadence and sector required")
    if type(control_no_L) is not bool:
        raise TypeError("control flag must be boolean")
    argv = [
        str(Path(executable).resolve()),
        str(n),
        str(steps),
        repr(float(h)),
        str(every),
        str(sector),
        str(source),
        str(output),
    ]
    if control_no_L:
        argv.append("--control-no-L")
    subprocess.run(argv, check=True)
    root = Path(output)
    receipt = json.loads((root / "complete.json").read_bytes())
    if receipt != dict(
        format=1,
        n=n,
        steps=steps,
        h=float(h),
        every=every,
        sector=sector,
        control_no_L=control_no_L,
    ):
        raise ValueError("run receipt differs from request")
    records = [json.loads(v) for v in (root / "frames.jsonl").read_text().splitlines()]
    expected = list(range(0, steps + 1, every))
    if expected[-1] != steps:
        expected.append(steps)
    if [r["step"] for r in records] != expected:
        raise ValueError("incomplete frame sequence")
    for step in expected:
        for key, width in (("state", 14), ("density", 2)):
            if (root / f"{key}-{step}.bin").stat().st_size != 8 * width * n**3:
                raise ValueError("incomplete frame")
    return records
