"""Small synthetic fixtures for the public interface and the independent reference."""

import os

for key in (
    "OPENBLAS_NUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ[key] = "1"
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import numpy as np
import reference as ref
from torphy import read_state, write_state, run


def require(test, why):
    if not test:
        raise ValueError(why)


def digest(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()


def inf(x):
    return float(np.max(np.abs(x)))


def errors(a, b):
    return dict(zip(("U", "P", "theta", "E"), [inf(x - y) for x, y in zip(a, b)]))


def div(e):
    return sum(e[i] - np.roll(e[i], 1, i) for i in range(3))


def run_checks(exe, root):
    n = 8
    h = 0.005
    cube = (n,) * 3
    rng = np.random.Generator(np.random.PCG64(711359))
    u = np.array([1.0, 0.0, 0.0, 0.0]) + 0.039 * rng.standard_normal(cube + (4,))
    u /= np.linalg.norm(u, axis=-1, keepdims=True)
    p = 0.003 * ref.project(u, rng.standard_normal(u.shape))
    t = 0.017 * rng.standard_normal((3,) + cube)
    b = ref.charge(u)
    e = ref.gauss_field(b) + 0.023 * ref.transpose(rng.standard_normal(t.shape))
    z = u, p, t, e
    require(
        inf(b) > 1e-6 and inf(div(e) / ref.q - b) < 1e-14,
        "trivial or inconsistent fixture",
    )
    expected = ref.step(z, h)
    inp = root / "in.bin"
    write_state(inp, z)
    reference_hash = hashlib.sha256(
        b"".join(np.asarray(v, dtype="<f8").tobytes() for v in expected)
    ).hexdigest()

    def series(label, start, size, count, dt, k, fault=False):
        target = root / label
        rows = run(
            exe,
            start,
            target,
            n=size,
            steps=count,
            h=dt,
            every=k,
            sector=0,
            control_no_L=fault,
        )
        require(
            digest(target / "state-0.bin") == digest(start), "state changed at input"
        )
        for a in rows:
            require(
                a["gauss_inf"] < 1e-14
                and abs(a["charge"]) < 1e-13
                and a["bloch_inf"] < 1e-14,
                "constraint",
            )
            require(
                max(a["window"]["unit_error"], a["window"]["tangent_error"]) < 1e-14,
                "manifold",
            )
        return target / f"state-{count}.bin", rows

    first, m1 = series("one", inp, n, 1, h, 1)
    actual = read_state(first, n)
    gap = errors(actual, expected)
    require(max(gap.values()) <= 1e-14, ("state", gap))
    for step, field in [(0, z), (1, actual)]:
        geom = b if step == 0 else ref.charge(field[0])
        d = np.fromfile(root / "one" / f"density-{step}.bin", dtype="<f8").reshape(
            2, *cube
        )
        gap["B" + str(step)] = inf(geom - d[0])
        gap["G" + str(step)] = inf(div(field[-1]) / ref.q - geom)
        require(
            abs(float(d[1].sum()) - m1[step]["energy"]) < 1.0e-13, "energy partition"
        )
    require(max(gap.values()) <= 1e-14, ("readout", gap))
    mid, mm = series("more", first, n, 3, h, 2)
    last, mb = series("back", mid, n, 4, -h, 3)
    rev = errors(read_state(last, n), z)
    require(max(rev.values()) < 1.0e-14, "reverse")
    fault, mf = series("omission", inp, n, 1, h, 1, True)
    loss = errors(read_state(fault, n), actual)
    require(
        loss["P"] > 1e-10
        and mf[-1]["window"]["magnetic_impulse"] == 0
        and m1[-1]["window"]["magnetic_impulse"] > 0,
        "magnetic sensitivity",
    )
    # Odd grid, transverse compact loop. The texture must remain exactly constant.
    size = 7
    bg = np.zeros((size,) * 3 + (4,))
    bg[..., 0] = 1.0
    theta = np.zeros((3,) + (size,) * 3)
    loop = np.zeros_like(theta)
    loop[0, 2, 2, 2] = 0.125
    vacuum = bg, np.zeros_like(bg), theta, ref.transpose(loop)
    wave = root / "wave.bin"
    write_state(wave, vacuum)
    wout, mw = series("wave", wave, size, 2, h, 1)
    wu, wp, wt, we = read_state(wout, size)
    leak = 0.0
    for i in range(3):
        v = read_state(root / "wave" / f"state-{i}.bin", size)
        density = np.fromfile(
            root / "wave" / f"density-{i}.bin", dtype="<f8", count=size**3
        )
        leak = max(leak, inf(v[0] - bg), inf(v[1]), inf(density))
    require(
        leak == 0.0
        and inf(wt) > 1.0e-5
        and inf(we - vacuum[-1]) > 1.0e-7
        and inf(div(we)) < 1e-14,
        "vacuum response",
    )
    # One deliberately inadmissible state, rejected before stepping.
    wrong = e.copy()
    wrong[1, 0, 0, 0] = 1.0
    write_state(root / "bad.bin", (u, p, t, wrong))
    bad = subprocess.run(
        [exe, str(n), "1", str(h), "1", "0", root / "bad.bin", root / "reject"],
        capture_output=True,
        text=True,
    )
    require(
        bad.returncode != 0
        and "W1 chart" in bad.stderr
        and not (root / "reject" / "complete.json").exists(),
        "chart",
    )
    all_frames = m1 + mm + mb + mf + mw
    return dict(
        result="PASS",
        format=1,
        python=platform.python_version(),
        numpy=np.__version__,
        machine=platform.machine(),
        files={
            f: digest(Path(__file__).with_name(f))
            for f in ["solver_v2.cpp", "torphy.py", "reference.py", "smoke.py"]
        },
        fixture=dict(
            n=n,
            h=h,
            seed=711359,
            B_peak=inf(b),
            input_sha256=digest(inp),
            reference_sha256=reference_hash,
            first_sha256=digest(first),
        ),
        steps=dict(forward=4, backward=4, control=1, vacuum=2),
        max_abs_one_step=gap,
        one_step_state_limit=1.0e-14,
        max_abs_reverse=rev,
        cadence=dict(
            every_2_of_3=[v["step"] for v in mm], every_3_of_4=[v["step"] for v in mb]
        ),
        max_gauss=max(r["gauss_inf"] for r in all_frames),
        max_bloch=max(r["bloch_inf"] for r in all_frames),
        max_unit=max(r["window"]["unit_error"] for r in all_frames),
        max_tangent=max(r["window"]["tangent_error"] for r in all_frames),
        min_dot=min(r["window"]["min_dot"] for r in all_frames),
        first_frame=m1[1],
        no_L=dict(gauss=mf[-1]["gauss_inf"], state_difference=loss),
        vacuum=dict(
            n=size,
            texture_leak=leak,
            theta_peak=inf(wt),
            delta_E=inf(we - vacuum[-1]),
            longitudinal_residual=inf(div(we)),
        ),
        chart_rejection=bad.stderr.strip(),
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python smoke.py SOLVER_EXECUTABLE")
    with tempfile.TemporaryDirectory() as work:
        print(
            json.dumps(
                run_checks(Path(sys.argv[1]).resolve(), Path(work)),
                indent=2,
                allow_nan=False,
            )
        )
