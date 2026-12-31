"""Independent M12.3 reader. Physical scores come from binary states only.

The main entry point reads a closed, released record. It has no collector.
Development tests exercise the lower-level functions on disjoint small data.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
import math
from pathlib import Path
import numpy as np
from measure_m12_3 import (
    Q,
    XYZ,
    FRACTIONS,
    RADII,
    decode,
    divergence,
    fields,
    misses,
    numbers,
    offsets,
    out_json,
    parse_json,
    peaks,
    read_bytes,
    require,
    sha,
    sup,
)


@dataclass(frozen=True)
class Run:
    label: str
    n: int
    count: int
    h: float
    every: int
    sector: int
    omit: bool = False

    def receipt(self):
        return dict(
            format=1,
            n=self.n,
            steps=self.count,
            h=self.h,
            every=self.every,
            sector=self.sector,
            control_no_L=self.omit,
        )

    def steps(self):
        return sorted(set(range(0, self.count + 1, self.every)) | {self.count})

    def filenames(self):
        return {"complete.json", "frames.jsonl"} | {
            f"{key}-{i}.bin" for key in ("state", "density") for i in self.steps()
        }


def schedule(sizes=(18, 24)):
    for n in sizes:
        for arm in ("C-R", "C-A"):
            for tag, count, h, k in (
                ("h", 200 * n, 0.01, 50),
                ("half", 400 * n, 0.005, 100),
            ):
                yield f"{arm}_{n}.bin", Run(f"{arm}_{n}_{tag}", n, count, h, k, 1)
        yield f"F_{n}.bin", Run(f"F_{n}", n, 100 * n, 0.01, 50, 0)
        for tag, omit in (("observe", False), ("omit", True)):
            yield f"C-A_{n}.bin", Run(f"C-A_{n}_{tag}", n, 1, 0.01, 1, 1, omit)


def receipt(root, spec):
    require(root.is_dir() and not root.is_symlink(), "missing or linked run directory")
    obj = parse_json(read_bytes(root / "complete.json"))
    wanted = spec.receipt()
    require(
        obj == wanted and all(type(obj[k]) == type(v) for k, v in wanted.items()),
        "inconsistent complete.json",
    )
    require(
        {f.name for f in root.iterdir()} == spec.filenames(),
        "unexpected or missing files",
    )
    lines = read_bytes(root / "frames.jsonl").splitlines()
    rows = [parse_json(row) for row in lines]
    require([r["step"] for r in rows] == spec.steps(), "frame schedule")
    return rows


def valid_number(x):
    return type(x) in (float, int) and math.isfinite(x)


def check_window(row, state_stats, previous, omit, plane):
    require(
        set(row)
        == {
            "step",
            "energy",
            "charge",
            "gauss_inf",
            "bloch_inf",
            "max_volume_order",
            "window",
        }
        and type(row["step"]) is int
        and all(valid_number(v) for k, v in row.items() if k != "window"),
        "frame schema",
    )
    require(
        0 <= row["gauss_inf"] <= 1e-10 and 0 <= row["bloch_inf"] <= 1e-11,
        "reported residuals",
    )
    require(
        type(row["max_volume_order"]) is int
        and (
            row["max_volume_order"] == 0
            if plane
            else row["max_volume_order"] in (*range(3, 19), 20, 22, 24, 28, 32)
        ),
        "volume order",
    )
    w = row["window"]
    keys = {
        "min_dot",
        "max_p",
        "max_E",
        "max_phi",
        "unit_error",
        "tangent_error",
        "branch",
        "lift",
        "triangle_radius",
        "W_residual",
        "T_residual",
        "magnetic_impulse",
        "current_impulse",
        "electric_reaction",
        "angle_increment",
        "max_iterations",
    }
    require(
        set(w) == keys
        and all(
            valid_number(v) and v >= 0 for k, v in w.items() if k != "max_iterations"
        ),
        "window schema",
    )
    it = w["max_iterations"]
    require(
        type(it) is list and len(it) == 3 and all(type(x) is int for x in it),
        "iteration counters",
    )
    if row["step"] == 0:
        require(
            it == [0, 0, 0]
            and all(w[k] == 0 for k in keys - set(state_stats) - {"max_iterations"}),
            "initial window",
        )
    else:
        require(
            all(1 <= x <= cap for x, cap in zip(it, (18, 15, 18))), "iteration limits"
        )
    require(
        0.6 < w["min_dot"] <= 1
        and w["max_p"] <= 0.1
        and w["max_E"] < 1
        and w["max_phi"] < math.pi / 3 - 0.08
        and w["unit_error"] < 1e-11
        and w["tangent_error"] < 1e-11,
        "window chart",
    )
    r = w["triangle_radius"]
    require(
        r < 1
        and 2 * 145 * r**144 / (1 - r) ** 2 < 5e-14
        and w["lift"] < 2e-13
        and w["branch"] < 0.02
        and w["angle_increment"] < 0.05
        and w["W_residual"] < 1e-15
        and w["T_residual"] < 4e-16,
        "window solver limits",
    )
    for f in (state_stats, previous or state_stats):
        require(
            w["min_dot"] <= f["min_dot"] + 2e-14
            and all(
                f[k] <= w[k] + 2e-14
                for k in ("unit_error", "tangent_error", "max_E", "max_p", "max_phi")
            ),
            "window misses endpoint",
        )
    if omit:
        require(w["magnetic_impulse"] == 0, "omitted magnetic impulse")


def compare_maps(raw, z, sector, b, h, profiles, row):
    n = len(h)
    bb, hh = numbers(raw, 2 * n**3).reshape((2, n, n, n))
    total = float(h.sum())
    if not row["max_volume_order"]:
        require(
            not np.any(bb) and not np.any(b) and sector == 0,
            "zero order outside the empty volume sector",
        )
    db, dh = sup(bb - b), sup(hh - h)
    require(db <= 1e-9 and dh <= 1e-9 and hh.min() >= 0, "density mismatch")
    require(
        abs(float(hh.sum()) - total) <= 1e-8 and abs(row["energy"] - total) <= 1e-8,
        "energy mismatch",
    )
    require(
        abs(float(bb.sum()) - sector) <= 1e-9 and abs(row["charge"] - sector) <= 1e-9,
        "recorded sector",
    )
    require(
        abs(float(hh.sum()) - row["energy"]) <= 1e-10
        and abs(float(bb.sum()) - row["charge"]) <= 1e-10,
        "summary vs maps",
    )
    g = sup(divergence(z[-1]) / Q - bb + sector / bb.size)
    require(g <= 1e-10 and abs(g - row["gauss_inf"]) < 1e-13, "recorded Gauss")
    gap = 0.0
    for p in profiles:
        r2 = np.roll(offsets(n)[1], tuple(p["center"]), XYZ)
        for r in (5, 7):
            mask = r2 <= r * r
            gap = max(
                gap,
                abs(float(bb[mask].sum() - b[mask].sum())),
                abs(float(hh[mask].sum() - h[mask].sum())),
            )
            if sector:
                gap = max(
                    gap,
                    abs(float(abs(bb[mask]).sum() / abs(bb).sum()) - p["A" + str(r)]),
                )
    require(gap <= 1e-7, "ball sum mismatch")
    return dict(B=db, H=dh, ball=gap)


def read_run(root, spec, initial):
    """Check a full ordered directory, including the terminal frame and controls."""
    root = Path(root)
    decode(initial, spec.n)
    rows = receipt(root, spec)
    records = []
    previous = None
    for row in rows:
        k = row["step"]
        raw = read_bytes(root / f"state-{k}.bin")
        z = decode(raw, spec.n)
        if k == 0:
            require(raw == initial, "state zero identity")
        b, h, low, a = fields(z, spec.sector)
        # A field in the exact coordinate plane has zero volume determinants.
        # The engine skips all such tetrahedra and reports no volume rule.
        plane = not np.any(z[0][..., 2:])
        check_window(row, a["chart"], previous, spec.omit, plane)
        a["stored_volume_order"] = row["max_volume_order"]
        previous = a["chart"]
        a.update(peaks(b, h, low, z[-1], spec.sector))
        a["error"] = compare_maps(
            read_bytes(root / f"density-{k}.bin"),
            z,
            spec.sector,
            b,
            h,
            a["profiles"],
            row,
        )
        if k == 0:
            initial_h = a["H"]
            require(initial_h > 0, "nonpositive initial energy")
            if spec.sector:
                require(not misses(a["scores"]), "initial localization")
        a["drift"] = a["H"] / initial_h - 1
        require(abs(a["drift"]) <= 1e-5, "relative energy drift")
        a.update(
            step=k,
            time=str(Fraction(str(spec.h)) * k),
            state_sha256=sha(raw),
            magnetic_impulse=row["window"]["magnetic_impulse"],
        )
        records.append(a)
    return dict(
        label=spec.label, receipt=spec.receipt(), initial=sha(initial), frames=records
    )


def compare_steps(coarse, fine):
    c = coarse["receipt"]
    f = fine["receipt"]
    require(
        coarse["initial"] == fine["initial"]
        and f["h"] * 2 == c["h"]
        and c["n"] == f["n"]
        and c["sector"] == f["sector"] == 1
        and not (c["control_no_L"] or f["control_no_L"])
        and f["steps"] == 2 * c["steps"]
        and f["every"] == 2 * c["every"],
        "step pair mismatch",
    )
    x, y = coarse["frames"], fine["frames"]
    require(len(x) == len(y) >= 2 and x[0]["time"] == "0", "comparison schedule")
    table = []
    for a, b in zip(x, y):
        require(
            a["time"] == b["time"] and b["step"] == 2 * a["step"],
            "different physical times",
        )
        s, t = a["scores"], b["scores"]
        diff = {k: t[k] - s[k] for k in FRACTIONS + RADII}
        table.append(dict(time=a["time"], coarse=s, fine=t, difference=diff))
    return table


def independent_step(state, h):
    """Return two converged reference evaluations. Only for the released observation or D."""
    import reference
    from types import FunctionType

    # Make a private namespace for higher orders. No shared rule or solver edits.
    ns = dict(vars(reference))
    for key, v in tuple(ns.items()):
        if isinstance(v, FunctionType) and v.__module__ == reference.__name__:
            ns[key] = FunctionType(
                v.__code__, ns, v.__name__, v.__defaults__, v.__closure__
            )
    ns["gauss"] = lambda n: reference.gauss(n + 2)
    ns["integrate"] = lambda v, dim, k: reference.integrate(v, dim, k + 2)
    a = reference.step(state, h)
    b = ns["step"](state, h)
    err = max(sup(x - y) for x, y in zip(a, b))
    require(err <= 1e-12, "reference quadrature convergence")
    return b, err


def magnetic_readout(ordinary, omitted, initial, expected, order_error):
    good, full = ordinary
    bad, loss = omitted
    c = good["receipt"]
    require(
        good["initial"] == bad["initial"] == sha(initial)
        and c["steps"] == c["every"] == 1
        and c["control_no_L"] is False
        and bad["receipt"] == dict(c, control_no_L=True),
        "control identities",
    )
    frame = good["frames"][-1]
    fault = bad["frames"][-1]
    require(
        frame["state_sha256"] == sha(full) and fault["state_sha256"] == sha(loss),
        "control frame digest",
    )
    x = decode(full, c["n"])
    y = decode(loss, c["n"])
    return dict(
        reference_gap=order_error,
        ordinary_error=max(sup(u - v) for u, v in zip(x, expected)),
        omitted_error_P=sup(y[1] - expected[1]),
        delta_P=sup(y[1] - x[1]),
        ordinary_impulse=frame["magnetic_impulse"],
        omitted_impulse=fault["magnetic_impulse"],
        ordinary_gauss=frame["gauss"],
        omitted_gauss=fault["gauss"],
    )


def evaluate(root, release_sha):
    # Fail closed before reading a future primary trajectory or evaluating its reference.
    from record_m12_3 import verified_record

    paths, provenance = verified_record(root, release_sha)
    runs = {}
    for name, spec in schedule():
        runs[spec.label] = read_run(root / spec.label, spec, paths[name])
    pairs = {}
    free = {}
    controls = {}
    for n in (18, 24):
        for arm in ("C-R", "C-A"):
            stem = f"{arm}_{n}"
            pairs[stem] = compare_steps(runs[stem + "_h"], runs[stem + "_half"])
        free[n] = [
            {k: v[k] for k in ("time", "H5_origin", "H5_peak")}
            for v in runs[f"F_{n}"]["frames"]
        ]
        start = paths[f"C-A_{n}.bin"]
        normal, omit = (f"C-A_{n}_{tag}" for tag in ("observe", "omit"))

        def last(label):
            return runs[label], read_bytes(root / label / "state-1.bin")

        controls[n] = magnetic_readout(
            last(normal), last(omit), start, *independent_step(decode(start, n), 0.01)
        )
    return dict(
        provenance=provenance, pairs=pairs, free=free, controls=controls, runs=runs
    )


def arguments(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("record", type=Path)
    parser.add_argument("--release-sha256", required=True)
    return parser.parse_args()


if __name__ == "__main__":
    args = arguments(__doc__)
    print(out_json(evaluate(args.record, args.release_sha256)), end="")
