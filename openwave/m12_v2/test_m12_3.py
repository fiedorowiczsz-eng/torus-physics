"""Fast, offline M12.3 qualification on isolated development outputs.

No reserved input, primary record or released run is read by this tool.
A synthetic decision fixture is a test of code branches, not evidence of persistence.
"""

import argparse
import copy
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import tempfile
import numpy as np
from measure_m12_3 import (
    FRACTIONS,
    RADII,
    decode,
    encode,
    degree,
    fields,
    misses,
    out_json,
    parse_json,
    peaks,
    read_bytes,
    require,
    sha,
)
from reader_m12_3 import (
    Run,
    compare_steps,
    independent_step,
    magnetic_readout,
    read_run,
    receipt,
    schedule,
)
from verdict_m12_3 import guarded, decision, score
from record_m12_3 import fingerprint, release_contract

SIZES = (8, 12)


def clock_window(root, label, k):
    folder = root / label
    a = (folder / "density-0.bin").stat().st_mtime_ns
    b = (folder / f"density-{k}.bin").stat().st_mtime_ns
    return (b - a) * 1e-9


def flat_timing(root):
    # Collect these on the generating filesystem, not after copying the outputs.
    one = clock_window(root, "once", 1)
    nine = clock_window(root, "block", 9)
    return dict(
        single_window_s=one,
        nine_window_s=nine,
        mean_in_block_s=nine / 9,
        estimate_step_s=(nine - one) / 8 if nine > one > 0 else None,
        method="Local modification times of initial and final density writes. A window includes the final readout and file I/O. Resolution depends on the filesystem.",
    )


def separate_distributions():
    # Two distinct static degree-zero synthetic maps. No evolution is claimed.
    u = np.zeros((12, 12, 12, 4))
    u[..., 0] = 1.0
    t = np.zeros((3, 12, 12, 12))
    samples = []
    for bulk in (False, True):
        p = np.zeros_like(u)
        if bulk:
            p[..., 1] = 0.04 / np.sqrt(12**3)
        else:
            p[0, 0, 0, 1] = 0.04
        b, h, low, _ = fields((u, p, t, t), 0)
        obs = peaks(b, h, low, t, 0)
        samples.append({k: obs[k] for k in ("H5_origin", "H5_peak")})
    require(
        abs(samples[0]["H5_origin"] - 1) < 1e-12
        and abs(samples[1]["H5_peak"] - 515 / 12**3) < 1e-12,
        "independent free windows",
    )
    return samples


def synthetic(scores, control, distributions):
    # Use disjoint labels and small box schedules, at the same half-time cadence.
    pairs = {}
    free = {}
    controls = {}
    for n in SIZES:
        controls[n] = dict(control)
        free[n] = [
            dict(distributions[int(i >= n)], time=str(Fraction(i, 2)))
            for i in range(2 * n + 1)
        ]
        for arm in ("C-R", "C-A"):
            pairs[f"{arm}_{n}"] = [
                dict(time=str(Fraction(i, 2)), coarse=dict(scores), fine=dict(scores))
                for i in range(4 * n + 1)
            ]
    return pairs, free, controls


def matrix_case(base, edits=(), condition=None):
    pairs, free, controls = copy.deepcopy(base)
    for name, i, steps, key, val in edits:
        for side in steps.split():
            pairs[name][i][side][key] = val
    if condition:
        condition(pairs, free, controls)
    for rows in pairs.values():
        for r in rows:
            r["difference"] = {
                k: r["fine"][k] - r["coarse"][k] for k in FRACTIONS + RADII
            }
    return decision(pairs, free, controls, sizes=SIZES)


def contrast(unit):
    """Two static D endpoints of equal energy. Move a link excitation, not U.
    This supplies a realizable loss of the specified co-location observable.
    There is no claim of a trajectory connecting these maps.
    """
    from measure_m12_3 import face_energy, energy_map, chart

    u, p, t, e = decode(unit, 12)
    b, _, low, stat = fields((u, p, t, e), 1)
    rows = []
    for i in (0, 6):
        angle = np.zeros_like(t)
        angle[0, i, i, i] = 0.6
        work = float((face_energy(angle, e) - face_energy(t, e)).sum())
        # Exactly the same four-face work is requested at both sites.
        angle[0, i, i, i] = 2 * np.arcsin(np.sqrt(2.4 / work) * np.sin(0.3))
        state = (u, p, angle, e)
        chart(state)
        h = energy_map(state)
        w = peaks(b, h, low, e, 1)
        rows.append(
            dict(
                H=float(h.sum()),
                scores=w["scores"],
                degree=stat["N"],
                gauss=stat["gauss"],
                centers=[r["center"] for r in w["profiles"]],
                state=sha(encode(state)),
            )
        )
    require(
        abs(rows[0]["H"] - rows[1]["H"]) < 1e-10
        and not misses(rows[0]["scores"])
        and misses(rows[1]["scores"]),
        "D spatial contrast",
    )
    return rows


def exercise(root):
    dev = parse_json(read_bytes(root / "development.json"))
    require(
        dev["steps"] == 16 and all(x["n"] in SIZES for x in dev["measurements"]),
        "D boundary",
    )
    require(
        [x["n"] for x in dev["measurements"]] == [12, 12, 8, 8, 12, 12, 12],
        "D dimensions",
    )
    require(
        sum(s.count for _, s in schedule()) == 54604 and len(list(schedule())) == 14,
        "schedule arithmetic",
    )
    # Never use the production evaluation path to stand in for these known D runs.
    z = read_bytes(root / "mix.bin")
    unit = read_bytes(root / "unit.bin")
    require(
        len(z) == 112 * 8**3
        and len(unit) == 112 * 12**3
        and sha(z) == dev["states"]["mix"]["sha256"]
        and sha(unit) == dev["states"]["unit"]["sha256"],
        "D inputs",
    )
    plane = read_bytes(root / "plane.bin")
    require(
        len(plane) == 112 * 12**3 and sha(plane) == dev["states"]["plane"]["sha256"],
        "plane input",
    )
    cases = {
        "sheet": Run("sheet", 12, 1, 0.01, 1, 0),
        "ordinary": Run("ordinary", 8, 1, 0.01, 1, 0),
        "omission": Run("omission", 8, 1, 0.01, 1, 0, True),
        "coarse": Run("coarse", 12, 1, 0.0005, 1, 1),
        "fine": Run("fine", 12, 2, 0.00025, 2, 1),
    }
    records = {}
    for key, s in cases.items():
        records[key] = read_run(
            root / key, s, plane if key == "sheet" else (unit if s.n == 12 else z)
        )
    require(
        all(
            v["stored_volume_order"] == 0 and v["N"] == 0 and v["H"] > 0
            for v in records["sheet"]["frames"]
        ),
        "plane volume omission",
    )
    table = compare_steps(records["coarse"], records["fine"])
    require(
        len(table) == 2 and all(abs(v) < 0.02 for v in table[1]["difference"].values()),
        "D step agreement",
    )
    require(
        all(not misses(row["coarse"]) and not misses(row["fine"]) for row in table),
        "D localization gates",
    )

    def motion(k):
        return records[k], read_bytes(root / k / "state-1.bin")

    expected, gap = independent_step(decode(z, 8), 0.01)
    control = magnetic_readout(motion("ordinary"), motion("omission"), z, expected, gap)
    distributions = separate_distributions()
    base = synthetic(table[0]["coarse"], control, distributions)
    results = {}

    def test(name, want, fn, reason):
        require(name not in results, "duplicate test")
        actual = guarded(fn)
        require(
            actual["verdict"] == want and reason in actual["reason"],
            f"{name} expected {want} ({reason}), received {actual['verdict']} ({actual['reason']})",
        )
        results[name] = dict(expected=want, actual=actual["verdict"], reason=reason)
        return actual

    def trial(name, want, why, edits=(), change=None):
        return test(name, want, lambda: matrix_case(base, edits, change), why)

    def set_at(i, side, key, x, arm="C-R_8"):
        return (arm, i, side, key, x)

    both = "coarse fine"
    eq = [
        set_at(1, both, k, v) for k, v in zip(FRACTIONS, (0.45, 0.43, 0.60, 0.35, 0.50))
    ]
    eq.extend(set_at(1, both, k, v) for k, v in zip(RADII, (2.0, 7.0, 2.0, 7.0)))
    moved = contrast(unit)
    start = synthetic(moved[0]["scores"], control, distributions)
    changes = [set_at(1, both, k, v) for k, v in moved[1]["scores"].items()]
    test(
        "equal_energy_separated_peak",
        "FAIL",
        lambda: matrix_case(start, changes),
        "confirmed loss",
    )
    trial("all_valid", "PASS", "all primary")
    trial("inclusive_limits", "PASS", "all primary", eq)
    fail = set_at(1, both, "B5", 0.44)
    trial("confirmed_same_frame", "FAIL", "confirmed loss", [fail])
    single = [set_at(2, "coarse", "B5", 0.449), set_at(2, "fine", "B5", 0.451)]
    trial("single_time_step", "INVALID", "unconfirmed", single)
    trial("confirmed_plus_single", "FAIL", "confirmed", [fail, *single])
    trial(
        "different_times",
        "INVALID",
        "unconfirmed",
        [*single, set_at(3, "fine", "B5", 0.449), set_at(3, "coarse", "B5", 0.451)],
    )
    trial(
        "different_arms",
        "INVALID",
        "unconfirmed",
        [
            *single,
            set_at(2, "fine", "B5", 0.449, "C-A_8"),
            set_at(2, "coarse", "B5", 0.451, "C-A_8"),
        ],
    )
    trial(
        "different_bounds",
        "INVALID",
        "unconfirmed",
        [*single, set_at(2, "fine", "H5", 0.349), set_at(2, "coarse", "H5", 0.351)],
    )
    trial("bad_launch", "INVALID", "ineligible launch", [set_at(0, both, "B5", 0.44)])
    trial(
        "step_disagreement",
        "INVALID",
        "step disagreement",
        [set_at(2, "coarse", "B5", 0.85)],
    )
    trial(
        "radius_disagreement",
        "INVALID",
        "step disagreement",
        [set_at(2, "fine", "R50B_min", 2.0)],
    )
    trial(
        "numerics_before_fail",
        "INVALID",
        "step disagreement",
        [fail, set_at(2, "coarse", "A5", 0.7)],
    )
    trial(
        "missing_arm",
        "INVALID",
        "missing or extra arm",
        change=lambda p, f, c: p.pop("C-A_12"),
    )
    trial(
        "gap_in_frames",
        "INVALID",
        "primary schedule",
        change=lambda p, f, c: p["C-R_8"].pop(2),
    )
    trial(
        "free_bad_initial",
        "INVALID",
        "free launch",
        change=lambda p, f, c: f[8][0].update(H5_origin=0.74),
    )

    def no_spread(p, f, c):
        for v in f[12][12:]:
            v.update(H5_peak=0.35)

    trial("free_boundary_not_strict", "INVALID", "free dispersion", change=no_spread)
    trial("control_before_fail", "INVALID", "free dispersion", [fail], no_spread)
    trial(
        "no_L_still_active",
        "INVALID",
        "magnetic switch",
        change=lambda p, f, c: c[8].update(omitted_impulse=1e-7),
    )
    trial(
        "no_L_fails_to_fire",
        "INVALID",
        "magnetic discrimination",
        change=lambda p, f, c: c[8].update(delta_P=0.0),
    )
    trial(
        "omission_matches_reference",
        "INVALID",
        "magnetic discrimination",
        change=lambda p, f, c: c[8].update(omitted_error_P=0.0),
    )
    trial(
        "ordinary_wrong",
        "INVALID",
        "magnetic reference",
        change=lambda p, f, c: c[8].update(ordinary_error=1e-6),
    )
    trial(
        "fault_breaks_gauss",
        "INVALID",
        "magnetic Gauss",
        change=lambda p, f, c: c[8].update(omitted_gauss=1e-3),
    )
    trial(
        "NaN_before_FAIL",
        "INVALID",
        "non-finite",
        [fail, set_at(3, "fine", "B5", float("nan"))],
    )
    trial(
        "Inf_before_FAIL",
        "INVALID",
        "non-finite",
        [fail, set_at(3, "fine", "B5", float("inf"))],
    )
    for key in FRACTIONS + RADII:
        bad = 0.1 if key in FRACTIONS else (1.9 if key.endswith("_min") else 7.1)
        trial("loss_" + key, "FAIL", "confirmed loss", [set_at(4, both, key, bad)])

    # Every file attack is applied to an isolated copy of a real development record.
    def after(operation):
        operation()
        return matrix_case(base, [fail])

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        spec = cases["ordinary"]
        copydir = tmp / "ordinary"
        shutil.copytree(root / "ordinary", copydir)
        src = tmp / "input.bin"
        src.write_bytes(z)

        def read():
            return read_run(copydir, spec, read_bytes(src))

        def attack(name, file, mutate, why, run=read):
            buf = file.read_bytes()
            try:
                mutate(file, buf)
                test(name, "INVALID", lambda: after(run), why)
            finally:
                file.write_bytes(buf)

        attack(
            "missing_complete",
            copydir / "complete.json",
            lambda f, b: f.unlink(),
            "complete.json",
        )
        attack(
            "wrong_omit_receipt",
            copydir / "complete.json",
            lambda f, b: f.write_bytes(b.replace(b"false", b"true")),
            "inconsistent complete.json",
        )
        attack(
            "truncated_state",
            copydir / "state-1.bin",
            lambda f, b: f.write_bytes(b[:-8]),
            "binary length",
        )
        attack(
            "wrong_input_identity",
            src,
            lambda f, b: f.write_bytes(bytes([b[0] ^ 1]) + b[1:]),
            "state zero identity",
        )

        def inject(x, offset=0):
            return lambda f, b: f.write_bytes(
                b[:offset] + struct.pack("<d", x) + b[offset + 8 :]
            )

        for label, x in (
            ("NaN", float("nan")),
            ("Inf", float("inf")),
            ("minus_Inf", float("-inf")),
        ):
            for k, f in [
                ("input", src),
                ("output", copydir / "state-1.bin"),
                ("density", copydir / "density-1.bin"),
            ]:
                attack(
                    label + "_" + k,
                    f,
                    inject(x, len(f.read_bytes()) - 8),
                    "non-finite binary field",
                )
        attack(
            "wrong_density", copydir / "density-0.bin", inject(0.5), "density mismatch"
        )
        attack(
            "wrong_window",
            copydir / "frames.jsonl",
            lambda f, b: f.write_bytes(b.replace(b'"branch":0,', b'"branch":0.5,')),
            "initial window",
        )
        attack(
            "JSON_infinity",
            copydir / "frames.jsonl",
            lambda f, b: f.write_bytes(b.replace(b'"branch":0,', b'"branch":1e999,')),
            "non-finite",
        )
        attack(
            "JSON_duplicate",
            copydir / "complete.json",
            lambda f, b: f.write_bytes(b.replace(b'"n":8', b'"n":8,"n":8')),
            "duplicate key",
        )
        attack(
            "spurious_zero_order",
            copydir / "frames.jsonl",
            lambda f, b: f.write_bytes(
                b.replace(b'"max_volume_order":7', b'"max_volume_order":0')
            ),
            "volume order",
        )
        flipped = decode(unit, 12)[0].copy()
        flipped[..., 3] *= -1
        require(
            all(q["degree"] == [-1] * 4 for q in degree(flipped, -1)),
            "reflected degree",
        )
        test(
            "wrong_degree",
            "INVALID",
            lambda: after(lambda: degree(flipped, 1)),
            "wrong degree",
        )
        test(
            "no_release",
            "INVALID",
            lambda: after(lambda: release_contract(tmp, "")),
            "missing independent release",
        )
        test("no_audit", "INVALID", lambda: score(tmp, "missing"), "review.json")
        test(
            "invalid_window_cannot_be_FAIL",
            "INVALID",
            lambda: after(lambda: receipt(copydir, cases["omission"])),
            "complete.json",
        )
    stats = {
        k: dict(
            frames=len(v["frames"]),
            N=v["frames"][-1]["N"],
            stored_orders=[a["stored_volume_order"] for a in v["frames"]],
            H0=v["frames"][0]["H"],
            H=v["frames"][-1]["H"],
            drift=v["frames"][-1]["drift"],
            degree=v["frames"][-1]["rays"],
            orders=v["frames"][-1]["quadrature"],
            gauss=max(f["gauss"] for f in v["frames"]),
            largest_map_error={
                key: max(f["error"][key] for f in v["frames"])
                for key in ("B", "H", "ball")
            },
            output_hash=fingerprint(root, cases[k]),
        )
        for k, v in records.items()
    }
    return dict(
        result="PASS",
        scope="D fixtures only. Verdict rows are synthetic. No primary trajectory.",
        tests=results,
        count=len(results),
        observations=stats,
        static_contrast=moved,
        step_pair=table,
        magnetic=control,
        control_maps=distributions,
        timing=flat_timing(root),
        development=dev,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("development", type=Path)
    args = parser.parse_args()
    print(out_json(exercise(args.development)), end="")
