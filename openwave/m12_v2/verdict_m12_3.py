"""Score a complete M12.3 record from its files. A summary is never an input."""

import sys
from fractions import Fraction
from measure_m12_3 import FRACTIONS, RADII, finite_tree, misses, out_json, require
from reader_m12_3 import arguments, evaluate, valid_number


def checked_magnetic(v):
    require(
        set(v)
        == {
            "reference_gap",
            "ordinary_error",
            "delta_P",
            "omitted_error_P",
            "ordinary_impulse",
            "omitted_impulse",
            "ordinary_gauss",
            "omitted_gauss",
        }
        and all(valid_number(x) and x >= 0 for x in v.values()),
        "magnetic evidence",
    )
    require(
        v["reference_gap"] <= 1e-12 and v["ordinary_error"] <= 1e-11,
        "magnetic reference",
    )
    require(v["ordinary_impulse"] > 0 and v["omitted_impulse"] == 0, "magnetic switch")
    require(max(v["ordinary_gauss"], v["omitted_gauss"]) <= 1e-10, "magnetic Gauss")
    require(
        v["delta_P"] > 1e-10 and v["omitted_error_P"] > 1e-11, "magnetic discrimination"
    )


def free_check(frames, n):
    require(
        [f["time"] for f in frames] == [str(Fraction(i, 2)) for i in range(2 * n + 1)],
        "free schedule",
    )
    require(
        all(
            valid_number(f[k]) and -1e-12 <= f[k] <= 1 + 1e-12
            for f in frames
            for k in ("H5_origin", "H5_peak")
        )
        and all(f["H5_origin"] <= f["H5_peak"] + 1e-12 for f in frames),
        "free fractions",
    )
    require(frames[0]["H5_origin"] >= 0.75, "free launch")
    floor = min(f["H5_peak"] for f in frames[n:])
    require(floor < 0.35, "free dispersion")
    return floor


def decision(pairs, free, controls, *, sizes=(18, 24)):
    """§6, after binary, authorization and completeness checks by the reader."""
    finite_tree([pairs, free, controls])
    expected = {f"{a}_{n}" for n in sizes for a in ("C-R", "C-A")}
    require(
        set(pairs) == expected and set(free) == set(controls) == set(sizes),
        "missing or extra arm",
    )
    confirmed = []
    single = []
    discrepancies = []
    largest = {k: 0.0 for k in FRACTIONS + RADII}
    dispersion = {}
    for n in sizes:
        checked_magnetic(controls[n])
        dispersion[n] = free_check(free[n], n)
        for arm in ("C-R", "C-A"):
            label = f"{arm}_{n}"
            rows = pairs[label]
            require(
                [r["time"] for r in rows]
                == [str(Fraction(i, 2)) for i in range(4 * n + 1)],
                "primary schedule",
            )
            for index, row in enumerate(rows):
                c, f = row["coarse"], row["fine"]
                a, b = set(misses(c)), set(misses(f))
                require(not (index == 0 and (a or b or c != f)), "ineligible launch")
                diff = {k: f[k] - c[k] for k in FRACTIONS + RADII}
                require(row["difference"] == diff, "incorrect signed difference")
                for k, dx in diff.items():
                    largest[k] = max(abs(dx), largest[k])
                    if abs(dx) > (0.02 if k in FRACTIONS else 0.5):
                        discrepancies.append([label, row["time"], k, dx])
                for k in sorted(a | b):
                    item = dict(
                        case=label, time=row["time"], quantity=k, coarse=c[k], fine=f[k]
                    )
                    if k in a and k in b:
                        confirmed.append(item)
                    else:
                        single.append(item)
    result = dict(
        confirmed=confirmed,
        unconfirmed=single,
        step_disagreements=discrepancies,
        max_step_difference=largest,
        free_min_peak=dispersion,
        magnetic=controls,
    )
    if discrepancies:
        return dict(result, verdict="INVALID", reason="step disagreement")
    if confirmed:
        return dict(result, verdict="FAIL", reason="confirmed loss")
    if single:
        return dict(result, verdict="INVALID", reason="unconfirmed loss")
    return dict(result, verdict="PASS", reason="all primary and control gates met")


def guarded(operation):
    # The same exception boundary applies to decoding, numeric checks and decisions.
    # An aborted computation never creates a physical negative.
    try:
        answer = operation()
        finite_tree(answer)
        require(answer["verdict"] in ("PASS", "FAIL", "INVALID"), "missing verdict")
        return answer
    except Exception as exc:
        return dict(verdict="INVALID", reason=type(exc).__name__ + " " + str(exc))


def score(root, release_sha):
    from record_m12_3 import reviewed

    review_digest = reviewed(root, release_sha)
    data = evaluate(root, release_sha)
    data["provenance"]["review"] = review_digest
    result = decision(data["pairs"], data["free"], data["controls"])
    result["provenance"] = data["provenance"]
    return result


if __name__ == "__main__":
    args = arguments(__doc__)
    result = guarded(lambda: score(args.record, args.release_sha256))
    print(out_json(result), end="")
    sys.exit({"PASS": 0, "FAIL": 1, "INVALID": 2}[result["verdict"]])
