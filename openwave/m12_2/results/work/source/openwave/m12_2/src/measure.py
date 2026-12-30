"""Numerical readout for the two selected cases in FORMAT.md.

Only observations are accepted. There is no stepper, file loader or verdict here.
The caller screens evidence before either public function is called. In particular,
a trace challenge intentionally breaks the already checked storage identities.
"""

import copy
import csv
import hashlib
import io
import math
from itertools import chain, combinations
from typing import NamedTuple

import numpy as np


from pathlib import Path

_phase = Path(__file__).with_name("phase.txt").read_text(encoding="ascii").strip()
_a, _b = {"design": ("D4", "D5"), "primary": ("C4", "C5")}[_phase]
GRIDS = {_a: (4, 5, 6), _b: (5, 6, 7)}
STEPS = {6: 1.0 / 40, 12: 1.0 / 80, 24: 1.0 / 160}
AXES = "XYZ"
STAGES = ("entry", "P", "B", "X", "Y", "Z", "S", "Z", "Y", "X", "B", "P")
B_EXITS = (2, 10)
VISITS = (3, 4, 5, 7, 8, 9)
MUTANTS = ("B", "BS", "X", "Y", "Z", "S2", "P")
KAPPA = LAMBDA = CHARGE = 0.5
FLOOR = 1e-11
FIRST_LIMIT = STAGE_LIMIT = IMPULSE_LIMIT = RETURN_LIMIT = 3e-12
TRACK_LIMIT = 3e-11
GAUSS_LIMIT = GAUGE_LIMIT = 2e-11
NORM_LIMIT = 1e-11
REFERENCE_LIMIT = 3e-13


class _State(NamedTuple):
    z: np.ndarray
    A: np.ndarray
    E: np.ndarray


class _Input(NamedTuple):
    start: _State
    rho_bar: float
    chi: np.ndarray
    gradient: np.ndarray
    phase: np.ndarray


def _neighbor(field, axis, offset=1):
    """Read r + offset * e_axis by direct integer indexing on the torus."""
    length = field.shape[axis]
    index = [slice(None)] * 3
    index[axis] = (np.arange(length) + offset) % length
    return field[tuple(index)]


def _decode(tag, input_bytes):
    """Use the stored integers, including for the single fixed background."""
    if type(tag) is not str or tag not in GRIDS:
        raise ValueError("This reader accepts only the selected case pair")
    shape = GRIDS[tag]
    volume = math.prod(shape)
    z = np.empty((*shape, 2), dtype=np.complex128)
    A = np.empty((*shape, 3), dtype=np.float64)
    E = np.empty_like(A)
    chi = np.empty(shape, dtype=np.float64)
    rows = csv.DictReader(io.StringIO(input_bytes.decode("ascii"), newline=""))
    numeric = "x y z u0 v0 u1 v1 ax ay az ex ey ez chi".split()
    header = rows.fieldnames or []
    labels = set(header).difference(numeric)
    if len(labels) != 1 or len(header) != 1 + len(numeric) or not set(numeric) <= set(header):
        raise ValueError("Unexpected input columns")
    label = labels.pop()
    matter_sum = 0
    for site, row in zip(np.ndindex(shape), rows, strict=True):
        if row[label] != tag or tuple(int(row[c]) for c in "xyz") != site:
            raise ValueError(f"Wrong case or site at {site}")
        for c in range(2):
            u, v = int(row[f"u{c}"]), int(row[f"v{c}"])
            matter_sum += u * u + v * v
            z[site + (c,)] = complex(u / 128, v / 128)
        for a, name in enumerate("xyz"):
            A[site + (a,)] = int(row["a" + name]) / 64
            E[site + (a,)] = int(row["e" + name]) / (32768 * volume)
        chi[site] = int(row["chi"]) / 32
    gradient = np.stack([_neighbor(chi, a) - chi for a in range(3)], axis=-1)
    return _Input(_State(z, A, E), matter_sum / (16384 * volume), chi,
                  gradient, np.exp(1j * CHARGE * chi))


def _read(record, index, prefix=""):
    fields = (record[prefix + name] for name in _State._fields)
    return _State(*(v if index is None else v[index] for v in fields))


def _location(arm, m, n, stage=None):
    point = {"arm": arm, "m": m, "n": n}
    if stage is not None:
        point.update(stage_index=stage, stage=STAGES[stage])
    return point


def _number(x):
    if np.iscomplexobj(x):
        return {"real": float(x.real), "imag": float(x.imag)}
    return float(x)


def _peak(left, name, where, right=None):
    """One three-dimensional scalar field. Ties use the first C-order site."""
    signed = left if right is None else left - right
    magnitude = np.abs(signed)
    site = tuple(map(int, np.unravel_index(magnitude.argmax(), magnitude.shape)))
    value = float(magnitude[site])
    if not math.isfinite(value):
        raise ArithmeticError(f"Nonfinite {name} peak at {where}, {site}")
    out = dict(where, xyz=list(site), component=name, value=value,
               signed=_number(signed[site]))
    if right is not None:
        out.update(left=_number(left[site]), right=_number(right[site]))
    return out


def _largest(peaks):
    return max(peaks, key=lambda p: p["value"])


def _vector(name, values):
    suffixes = "01" if name == "z" else AXES
    return {name + suffix: values[..., i] for i, suffix in enumerate(suffixes)}


def _components(state):
    return _vector("z", state.z) | _vector("A", state.A) | _vector("E", state.E)


def _report(left, where, right=None):
    peaks = {name: _peak(values, name, where, None if right is None else right[name])
             for name, values in left.items()}
    return {"peak": _largest(peaks.values()), "components": peaks}


def _distance(left, right, where):
    return _report(_components(left), where, _components(right))


def _density(z):
    re2, im2 = z.real * z.real, z.imag * z.imag
    squares = zip(re2[..., 0].flat, im2[..., 0].flat,
                  re2[..., 1].flat, im2[..., 1].flat)
    return np.fromiter(map(math.fsum, squares), dtype=np.float64).reshape(z.shape[:3])


def _gauss(E, rho, rho_bar):
    divergence = np.zeros_like(rho)
    for a in range(3):
        outgoing = E[..., a]
        divergence += outgoing - _neighbor(outgoing, a, -1)
    return divergence - CHARGE * (rho - rho_bar)


def _plaquettes(A):
    flux = {}
    for a, b in combinations(range(3), 2):
        ab = _neighbor(A[..., b], a) - A[..., b]
        ba = _neighbor(A[..., a], b) - A[..., a]
        flux[a, b] = ab - ba
    return flux


def _force(flux):
    """Independent static check of b. All prescribed impulses use archived b."""
    result = []
    for a in range(3):
        total = np.zeros_like(flux[0, 1])
        for b in range(3):
            if a != b:
                oriented = flux[a, b] if a < b else -flux[b, a]
                total += oriented - _neighbor(oriented, b, -1)
        result.append(total)
    return np.stack(result, axis=-1)


def _energy(state, rho):
    """Sum elementary real terms once for H and separately for the breakdown."""
    terms = {}
    for a, axis in enumerate(AXES):
        terms["electric_" + axis] = (0.5 * np.square(state.E[..., a]),)
        link = np.exp(1j * CHARGE * state.A[..., a])
        difference = _neighbor(state.z, a) - link[..., None] * state.z
        for c in range(2):
            dz = difference[..., c]
            terms[f"hopping_{axis}_z{c}"] = (KAPPA * np.square(dz.real),
                                             KAPPA * np.square(dz.imag))
    for (a, b), field in _plaquettes(state.A).items():
        terms["magnetic_" + AXES[a] + AXES[b]] = (0.5 * np.square(field),)
    terms["onsite"] = (0.5 * LAMBDA * np.square(rho),)

    def total(arrays):
        return math.fsum(chain.from_iterable(v.flat for v in arrays))

    return total(chain.from_iterable(terms.values())), {
        name: total(arrays) for name, arrays in terms.items()
    }


def _observables(state, rho_bar, where):
    rho = _density(state.z)
    energy, terms = _energy(state, rho)
    by_component = {}
    for c in range(2):
        z = state.z[..., c]
        by_component[f"z{c}"] = math.fsum(chain(np.square(z.real).flat, np.square(z.imag).flat))
    norm = math.fsum(rho.flat)
    if not math.isfinite(norm) or not math.isfinite(energy):
        raise ArithmeticError(f"Nonfinite norm or energy at {where}")
    return {"N": norm, "N_components": by_component, "H": energy, "H_terms": terms,
            "gauss": _peak(_gauss(state.E, rho, rho_bar), "G", where)}


def _relative(value, start, name, where):
    if start <= 0:
        raise ArithmeticError(f"Nonpositive initial {name} at {where}")
    signed = value / start - 1.0
    if not math.isfinite(signed):
        raise ArithmeticError(f"Nonfinite relative {name} at {where}")
    return dict(where, xyz=None, component=name, value=abs(signed), signed=signed,
                initial=start, current=value, difference=value - start)


def _gauge(state, raw):
    return _State(raw.phase[..., None] * state.z, state.A + raw.gradient, state.E)


def _ordinary(m, records, raw):
    """Read the four forward families and the saved return, without trace data."""
    arms = {"C": (records["C"], ""), "R12": (records["R12"], ""),
            "R16": (records["R16"], ""), "gauge": (records["C"], "gauge_")}
    counts = {arm: int(record[prefix + "z"].shape[0])
              for arm, (record, prefix) in arms.items()}
    for arm, (record, prefix) in arms.items():
        lengths = [record[prefix + field].shape[0] for field in _State._fields]
        if lengths != [m + 1] * 3:
            raise ValueError(f"{arm} m={m} has snapshot counts {lengths}")

    snapshots = []
    for n in range(m + 1):
        states = {arm: _read(record, n, prefix) for arm, (record, prefix) in arms.items()}
        observables = {}
        for arm, state in states.items():
            where = _location(arm, m, n)
            obs = _observables(state, raw.rho_bar, where)
            base = snapshots[0]["states"][arm] if n else obs
            obs["norm_error"] = _relative(obs["N"], base["N"], "N", where)
            obs["energy_error"] = _relative(obs["H"], base["H"], "H", where)
            observables[arm] = obs
        snapshots.append({
            "n": n, "states": observables,
            "candidate_gap": _distance(states["C"], states["R12"], _location("C-R12", m, n)),
            "degree_gap": _distance(states["R12"], states["R16"], _location("R12-R16", m, n)),
            "gauge_gap": _distance(states["gauge"], _gauge(states["C"], raw),
                                   _location("gauge-G(C)", m, n)),
        })

    returned = _distance(_read(records["C"], None, "return_"), _read(records["C"], 0),
                         _location("return-C0", m, 0))
    health = {}
    for arm in arms:
        health[arm] = {
            "gauss": _largest(s["states"][arm]["gauss"] for s in snapshots),
            "norm": _largest(s["states"][arm]["norm_error"] for s in snapshots),
        }
    maxima = {
        "first": snapshots[1]["candidate_gap"]["peak"],
        "track": _largest(s["candidate_gap"]["peak"] for s in snapshots),
        "reverse": returned["peak"],
        "gauge0": snapshots[0]["gauge_gap"]["peak"],
        "gauge": _largest(s["gauge_gap"]["peak"] for s in snapshots),
        "gauss": health["C"]["gauss"], "norm": health["C"]["norm"],
        "reference_gap": _largest(s["degree_gap"]["peak"] for s in snapshots),
        "reference_gauss": _largest(health[r]["gauss"] for r in ("R12", "R16")),
        "reference_norm": _largest(health[r]["norm"] for r in ("R12", "R16")),
    }
    return {"counts": counts, "snapshots": snapshots, "return": returned,
            "health": health, "maxima": maxima}


def _increment(record, stage):
    # The two sides of each measured B come exclusively from adjacent trace exits.
    return record["trace_E"][stage] - record["trace_E"][stage - 1]


def _kick(m, reference):
    return (STEPS[m] / 2) * reference["b"]


def _trace(m, arm, record, reference):
    stages = []
    for i, stage in enumerate(STAGES):
        gap = _distance(_read(record, i, "trace_"), _read(reference, i, "trace_"),
                        _location(arm + "-R12", m, 1 if i else 0, i))
        stages.append({"index": i, "stage": stage, "gap": gap})

    impulses = {}
    target = _vector("E", _kick(m, reference))
    for j, i in enumerate(B_EXITS, 1):
        where = _location(arm, m, 1, i)
        delta = _vector("E", _increment(record, i))
        impulses[f"b{j}"] = {
            "increment": _report(delta, where),
            "gap": _report(delta, where, target),
        }
    return {"stages": stages, "maximum": _largest(s["gap"]["peak"] for s in stages[1:]),
            "impulses": impulses}


def _reference_activity(m, ref):
    """Separate measured changes across each exit from the archived b and Q."""
    flux = _plaquettes(ref["trace_A"][1])
    mid = _location("R12", m, 1, 1)
    stored = _vector("b", ref["b"])
    direct = _vector("b", _force(flux))
    result = {
        "flux": _report({"F" + AXES[a] + AXES[b]: v for (a, b), v in flux.items()}, mid),
        "force": _report(stored, mid),
        "force_direct": _report(direct, mid),
        "direct_minus_stored": _report(direct, mid, stored),
        "K": _report(_vector("E", _kick(m, ref)), mid),
        "changes": [],
    }
    lower = {"p_shift": [], "axis_kick": [], "matter_change": []}
    for i, name in enumerate(STAGES[1:], 1):
        where = _location("R12", m, 1, i)
        before, after = _read(ref, i - 1, "trace_"), _read(ref, i, "trace_")
        change = _distance(after, before, where)
        item = {"index": i, "stage": name, "exit_minus_entry": change}
        peaks = change["components"]
        if name == "P":
            lower["p_shift"].extend(peaks["A" + axis] for axis in AXES)
        if i in VISITS or name == "S":
            lower["matter_change"].extend(peaks[c] for c in ("z0", "z1"))
        if i in VISITS:
            a = AXES.index(name)
            visit = VISITS.index(i)
            current = ref["Q"][visit]
            lower["axis_kick"].append(peaks["E" + name])
            item["current_index"] = visit
            item["Q"] = _peak(current, "Q" + name, where)
            item["kick_minus_target"] = _peak(after.E[..., a] - before.E[..., a],
                                               "E" + name, where, -CHARGE * current)
        if name == "B":
            item["kick_minus_target"] = _report(_vector("E", _increment(ref, i)), where,
                                                _vector("E", _kick(m, ref)))
        result["changes"].append(item)
    result["activity_peaks"] = lower
    return result


def _level(m, records, raw):
    ordinary = _ordinary(m, records, raw)
    trace = _trace(m, "C", records["C"], records["R12"])
    extrema = {k: ordinary["maxima"][k] for k in
               ("first", "track", "reverse", "gauge0", "gauge", "gauss", "norm")}
    extrema["stages"] = trace["maximum"]
    for key, impulse in trace["impulses"].items():
        extrema[key] = impulse["gap"]["peak"]
    extrema["energy"] = ordinary["snapshots"][-1]["states"]["C"]["energy_error"]
    summary = {k: peak["value"] for k, peak in extrema.items()}
    summary["snapshots"] = ordinary["counts"]
    details = {"m": m, "h": STEPS[m], "ordinary": ordinary, "trace": trace,
               "reference_activity": _reference_activity(m, records["R12"]),
               "readouts": extrema}
    return summary, details


def _eligibility(raw, levels):
    origin = _location("input", None, 0)
    initial = _observables(raw.start, raw.rho_bar, origin)
    coarse = levels["6"]["reference_activity"]
    candidates = {
        "amplitude": _report(_vector("z", raw.start.z), origin)["components"],
        "gauge_gradient": _report(_vector("Dchi", raw.gradient), origin)["components"],
        "flux": coarse["flux"]["components"], "force": coarse["force"]["components"],
    }
    lower = {k: list(group.values()) for k, group in candidates.items()}
    lower.update(coarse["activity_peaks"])
    minima = {k: min(group, key=lambda p: p["value"]) for k, group in lower.items()}
    maxima = {"gauss0": initial["gauss"]}
    for key in ("reference_gap", "reference_gauss", "reference_norm"):
        maxima[key] = _largest(level["ordinary"]["maxima"][key] for level in levels.values())
    summary = {"H0": initial["H"], "N0": initial["N"]}
    summary.update({k: p["value"] for k, p in (minima | maxima).items()})
    return summary, {"rho_bar": raw.rho_bar, "initial": initial, "applicable_peaks": lower,
                     "minima": minima, "maxima": maxima}


def _pair(x, y):
    """Report the unrounded ordered pair, never dividing at or below the floor."""
    if not (math.isfinite(x) and math.isfinite(y) and x >= 0 and y >= 0):
        raise ArithmeticError("Invalid refinement magnitude")
    ratio = None
    if y > FLOOR:
        ratio = x / y
        if not math.isfinite(ratio):
            raise ArithmeticError("Nonfinite refinement ratio")
        decision = "PASS" if 3.5 <= ratio <= 4.5 else "FAIL"
    elif x > 4.5 * FLOOR:
        decision = "FAIL"
    else:
        decision = "INCONCLUSIVE"
    return {"x": x, "y": y, "floor": FLOOR, "ratio": ratio, "decision": decision}


def _refinement(data, levels):
    reports = {}
    endpoints = {}
    for arm in ("C", "R12"):
        energy = {}
        for m in STEPS:
            last = levels[str(m)]["ordinary"]["snapshots"][m]
            energy[str(m)] = last["states"][arm]["energy_error"]
        state = {}
        for m in (6, 12):
            where = dict(_location(arm, m, m), right_m=2 * m, right_n=2 * m)
            state[str(m)] = _distance(_read(data[m][arm], m),
                                      _read(data[2 * m][arm], 2 * m), where)
        pairs = {
            "energy_6_12": _pair(energy["6"]["value"], energy["12"]["value"]),
            "energy_12_24": _pair(energy["12"]["value"], energy["24"]["value"]),
            "state_6_12": _pair(state["6"]["peak"]["value"], state["12"]["peak"]["value"]),
        }
        reports[arm] = {"energy": energy, "state_diff": state, "pairs": pairs}
    for key, level in levels.items():
        candidate = reports["C"]["energy"][key]
        reference = reports["R12"]["energy"][key]
        difference = candidate["value"] - reference["value"]
        endpoints[key] = {
            "candidate_gap": level["ordinary"]["snapshots"][-1]["candidate_gap"],
            "e_C_minus_e_R12": difference, "absolute_difference": abs(difference),
            "signed_drift_difference": candidate["signed"] - reference["signed"],
        }
    changes = {key: pair["decision"] != reports["R12"]["pairs"][key]["decision"]
               for key, pair in reports["C"]["pairs"].items()}
    reports.update(endpoints=endpoints, decision_changed=changes,
                   sensitive_to_implementation=any(changes.values()))
    return {k: v["peak"]["value"] for k, v in reports["C"]["state_diff"].items()}, reports


def _signed_test(actual, predicted, where):
    return {"observed_change": _report(actual, where),
            "predicted_change": _report(predicted, where),
            "residual": _report(actual, where, predicted)}


def _fault(name, records, rho_bar):
    """One already executed mutation. Never infer a trajectory from its fault."""
    mutant, clean, ref = records[name], records["C"], records["R12"]
    observed, original, target = (_read(record, 1) for record in (mutant, clean, ref))
    against_ref = _distance(observed, target, _location(name + "-R12", 6, 1))
    against_clean = _distance(observed, original, _location(name + "-C", 6, 1))
    clean_gap = _distance(original, target, _location("C-R12", 6, 1))
    trace = _trace(6, name, mutant, ref)
    fields = _gauss(observed.E, _density(observed.z), rho_bar)
    clean_fields = _gauss(original.E, _density(original.z), rho_bar)
    info = {
        "against_reference": against_ref, "against_clean": against_clean,
        "clean_against_reference": clean_gap["peak"], "trace": trace,
        "gauss": _peak(fields, "G", _location(name, 6, 1)),
        "clean_gauss": _peak(clean_fields, "G", _location("C", 6, 1)),
        "gauss_change": _peak(fields, "G", _location(name + "-C", 6, 1), clean_fields),
    }

    if name == "BS":
        summary = {"endpoint": against_clean["peak"]["value"],
                   "reference": against_ref["peak"]["value"]}
        for j, (i, sign) in enumerate(zip(B_EXITS, (-1, 1)), 1):
            key = f"b{j}"
            comparison = _signed_test(
                _vector("E", _increment(mutant, i) - _increment(clean, i)),
                _vector("E", sign * _kick(6, ref) / 2),
                _location("BS-C", 6, 1, i),
            )
            info[key] = comparison
            summary[key + "_gap"] = trace["impulses"][key]["gap"]["peak"]["value"]
            summary[key + "_residual"] = comparison["residual"]["peak"]["value"]
        clean_passes = clean_gap["peak"]["value"] < FIRST_LIMIT
        info["clean_endpoint_passes"] = clean_passes
        info["ordinary_insensitivity"] = (
            summary["reference"] < FIRST_LIMIT and summary["endpoint"] < FIRST_LIMIT
            if clean_passes else None
        )
        info["stage_test_rejects"] = trace["maximum"]["value"] >= STAGE_LIMIT
        return summary, info

    names = {"B": ("EX", "EY", "EZ"), "P": ("AX", "AY", "AZ"),
             "S2": ("z1",), "X": ("EX",), "Y": ("EY",), "Z": ("EZ",)}[name]
    gap = _largest(against_ref["components"][c] for c in names)
    summary = {"gap": gap["value"]}
    info.update(specified_gap=gap, violates_first_limit=gap["value"] >= FIRST_LIMIT)
    where = _location(name + "-C", 6, 1)
    if name == "B":
        info["signed_test"] = _signed_test(
            _vector("E", observed.E - original.E),
            _vector("E", -2 * STEPS[6] * ref["b"]), where)
    elif name in AXES:
        a = AXES.index(name)
        first = next(j for j, stage in enumerate(VISITS) if STAGES[stage] == name)
        info["current_index"] = first
        info["signed_test"] = _signed_test(
            {"E" + name: observed.E[..., a] - original.E[..., a]},
            {"E" + name: 2 * CHARGE * ref["Q"][first]}, where)
    if "signed_test" in info:
        summary["residual"] = info["signed_test"]["residual"]["peak"]["value"]
    return summary, info


def _start_checks(data, raw):
    checks = {}
    for m in STEPS:
        at_level = {}
        for arm, record in data[m].items():
            start = _read(record, 0)
            exact = {name: _same_array(a, b)
                     for name, a, b in zip(_State._fields, start, raw.start)}
            exact["rho_bar"] = float(record["rho_bar"]) == raw.rho_bar
            if arm == "C":
                exact["chi"] = _same_array(record["chi"], raw.chi)
            at_level[arm] = exact
        checks[str(m)] = at_level
    return checks


def analyze(tag, input_bytes, data):
    """Return a summary with empty receipts, and full JSON-compatible measurements."""
    raw = _decode(tag, input_bytes)
    if data.keys() != STEPS.keys():
        raise ValueError("Expected exactly the three screened levels")
    row = {"pin": hashlib.sha256(input_bytes).hexdigest(), "receipts": {},
           "levels": {}, "faults": {}}
    details = {"tag": tag, "grid": list(GRIDS[tag]), "pin": row["pin"],
               "starts": _start_checks(data, raw), "levels": {}, "faults": {}}
    details["starts_match"] = all(ok for level in details["starts"].values()
                                  for arm in level.values() for ok in arm.values())
    with np.errstate(over="raise", divide="raise", invalid="raise"):
        for m in STEPS:
            row["levels"][str(m)], details["levels"][str(m)] = _level(m, data[m], raw)
        row["eligibility"], details["eligibility"] = _eligibility(raw, details["levels"])
        row["state_diff"], details["refinement"] = _refinement(data, details["levels"])
        for arm in MUTANTS:
            row["faults"][arm], details["faults"][arm] = _fault(arm, data[6], raw.rho_bar)
    return row, details


# Numeric challenges begin only after the external evidence screen.
ADD = 1e-5
SCALE = 1.001


class _Edit(NamedTuple):
    receipt: str
    m: int
    arm: str
    field: str
    index: tuple


def _edits():
    link = (0, 0, 0, 0)
    for n, label in ((1, "early_link"), (3, "interior_link"), (6, "late_link")):
        yield _Edit(label, 6, "C", "E", (n, *link))
    yield _Edit("reference_16", 6, "R16", "E", (3, *link))
    yield _Edit("return_link", 6, "C", "return_A", link)
    yield _Edit("gauge_link", 6, "C", "gauge_A", (1, *link))
    yield _Edit("matter_scale", 6, "C", "z", (1,))
    for m in STEPS:
        for i in range(1, len(STAGES)):
            if i in B_EXITS:
                label = "b1_trace_edit" if i == B_EXITS[0] else "b2_trace_edit"
                yield _Edit(label, m, "C", "trace_E", (i, *link))
            else:
                yield _Edit("other_stage_edits", m, "C", "trace_z", (i, 0, 0, 0, 1))


def _same_array(a, b):
    return a.shape == b.shape and a.dtype == b.dtype and a.tobytes() == b.tobytes()


def _same_record(a, b):
    return a.keys() == b.keys() and all(_same_array(a[k], b[k]) for k in a)


def _edit_one(spec, data, trial):
    """Apply one edit and independently check its binary64 result and support."""
    key, m, arm, field, index = spec
    saved = data[m][arm][field]
    changed = trial[m][arm][field]
    if np.shares_memory(saved, changed):
        raise ValueError("Challenge copy aliases retained data")
    expected = saved.copy()
    before = saved[index]
    log = {"receipt": key, "m": m, "arm": arm, "field": field, "index": list(index)}
    if key == "matter_scale":
        changed.real[index] *= SCALE
        changed.imag[index] *= SCALE
        for site in np.ndindex(before.shape):
            value = before[site]
            expected[index + site] = complex(float(value.real) * SCALE, float(value.imag) * SCALE)
        after = changed[index]
        difference = after - before
        by_component = _report(_vector("z", difference), _location("scaled-C", m, 1))
        nonzero = all(p["value"] > 0 for p in by_component["components"].values())
        log.update(n=1, factor=SCALE, scope="all sites, both amplitudes", peaks=by_component,
                   before={"real": before.real.tolist(), "imag": before.imag.tolist()},
                   after={"real": after.real.tolist(), "imag": after.imag.tolist()},
                   signed_change={"real": difference.real.tolist(), "imag": difference.imag.tolist()})
    else:
        if field == "trace_z":
            changed.real[index] += ADD
            expected[index] = complex(float(before.real) + ADD, float(before.imag))
            component = "real(z1)"
        else:
            changed[index] += ADD
            expected[index] = float(before) + ADD
            component = "AX" if field.endswith("A") else "EX"
        after = changed[index]
        nonzero = bool(after.real > before.real)
        log.update(xyz=[0, 0, 0], component=component, add=ADD, before=_number(before),
                   after=_number(after), expected_after=_number(expected[index]),
                   signed_change=_number(after - before))
        if field.startswith("trace_"):
            log.update(n=1, stage_index=index[0], stage=STAGES[index[0]])
        else:
            log["n"] = 0 if field == "return_A" else index[0]
    log["signed_change_verified"] = nonzero and _same_array(expected, changed)
    unexpected = []
    checked = 0
    for level, records in data.items():
        for family, record in records.items():
            for name, array in record.items():
                if (level, family, name) == (m, arm, field):
                    continue
                checked += 1
                if not _same_array(array, trial[level][family][name]):
                    unexpected.append([level, family, name])
    log.update(other_arrays_checked=checked, unexpected_changes=unexpected,
               other_arrays_unchanged=not unexpected)
    return log


def _threshold(before, after, limit):
    old, new = before["value"], after["value"]
    return {"limit": limit, "required": "below", "before": before, "after": after,
            "metric_change": new - old, "already_rejected": old >= limit,
            "edited_rejected": new >= limit, "crossed": old < limit <= new,
            "masked_failure": new < limit <= old}


def _control(old, new, show=lambda value: value):
    """Compare complete reports, retaining compact values for the edit log."""
    return {"unchanged": old == new, "before": show(old), "after": show(new)}


def _trace_controls(before, after, i):
    controls = {}

    def others(level):
        return {str(s["index"]): s["gap"] for s in level["trace"]["stages"]
                if s["index"] != i}

    def values(gaps):
        return {k: v["peak"]["value"] for k, v in gaps.items()}

    controls["other_stages"] = _control(others(before), others(after), values)
    for j, stage in enumerate(B_EXITS, 1):
        if i != stage:
            key = f"b{j}"
            controls[key] = _control(before["trace"]["impulses"][key],
                                     after["trace"]["impulses"][key],
                                     lambda impulse: impulse["gap"]["peak"]["value"])

    def ordinary_values(report):
        readings = {k: p["value"] for k, p in report["maxima"].items()}
        readings["energy"] = report["snapshots"][-1]["states"]["C"]["energy_error"]["value"]
        return readings

    controls["ordinary"] = _control(before["ordinary"], after["ordinary"], ordinary_values)
    return controls


def _challenge(spec, raw, data, levels, refinement):
    trial = copy.deepcopy(data)
    log = _edit_one(spec, data, trial)
    key, m, arm, field, index = spec
    old = levels[str(m)]
    _, new = _level(m, trial[m], raw)
    edited_levels = levels | {str(m): new}
    tests, controls = {}, {}

    def check(label, metric, limit):
        tests[label] = _threshold(metric(old), metric(new), limit)

    def reading(label, limit):
        check(label, lambda level: level["readouts"][label], limit)

    def snapshot(label, metric, limit):
        check(label, lambda level: metric(level["ordinary"]["snapshots"][index[0]]), limit)

    if arm == "R16":
        snapshot("degree_gap_at_edit", lambda s: s["degree_gap"]["peak"], REFERENCE_LIMIT)
        check("level_reference_gap", lambda level: level["ordinary"]["maxima"]["reference_gap"],
              REFERENCE_LIMIT)
        tests["reference_gap"] = _threshold(
            _eligibility(raw, levels)[1]["maxima"]["reference_gap"],
            _eligibility(raw, edited_levels)[1]["maxima"]["reference_gap"], REFERENCE_LIMIT)
        controls["R12"] = {"unchanged": all(
            _same_record(data[k]["R12"], trial[k]["R12"]) for k in STEPS)}
    elif field == "E":
        if index[0] == 1:
            reading("first", FIRST_LIMIT)
        else:
            controls["first"] = _control(old["ordinary"]["snapshots"][1]["candidate_gap"],
                                         new["ordinary"]["snapshots"][1]["candidate_gap"],
                                         lambda gap: gap["peak"]["value"])
        snapshot("track_at_edit", lambda s: s["candidate_gap"]["peak"], TRACK_LIMIT)
        snapshot("gauss_at_edit", lambda s: s["states"]["C"]["gauss"], GAUSS_LIMIT)
        reading("track", TRACK_LIMIT)
        reading("gauss", GAUSS_LIMIT)
    elif field == "return_A":
        reading("reverse", RETURN_LIMIT)
    elif field == "gauge_A":
        snapshot("gauge_at_edit", lambda s: s["gauge_gap"]["peak"], GAUGE_LIMIT)
        reading("gauge", GAUGE_LIMIT)
        controls["gauge0"] = _control(old["readouts"]["gauge0"], new["readouts"]["gauge0"])
    elif field == "z":
        snapshot("norm_at_edit", lambda s: s["states"]["C"]["norm_error"], NORM_LIMIT)
        reading("norm", NORM_LIMIT)
    else:
        i = index[0]
        check("stage_at_edit", lambda level: level["trace"]["stages"][i]["gap"]["peak"],
              STAGE_LIMIT)
        reading("stages", STAGE_LIMIT)
        if i in B_EXITS:
            reading("b1" if i == B_EXITS[0] else "b2", IMPULSE_LIMIT)
        controls.update(_trace_controls(old, new, i))
        _, edited_refinement = _refinement(trial, edited_levels)
        controls["refinement"] = _control(
            refinement, edited_refinement,
            lambda report: {a: report[a]["pairs"] for a in ("C", "R12")})

    masked = any(t["masked_failure"] for t in tests.values())
    demonstrated = (log["signed_change_verified"] and log["other_arrays_unchanged"]
                    and bool(tests) and all(t["edited_rejected"] for t in tests.values())
                    and all(c["unchanged"] for c in controls.values()))
    status = "DEMONSTRATED" if demonstrated else ("INCONCLUSIVE" if masked else "MISSED")
    log.update(metrics=tests, controls=controls, status=status, demonstrated=demonstrated)
    return log


def challenges(tag, input_bytes, data, on_edit=None):
    """Return only the ten numerical receipts, with one log per fresh copy."""
    raw = _decode(tag, input_bytes)
    expected = {"early_link": 1, "late_link": 1, "return_link": 1, "gauge_link": 1,
                "matter_scale": 1, "interior_link": 1, "reference_16": 1,
                "b1_trace_edit": 3, "b2_trace_edit": 3, "other_stage_edits": 27}
    with np.errstate(over="raise", divide="raise", invalid="raise"):
        levels = {str(m): _level(m, data[m], raw)[1] for m in STEPS}
        _, refinement = _refinement(data, levels)
        edits = []
        for spec in _edits():
            log = _challenge(spec, raw, data, levels, refinement)
            if on_edit is not None:
                on_edit(log)
            edits.append(log)
    receipts = {}
    for key, count in expected.items():
        group = [edit for edit in edits if edit["receipt"] == key]
        unique = {(e["m"], e["field"], tuple(e["index"])) for e in group}
        receipts[key] = len(group) == len(unique) == count and all(e["demonstrated"] for e in group)
    return receipts, {"tag": tag, "pin": hashlib.sha256(input_bytes).hexdigest(),
                      "expected_counts": expected, "edits": edits}
