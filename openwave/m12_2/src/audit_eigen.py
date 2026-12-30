"""Independent, read-only M12 audit of the selected pair. See FORMAT.md."""

from __future__ import annotations

import csv
import hashlib
import io
import json
import math
import os
from pathlib import Path
import sys
from typing import NamedTuple
import zipfile


# Data selection only. This implementation decodes the integer rows itself.
CASES = {
    "design": {
        "D4": ((4, 5, 6), "42bfb0dfc7c2639faaeca67393e47abe28336d05daa9dcd9d3ab3dc096807c12"),
        "D5": ((5, 6, 7), "830d64fd5d4227bbf427182887c22ee7d22064bdc6ac901b65ae6aea56035378"),
    },
    "primary": {
        "C4": ((4, 5, 6), "205640e07ba63f5b1bd620ea95e92f6ef896e8dffef85aeefaadee27f972c49a"),
        "C5": ((5, 6, 7), "51153b2ffc977a7685977a6cece2dd1fa63e9277827d4a9547482c53b38b9296"),
    },
}[Path(__file__).with_name("phase.txt").read_text(encoding="ascii").strip()]
STEPS = {6: 1.0 / 40, 12: 1.0 / 80, 24: 1.0 / 160}
MUTANTS = ("B", "BS", "X", "Y", "Z", "S2", "P")
STAGES = ("entry", "P", "B", "X", "Y", "Z", "S", "Z", "Y", "X", "B", "P")
VISITS = (3, 4, 5, 7, 8, 9)
AXES = (0, 1, 2, 2, 1, 0)
KICKS = (2, 10)
FIELDS = ("z", "A", "E")
KAPPA = LAMBDA = CHARGE = 0.5
ORDER = 8
FIRST_LIMIT = 3e-12
FLOOR = 1e-11


class AuditError(Exception):
    """Fixed, safe-to-print messages only."""


def require(ok, message):
    if not ok:
        raise AuditError(message)


def reason(error):
    # Raw exceptions may contain absolute paths or untrusted archive content.
    return str(error) if isinstance(error, AuditError) else type(error).__name__


def runtime(info):
    global np, NODES, WEIGHTS

    info.update(interpreter=sys.implementation.name, python=sys.version.split()[0],
                system=sys.platform, machine=os.uname().machine, byteorder=sys.byteorder)
    require(sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 12, 16),
            "CPython 3.12.16 required")
    require(sys.byteorder == "little" and sys.float_info.mant_dig == 53
            and sys.float_info.rounds == 1, "Little-endian round-to-nearest binary64 required")
    controls = ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "GOTO_NUM_THREADS",
                "OMP_THREAD_LIMIT")
    for key in controls:
        os.environ[key] = "1"
    info["threads_requested"] = {key: 1 for key in controls}
    require("numpy" not in sys.modules, "NumPy loaded before setting thread controls")
    import numpy as np

    info["numpy"] = np.__version__
    require(np.__version__ == "2.3.5", "NumPy 2.3.5 required")
    deps = np.show_config(mode="dicts").get("Build Dependencies", {})
    for library in ("blas", "lapack"):
        spec = deps.get(library, {})
        info[library] = {key: spec.get(key) for key in ("name", "version")}
    np.seterr(divide="raise", over="raise", invalid="raise", under="ignore")
    roots, weights = np.polynomial.legendre.leggauss(ORDER)
    NODES, WEIGHTS = (roots + 1.0) / 2.0, weights / 2.0


class State(NamedTuple):
    z: np.ndarray
    A: np.ndarray
    E: np.ndarray


class Start(NamedTuple):
    state: State
    chi: np.ndarray
    background: float


def word(tag, xyz, name):
    key = "/".join(("M12-3D-v1", tag, *map(str, xyz), name)).encode("ascii")
    return 2 * (hashlib.sha256(key).digest()[0] % 32) - 31


def decode(raw, tag, details):
    """Check all rows and independently derive all integer electric numerators."""
    grid, pin = CASES[tag]
    digest = hashlib.sha256(raw).hexdigest()
    details.update(sha256=digest, expected_sha256=pin, bytes=len(raw))
    require(digest == pin, "Wrong case CSV digest")
    require(raw.endswith(b"\n") and b"\r" not in raw, "Wrong line endings")
    rows = csv.reader(io.StringIO(raw.decode("ascii"), newline=""), strict=True)
    header = next(rows)
    coord = ("x", "y", "z")
    matter = ("u0", "v0", "u1", "v1")
    potential = ("ax", "ay", "az")
    electric = ("ex", "ey", "ez")
    direct = matter + potential + ("chi",)
    numeric = coord + direct + electric
    labels = set(header) - set(numeric)
    require(len(header) == len(numeric) + 1 and len(labels) == 1
            and set(numeric).issubset(header), "Wrong CSV columns")
    label = labels.pop()  # The exact spelling and order are covered by the byte pin.
    volume = math.prod(grid)
    columns = {f: np.empty(grid, dtype=np.int64) for f in direct + electric}
    for xyz in np.ndindex(grid):
        row = dict(zip(header, next(rows), strict=True))
        require(row[label] == tag and tuple(row[k] for k in coord) == tuple(map(str, xyz)),
                "Wrong case or site order")
        for field in direct + electric:
            value = int(row[field])
            require(row[field] == str(value), "Noncanonical integer")
            if field in direct:
                require(value == word(tag, xyz, field), "Wrong field word")
            columns[field][xyz] = value
    require(next(rows, None) is None, "Extra CSV records")
    squares = sum(columns[k] * columns[k] for k in matter)
    total = int(squares.sum())
    # M_a is the sum over the first a axes times the remaining volume.
    # This avoids deriving each M from the previously computed one.
    means = [np.broadcast_to(squares.sum(axis=tuple(range(a)), keepdims=True)
                             * math.prod(grid[a:]), grid) for a in range(4)]
    divergence = np.zeros(grid, dtype=np.int64)
    for a, field in enumerate(electric):
        observed = columns[field]
        for xyz in np.ndindex(grid):
            origin = xyz[:a] + (0,) + xyz[a + 1:]
            prefix = 0
            for t in range(xyz[a] + 1):
                at = xyz[:a] + (t,) + xyz[a + 1:]
                prefix += int(means[a][at]) - int(means[a + 1][at])
            base = 128 * volume * word(tag, origin, field)
            require(int(observed[xyz]) == base + prefix, "Wrong electric numerator")
        divergence += observed - neighbor(observed, a, -1)
    require(np.array_equal(divergence, volume * squares - total), "Integer Gauss mismatch")
    z = np.empty((*grid, 2), dtype=np.complex128)
    z.real = np.stack((columns["u0"], columns["u1"]), axis=-1) / 128.0
    z.imag = np.stack((columns["v0"], columns["v1"]), axis=-1) / 128.0
    A = np.stack([columns[k] for k in potential], axis=-1) / 64.0
    E = np.stack([columns[k] for k in electric], axis=-1) / (32768 * volume)
    rho_bar = total / (16384 * volume)
    details.update(verified=True, grid=grid, sites=volume, direct_words=8 * volume,
                   electric_numerators=3 * volume, integer_gauss_sites=volume,
                   sum_squared_integers=total, rho_bar=rho_bar)
    return Start(State(z, A, E), columns["chi"] / 32.0, rho_bar)


def neighbor(f, a, offset=1):
    return np.take(f, (np.arange(f.shape[a]) + offset) % f.shape[a], axis=a)


def density(z):
    squares = z.real * z.real + z.imag * z.imag
    return squares[..., 0] + squares[..., 1]


def gauge(state, chi):
    gradient = np.stack([neighbor(chi, a) - chi for a in range(3)], axis=-1)
    return State(np.exp(1j * CHARGE * chi)[..., None] * state.z,
                 state.A + gradient, state.E.copy())


def plaquette(A, a, b):
    return ((neighbor(A[..., b], a) - A[..., b])
            - (neighbor(A[..., a], b) - A[..., a]))


def force(A):
    """Evaluate the backward divergence of the oriented curl at each link."""
    out = np.zeros_like(A)
    for a in range(3):
        for b in range(3):
            if a != b:
                f = plaquette(A, a, b)
                out[..., a] += f - neighbor(f, b, -1)
    return out


def transport(z, A, a, duration):
    """One direct Hermitian eigensystem per periodic line, both spinors together."""
    ordered = np.moveaxis(z, a, -2)
    length = ordered.shape[-2]
    lines = ordered.reshape(-1, length, 2)
    link = np.moveaxis(A[..., a], a, -1).reshape(-1, length)
    U = np.exp(1j * CHARGE * link)
    site = np.arange(length)
    nxt = (site + 1) % length
    matrix = np.zeros((len(lines), length, length), dtype=np.complex128)
    matrix[:, site, site] = 2.0 * KAPPA
    matrix[:, site, nxt] = -KAPPA * U.conj()
    matrix[:, nxt, site] = -KAPPA * U
    values, basis = np.linalg.eigh(matrix)
    amplitudes = basis.conj().swapaxes(-2, -1) @ lines

    # Use expm1 to apply exp(-itL)-I, keeping the identity term exact.
    # Evaluate all quadrature nodes and the endpoint directly from the entry.
    times = duration * np.append(NODES, 1.0)
    factors = np.expm1(-1j * times[:, None, None] * values[None, :, :])
    waves = lines[None] + basis[None] @ (factors[..., None] * amplitudes[None])
    samples = waves[:-1]
    overlap = (samples.conj() * samples[:, :, nxt, :]).sum(axis=-1)
    current = 2.0 * KAPPA * (U.conj()[None] * overlap).imag
    integral = duration * np.einsum("i,ijk->jk", WEIGHTS, current)
    out = np.moveaxis(waves[-1].reshape(ordered.shape), -2, a)
    integrated = np.moveaxis(integral.reshape(ordered.shape[:-1]), -1, a)
    return out, integrated


def snapshot(state):
    return State(*(array.copy() for array in state))


def stack(states, prefix=""):
    return {prefix + name: np.stack([s[i] for s in states]) for i, name in enumerate(FIELDS)}


def step(entry, h, fault=None, trace=False):
    """Evolve the complete state, including all downstream consequences of a fault."""
    z, A, E = entry
    half = h / 2.0
    history = [snapshot(entry)] if trace else []
    before, after, impulses, currents = [], [], [], []
    for i, stage in enumerate(STAGES[1:], start=1):
        if stage == "P":
            if not (fault == "P" and i == 11):
                A = A - half * E
        elif stage == "B":
            b = force(A)
            coefficient = 1.0
            if fault == "B":
                coefficient = -1.0
            elif fault == "BS":
                coefficient = 0.5 if i == 2 else 1.5
            if trace:
                before.append(E.copy())
                impulses.append(b)
            E = E + coefficient * half * b
            if trace:
                after.append(E.copy())
        elif stage == "S":
            phase = np.exp(-1j * h * LAMBDA * density(z))
            if fault == "S2":
                z = z.copy()
                z[..., 0] *= phase
            else:
                z = z * phase[..., None]
        else:
            a = "XYZ".index(stage)
            z, Q = transport(z, A, a, half)
            E = E.copy()
            sign = 1.0 if fault == stage and i < 6 else -1.0
            E[..., a] += sign * CHARGE * Q
            if trace:
                currents.append(Q)
        if trace:
            history.append(snapshot(State(z, A, E)))
    captures = {}
    if trace:
        captures = stack(history, "trace_")
        captures.update(b=impulses[0], Q=np.stack(currents),
                        B_before=np.stack(before), B_after=np.stack(after))
    return State(z, A, E), captures


def schedule(tag):
    for m in STEPS:
        for arm in ("C", "R12", "R16"):
            folder = "candidate" if arm == "C" else "reference"
            yield m, arm, f"{folder}/{tag}/{arm}_m{m}.npz"
    for arm in MUTANTS:
        yield 6, arm, f"candidate/{tag}/M_{arm}.npz"


def metadata(tag, start, m, arm):
    n = 1 if arm in MUTANTS else m
    out = dict(n=np.arange(n + 1, dtype=np.int64), h=np.array(STEPS[m]),
               tag=np.array(tag), rho_bar=np.array(start.background))
    if arm.startswith("R"):
        out["degree"] = np.array(int(arm[1:]), dtype=np.int64)
    if arm != "R16":
        out.update(stages=np.array(STAGES), axes=np.array(AXES, dtype=np.int64))
    if arm in MUTANTS:
        out["fault"] = np.array(arm)
    if arm == "C":
        out["chi"] = start.chi.copy()
    return out


def reconstruct(tag, start, m, arm):
    # No saved array is an argument. Each file has an independent history.
    h = STEPS[m]
    fault = arm if arm in MUTANTS else None
    ordinary = [snapshot(start.state)]
    out = metadata(tag, start, m, arm)
    for n in range(1, 2 if fault else m + 1):
        result, captures = step(ordinary[-1], h, fault, trace=(n == 1 and arm != "R16"))
        ordinary.append(result)
        if captures:
            for name in ("trace_z", "trace_A", "trace_E"):
                out[name] = captures[name]
            for name in (("b", "Q") if arm == "R12" else ("B_before", "B_after")):
                out[name] = captures[name]
    out.update(stack(ordinary))
    if arm == "C":
        transformed = [gauge(start.state, start.chi)]
        for _ in range(m):
            transformed.append(step(transformed[-1], h)[0])
        out.update(stack(transformed, "gauge_"))
        back = step(snapshot(ordinary[1]), -h)[0]
        out.update({"return_" + k: v for k, v in zip(FIELDS, back)})
    return out


def schema(tag, start, m, arm):
    """Expected wire layout, available even if a reconstruction fails."""
    grid = CASES[tag][0]
    links = grid + (3,)
    types = {k: (v.shape, "U" if v.dtype.kind == "U" else v.dtype.str)
             for k, v in metadata(tag, start, m, arm).items()}
    for field in FIELDS:
        shape, dtype = (grid + (2,), "<c16") if field == "z" else (links, "<f8")
        count = 2 if arm in MUTANTS else m + 1
        types[field] = ((count,) + shape, dtype)
        if arm != "R16":
            types["trace_" + field] = ((12,) + shape, dtype)
        if arm == "C":
            types["gauge_" + field] = ((m + 1,) + shape, dtype)
            types["return_" + field] = (shape, dtype)
    if arm == "R12":
        types.update(b=(links, "<f8"), Q=((6,) + grid, "<f8"))
    elif arm != "R16":
        types.update(B_before=((2,) + links, "<f8"), B_after=((2,) + links, "<f8"))
    return types


def check_layout(shape, dtype, expected):
    target, kind = expected
    require(shape == target, "Wrong shape")
    valid = (dtype.kind == "U" and dtype.str.startswith("<U") and dtype.itemsize > 0
             if kind == "U" else dtype.str == kind)
    require(valid and not dtype.hasobject and not dtype.fields, "Wrong dtype or byte order")


def read_member(archive, field, expected):
    # Decode the fixed-width buffer only after checking the NPY header.
    # No deserializers, filesystem extraction or array subclasses.
    with archive.open(field + ".npy") as stream:
        version = np.lib.format.read_magic(stream)
        if version == (1, 0):
            read_header = np.lib.format.read_array_header_1_0
        elif version in ((2, 0), (3, 0)):
            # All legal header tokens for these plain dtypes are ASCII.
            read_header = np.lib.format.read_array_header_2_0
        else:
            raise AuditError("Unknown NPY version")
        shape, fortran, dtype = read_header(stream)
        require(not fortran, "Fortran order")
        check_layout(shape, dtype, expected)
        raw = stream.read()
    require(len(raw) == math.prod(shape) * dtype.itemsize, "NPY payload length mismatch")
    array = np.frombuffer(raw, dtype=dtype).reshape(shape)
    if dtype.kind != "U":
        require(np.isfinite(array).all(), "Nonfinite evidence")
    return array


def read_record(path, layout, report):
    arrays = {}
    issues = report["issues"]
    require(not path.is_symlink() and not path.parent.is_symlink(), "Symlinked evidence")
    raw = path.read_bytes()
    report.update(sha256=hashlib.sha256(raw).hexdigest(), bytes=len(raw))
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        members = archive.namelist()
        names = {k + ".npy" for k in layout}
        extras = [x for x in members if x not in names]
        if extras:
            issues.append(f"{len(extras)} unexpected archive members")
        for field in sorted(layout):
            count = members.count(field + ".npy")
            if count != 1:
                issues.append(f"{field}: {count} members, expected one")
                continue
            try:
                arrays[field] = read_member(archive, field, layout[field])
            except Exception as exc:
                issues.append(f"{field}: {reason(exc)}")
    return arrays


def state_at(record, n=None, prefix=""):
    return State(*(record[prefix + k] if n is None else record[prefix + k][n] for k in FIELDS))


def provenance(record, meta, start, arm, issues):
    checks = {}

    def check(label, actual, expected):
        if actual is None or expected is None:
            checks[label] = None  # The missing array has its own issue.
        else:
            equal = (np.array_equal(actual, expected) if actual.dtype.kind == "U"
                     else actual.tobytes(order="C") == expected.tobytes(order="C"))
            checks[label] = bool(equal)
            if not equal:
                issues.append("Exact comparison failed: " + label)

    for name in meta:
        check(name, record.get(name), meta[name])
    for name, initial in zip(FIELDS, start.state):
        history = record.get(name)
        trace = record.get("trace_" + name)
        check("start_" + name, None if history is None else history[0], initial)
        if arm != "R16":
            for i, n, label in ((0, 0, "entry"), (11, 1, "exit")):
                check(f"trace_{label}_{name}", None if trace is None else trace[i],
                      None if history is None else history[n])
        if arm == "P":
            check("skipped_P_" + name, None if trace is None else trace[11],
                  None if trace is None else trace[10])
    if arm == "C" or arm in MUTANTS:
        trace = record.get("trace_E")
        for key, offset in (("B_before", -1), ("B_after", 0)):
            copies = record.get(key)
            for k, i in enumerate(KICKS):
                check(f"{key}_{k + 1}", None if copies is None else copies[k],
                      None if trace is None else trace[i + offset])
    return checks


def scalar(x):
    value = x.item() if isinstance(x, np.generic) else x
    if isinstance(value, complex):
        return {"real": value.real, "imag": value.imag}
    return value


def location(values):
    if not values.ndim:
        return ()
    return tuple(int(i) for i in np.unravel_index(values.argmax(), values.shape))


def size(value):
    return "Infinity" if math.isinf(value) else float(value)


def discrepancy(field, saved, fresh):
    """Elementwise comparison. Locations refer to the full wire-layout array."""
    details = dict(shape=saved.shape, dtype=saved.dtype.str, elements=saved.size)
    if saved.dtype.kind == "U":
        wrong = saved != fresh
        details["text_mismatches"] = int(np.count_nonzero(wrong))
        if details["text_mismatches"]:
            at = location(wrong)
            details["first_mismatch"] = dict(index=at, saved=scalar(saved[at]),
                                             fresh=scalar(fresh[at]))
        return details
    # Compare integer metadata numerically too. Widen before subtracting.
    if saved.dtype.kind == "i":
        absolute = np.abs(saved.astype(np.float64) - fresh.astype(np.float64))
    else:
        absolute = np.abs(saved - fresh)
    denominator = np.abs(fresh)
    zero = denominator == 0
    unmatched = zero & (absolute != 0)
    relative = np.zeros_like(absolute, dtype=np.float64)
    with np.errstate(over="ignore"):
        np.divide(absolute, denominator, out=relative, where=~zero)
    relative[unmatched] = np.inf
    details.update(fresh_zeros=int(np.count_nonzero(zero)),
                   nonzero_at_zero=int(np.count_nonzero(unmatched)),
                   quotient_overflows=int(np.count_nonzero(np.isinf(relative) & ~zero)))

    def worst(errors):
        at = location(errors)
        return dict(value=size(errors[at]), field=field, index=at,
                    saved=scalar(saved[at]), fresh=scalar(fresh[at]))

    details.update(max_absolute=worst(absolute), max_relative=worst(relative))
    if (field in FIELDS or field.startswith(("gauge_", "trace_"))
            or field in ("Q", "B_before", "B_after")):
        slices = []
        for i, (ae, re) in enumerate(zip(absolute, relative)):
            ai, ri = location(ae), location(re)
            slices.append(dict(i=i, absolute=size(ae[ai]), absolute_index=(i, *ai),
                               relative=size(re[ri]), relative_index=(i, *ri)))
        details["by_first_index"] = slices
    return details


def larger(current, point):
    if current is None or float(point["value"]) > float(current["value"]):
        return point
    return current


def compare_arrays(record, fresh, layout, report):
    fields, issues = {}, report["issues"]
    if fresh is not None and set(fresh) != set(layout):
        issues.append("Reconstruction keys disagree with the format")
    for field in sorted(layout):
        if field not in record or fresh is None or field not in fresh:
            continue
        try:
            expected = fresh[field]
            check_layout(expected.shape, expected.dtype, layout[field])
            if expected.dtype.kind != "U":
                require(np.isfinite(expected).all(), "Nonfinite reconstruction")
            fields[field] = discrepancy(field, record[field], expected)
        except Exception as exc:
            issues.append(f"{field} comparison: {reason(exc)}")
    counts = dict(arrays_expected=len(layout), arrays_read=len(record),
                  arrays_compared=len(fields), elements_expected=sum(
                      math.prod(shape) for shape, _ in layout.values()),
                  elements_compared=0, numeric_elements=0, text_elements=0,
                  text_mismatches=0, fresh_zeros=0, nonzero_at_zero=0,
                  quotient_overflows=0)
    maxima = {"max_absolute": None, "max_relative": None}
    for result in fields.values():
        counts["elements_compared"] += result["elements"]
        if "text_mismatches" in result:
            counts["text_elements"] += result["elements"]
            counts["text_mismatches"] += result["text_mismatches"]
        else:
            counts["numeric_elements"] += result["elements"]
            for key in ("fresh_zeros", "nonzero_at_zero", "quotient_overflows"):
                counts[key] += result[key]
            for key in maxima:
                maxima[key] = larger(maxima[key], result[key])
    report.update(counts=counts, **maxima, missing_comparisons=sorted(set(layout) - set(fields)),
                  fields=fields)


def audit_file(tag, start, m, arm, path, report):
    issues = report["issues"]
    layout = schema(tag, start, m, arm)
    try:
        fresh = reconstruct(tag, start, m, arm)
    except Exception as exc:
        issues.append("Reconstruction: " + reason(exc))
        fresh = None
    try:
        record = read_record(path, layout, report)
    except Exception as exc:
        issues.append("Evidence: " + reason(exc))
        record = {}
    report["exact_checks"] = provenance(record, metadata(tag, start, m, arm), start, arm, issues)
    compare_arrays(record, fresh, layout, report)
    report["status"] = "issues" if issues else "compared"
    return record


# Independent readouts from retained arrays. No replacement by reconstructed values.
def peak(array, **where):
    array = np.asarray(array)
    magnitude = np.abs(array)
    at = location(magnitude)
    value = float(magnitude[at])
    require(math.isfinite(value), "Nonfinite peak")
    return dict(value=value, index=at, at_peak=scalar(array[at]), **where)


def greatest(points):
    return max(points, key=lambda x: x["value"])


def distance(left, right, **where):
    return greatest(peak(x - y, field=key, **where) for key, x, y in zip(FIELDS, left, right))


def bound(point, threshold, relation="<"):
    value = point["value"]
    require(math.isfinite(value), "Nonfinite readout")
    holds = {"<": value < threshold, ">": value > threshold, ">=": value >= threshold}
    return dict(point, relation=relation, threshold=threshold, holds=bool(holds[relation]))


def signed_comparison(observed, expected):
    target = peak(expected)
    at = target["index"]
    return dict(observed=peak(observed), predicted=target,
                observed_at_predicted_peak=scalar(observed[at]),
                residual=peak(observed - expected))


def norm(z):
    return math.fsum(density(z).flat)


def energy(state):
    z, A, E = state
    rho = density(z)
    pieces = {"electric": 0.5 * E ** 2, "onsite": (LAMBDA / 2.0) * rho ** 2}
    for a in range(3):
        U = np.exp(1j * CHARGE * A[..., a])
        diff = neighbor(z, a) - U[..., None] * z
        pieces["hopping_" + "XYZ"[a]] = KAPPA * (diff.real ** 2 + diff.imag ** 2)
        for b in range(a + 1, 3):
            pieces["flux_" + "XYZ"[a] + "XYZ"[b]] = 0.5 * plaquette(A, a, b) ** 2
    terms = {key: math.fsum(arr.flat) for key, arr in pieces.items()}
    terms["H"] = math.fsum(x for arr in pieces.values() for x in arr.flat)
    return terms


def norm_history(record, m):
    values = [norm(record["z"][n]) for n in range(m + 1)]
    initial = bound(dict(value=values[0]), 0.0, ">")
    if not initial["holds"]:
        return dict(initial=initial, maximum={"unavailable": "Nonpositive initial norm"},
                    history=[dict(n=n, N=value) for n, value in enumerate(values)])
    errors = [dict(n=n, N=value, value=abs(value / values[0] - 1.0))
              for n, value in enumerate(values)]
    return dict(initial=initial, maximum=bound(greatest(errors), 1e-11), history=errors)


def gauss_history(record, m, background):
    results = []
    for n in range(m + 1):
        E = record["E"][n]
        div = np.zeros(E.shape[:-1], dtype=np.float64)
        for a in range(3):
            div += E[..., a] - neighbor(E[..., a], a, -1)
        results.append(peak(div - CHARGE * (density(record["z"][n]) - background), n=n))
    return dict(initial=bound(results[0], 2e-13), maximum=bound(greatest(results), 2e-11),
                history=results)


def trajectories(left, right, m, reference=False):
    points = [distance(state_at(left, n), state_at(right, n), n=n) for n in range(m + 1)]
    result = dict(history=points, maximum=bound(greatest(points), 3e-13 if reference else 3e-11),
                  endpoint=points[-1])
    if not reference:
        result["first"] = bound(points[1], FIRST_LIMIT)
    return result


def gauge_history(candidate, chi, m):
    points = [distance(state_at(candidate, n, "gauge_"), gauge(state_at(candidate, n), chi), n=n)
              for n in range(m + 1)]
    return dict(initial=bound(points[0], 2e-11), maximum=bound(greatest(points), 2e-11),
                evolved_maximum=bound(greatest(points[1:]), 2e-11), history=points)


def stages(left, right):
    points = [distance(state_at(left, i, "trace_"), state_at(right, i, "trace_"),
                       stage=i, update=STAGES[i]) for i in range(1, 12)]
    return dict(history=points, maximum=greatest(points))


def candidate_stages(candidate, reference):
    result = stages(candidate, reference)
    result["maximum"] = bound(result["maximum"], FIRST_LIMIT)
    result["history"] = [bound(point, FIRST_LIMIT) for point in result["history"]]
    return result


def increment(record, i):
    return record["trace_E"][i] - record["trace_E"][i - 1]


def magnetic_increment(record, reference, h, i):
    target = (h / 2.0) * reference["b"]
    result = signed_comparison(increment(record, i), target)
    result["residual"] = bound(result["residual"], FIRST_LIMIT)
    return result


def reference_currents(reference):
    return [dict(stage=i, axis=a, **signed_comparison(increment(reference, i)[..., a],
                                                       -CHARGE * reference["Q"][k]))
            for k, (i, a) in enumerate(zip(VISITS, AXES))]


def coverage(candidate):
    z, chi = candidate["z"][0], candidate["chi"]
    return dict(amplitudes=[bound(peak(z[..., c], component=c), 1e-2, ">") for c in range(2)],
                gradients=[bound(peak(neighbor(chi, a) - chi, axis=a), 1e-3, ">")
                           for a in range(3)])


def magnetic_activity(reference):
    A = reference["trace_A"][1]
    return dict(plaquettes=[bound(peak(plaquette(A, a, b), axes=(a, b)), 1e-3, ">")
                            for a in range(3) for b in range(a + 1, 3)],
                force=[bound(peak(reference["b"][..., a], axis=a), 1e-3, ">")
                       for a in range(3)])


def transport_activity(reference):
    tests = []
    for i, stage in enumerate(STAGES[1:], 1):
        if stage == "P":
            targets = [("A", a) for a in range(3)]
        elif stage in "XYZ":
            targets = [("E", "XYZ".index(stage)), ("z", 0), ("z", 1)]
        elif stage == "S":
            targets = [("z", 0), ("z", 1)]
        else:
            continue
        for field, component in targets:
            trace = reference["trace_" + field]
            delta = trace[i, ..., component] - trace[i - 1, ..., component]
            tests.append(bound(peak(delta, stage=i, update=stage, field=field,
                                    component=component), 1e-6, ">"))
    return tests


def energy_error(record, m):
    initial = energy(state_at(record, 0))
    endpoint = energy(state_at(record, m))
    positive = bound(dict(value=initial["H"]), 0.0, ">")
    result = dict(initial=initial, endpoint=endpoint, initial_positive=positive)
    if positive["holds"]:
        result["e"] = abs(endpoint["H"] / initial["H"] - 1.0)
    else:
        result["unavailable"] = "Relative energy error needs positive initial energy"
    return result


def pair(coarse, fine):
    require(all(math.isfinite(x) and x >= 0.0 for x in (coarse, fine)),
            "Invalid refinement quantity")
    ratio = None
    if fine > FLOOR:
        ratio = coarse / fine
        decision = "PASS" if 3.5 <= ratio <= 4.5 else "FAIL"
    elif coarse > 4.5 * FLOOR:
        decision = "FAIL"
    else:
        decision = "INCONCLUSIVE"
    return dict(coarse=coarse, fine=fine, floor=FLOOR, ratio=ratio, pair_decision=decision)


def refinement(data, take):
    result = {}
    for arm in ("C", "R12"):
        energies = {m: take(f"{arm} m{m} energy", energy_error, data[m, arm], m) for m in STEPS}
        distances = {}
        pairs = {}
        for m in (6, 12):
            distances[m] = take(f"{arm} d{m}", lambda: distance(
                state_at(data[m, arm], m), state_at(data[2 * m, arm], 2 * m)))
            pairs[f"energy_{m}_{2*m}"] = take(f"{arm} e{m}/e{2*m}",
                                              lambda: pair(energies[m]["e"], energies[2*m]["e"]))
        pairs["state_6_12"] = take(f"{arm} d6/d12", lambda: pair(
            distances[6]["value"], distances[12]["value"]))
        result[arm] = dict(energy=energies, state_diff=distances, pairs=pairs)
    gaps = {}
    for m in STEPS:
        gaps[m] = dict(state=take(f"m{m} endpoint difference", lambda: distance(
            state_at(data[m, "C"], m), state_at(data[m, "R12"], m))),
            e_C_minus_e_R12=take(f"m{m} energy error difference", lambda:
                                 result["C"]["energy"][m]["e"] - result["R12"]["energy"][m]["e"]))
        if isinstance(gaps[m]["e_C_minus_e_R12"], float):
            gaps[m]["absolute_difference_of_e"] = abs(gaps[m]["e_C_minus_e_R12"])
    result["endpoint_differences"] = gaps
    result["sensitive_to_implementation"] = {
        key: take(key + " sensitivity", lambda: result["C"]["pairs"][key]["pair_decision"]
                  != result["R12"]["pairs"][key]["pair_decision"])
        for key in result["C"]["pairs"]}
    return result


def component_gap(arm, mutant, reference):
    if arm == "B":
        field, component, threshold = "E", None, 1e-6
    elif arm in ("X", "Y", "Z"):
        field, component, threshold = "E", "XYZ".index(arm), 1e-7
    elif arm == "S2":
        field, component, threshold = "z", 1, 1e-8
    else:
        field, component, threshold = "A", None, 1e-7
    delta = mutant[field][1] - reference[field][1]
    if component is not None:
        delta = delta[..., component]
    point = peak(delta, field=field, component=component)
    return dict(required_gap=bound(point, threshold, ">"),
                violates_first_step_by_component=bound(point, FIRST_LIMIT, ">="))


def signed_endpoint(arm, mutant, clean, reference):
    change = mutant["E"][1] - clean["E"][1]
    if arm == "B":
        target = -2.0 * STEPS[6] * reference["b"]
    else:
        a = "XYZ".index(arm)
        target = 2.0 * CHARGE * reference["Q"][a]
        change = change[..., a]
    result = signed_comparison(change, target)
    result["residual"] = bound(result["residual"], 3e-11)
    return result


def bs_gap(mutant, reference, i):
    K = (STEPS[6] / 2.0) * reference["b"]
    return bound(peak(increment(mutant, i) - K), 1e-7, ">")


def bs_signature(mutant, clean, reference, i):
    K = (STEPS[6] / 2.0) * reference["b"]
    desired_change = (-0.5 if i == 2 else 0.5) * K
    result = signed_comparison(increment(mutant, i) - increment(clean, i), desired_change)
    result["residual"] = bound(result["residual"], 3e-11)
    return result


def fault_observations(data, take):
    clean, reference = data[6, "C"], data[6, "R12"]
    result = {}
    for arm in MUTANTS:
        mutant = data[6, arm]
        row = dict(
            reference=take(arm + " endpoint vs R12", lambda: distance(
                state_at(mutant, 1), state_at(reference, 1))),
            endpoint=take(arm + " endpoint vs C", lambda: distance(
                state_at(mutant, 1), state_at(clean, 1))),
            stages_vs_clean=take(arm + " stages vs C", stages, mutant, clean),
            stages_vs_reference=take(arm + " stages vs R12", stages, mutant, reference))
        if arm != "BS":
            row["component"] = take(arm + " component gap", component_gap, arm, mutant, reference)
        if arm in ("B", "X", "Y", "Z"):
            row["signed"] = take(arm + " signed endpoint", signed_endpoint,
                                 arm, mutant, clean, reference)
        if arm == "BS":
            for k, i in enumerate(KICKS, 1):
                row[f"gap{k}"] = take(f"BS gap {k}", bs_gap, mutant, reference, i)
                row[f"signed{k}"] = take(f"BS signed {k}", bs_signature,
                                         mutant, clean, reference, i)
            row["clean_first"] = take("Clean endpoint for BS", lambda: bound(distance(
                state_at(clean, 1), state_at(reference, 1)), FIRST_LIMIT))
            row["endpoint"] = take("BS vs clean limit", bound, row["endpoint"], FIRST_LIMIT)
            row["reference"] = take("BS vs R12 limit", bound, row["reference"], FIRST_LIMIT)
            row["detected_by_stage_limit"] = take("BS stage detection", lambda: bound(
                row["stages_vs_reference"]["maximum"], FIRST_LIMIT, ">="))
            row["reference_limit_required"] = row["clean_first"].get("holds")
            # No insensitivity claim is available if the clean comparison fails.
            row["ordinary_endpoint_misses_edit"] = (
                row["reference"].get("holds") if row["reference_limit_required"] else None)
        result[arm] = row
    return result


def replay_return(candidate, h):
    # The protocol's actual reverse entry is a copy of the archived ordinary C_1.
    predicted = step(snapshot(state_at(candidate, 1)), -h)[0]
    saved = state_at(candidate, prefix="return_")
    fields = {"return_" + name: discrepancy("return_" + name, actual, expected)
              for name, actual, expected in zip(FIELDS, saved, predicted)}
    return dict(maximum=distance(saved, predicted), fields=fields)


def replay_currents(reference, h):
    results, currents = [], []
    for k, (i, a) in enumerate(zip(VISITS, AXES)):
        z, Q = transport(reference["trace_z"][i - 1], reference["trace_A"][i - 1], a, h / 2.0)
        currents.append(Q)
        results.append(dict(stage=i, axis=a, z_error=peak(reference["trace_z"][i] - z),
                            Q=signed_comparison(reference["Q"][k], Q)))
    return dict(visits=results, comparison=discrepancy("Q", reference["Q"], np.stack(currents)))


def replay_force(reference):
    observed = reference["b"]
    expected = force(reference["trace_A"][1])
    return dict(signed=signed_comparison(observed, expected),
                comparison=discrepancy("b", observed, expected))


def observe(data, start, issues):
    def take(name, function, *args):
        try:
            value = function(*args)
            # Isolate a nonfinite/invalid result without losing unrelated evidence.
            json.dumps(value, allow_nan=False)
            return value
        except Exception as exc:
            why = reason(exc)
            if isinstance(exc, KeyError) and exc.args and isinstance(exc.args[0], str):
                why = "missing " + exc.args[0]
            issues.append(name + ": " + why)
            return {"unavailable": why}

    levels, replays = {}, {}
    for m, h in STEPS.items():
        C, R, higher = (data[m, arm] for arm in ("C", "R12", "R16"))
        base = f"m{m} "
        level = {
            "C_vs_R12": take(base + "trajectory", trajectories, C, R, m),
            "R12_vs_R16": take(base + "reference gap", trajectories, R, higher, m, True),
            "gauge": take(base + "gauge", gauge_history, C, start.chi, m),
            "reverse": take(base + "return", lambda: bound(distance(
                state_at(C, prefix="return_"), state_at(C, 0)), FIRST_LIMIT)),
            "stages": take(base + "stages", candidate_stages, C, R),
            "b1": take(base + "first B", magnetic_increment, C, R, h, 2),
            "b2": take(base + "second B", magnetic_increment, C, R, h, 10),
            "R12_current_increments": take(base + "reference increments", reference_currents, R),
        }
        for arm in ("C", "R12", "R16"):
            record = data[m, arm]
            level[arm] = dict(
                gauss=take(base + arm + " Gauss", gauss_history, record, m, start.background),
                norm=take(base + arm + " norm", norm_history, record, m))
        levels[m] = level
        replays[m] = {
            "reverse_from_saved_C1": take(base + "conditional return", replay_return, C, h),
            "b_from_saved_R12_midpoint": take(base + "conditional force", replay_force, R),
            "Q_from_saved_R12_entries": take(base + "conditional currents", replay_currents, R, h),
        }
    coarse = data[6, "R12"]
    raw = dict(coverage=take("Coverage", coverage, data[6, "C"]),
               magnetic_activity=take("Magnetic activity", magnetic_activity, coarse),
               transport_activity=take("Transport activity", transport_activity, coarse),
               levels=levels, refinement=refinement(data, take), mutants=fault_observations(data, take))
    return raw, replays


def observation_index(readouts):
    """Provide navigation to individual observations, without aggregating a verdict."""
    missed, unavailable, pairs = [], [], {}

    def visit(value, path):
        if isinstance(value, dict):
            if value.get("holds") is False:
                missed.append(path)
            if "unavailable" in value:
                unavailable.append(path)
            if "pair_decision" in value:
                pairs[path] = value["pair_decision"]
            for key, child in value.items():
                visit(child, f"{path}.{key}")
        elif isinstance(value, list):
            for i, child in enumerate(value):
                visit(child, f"{path}[{i}]")

    visit(readouts, "original_array_checks")
    return dict(missed_bounds=missed, unavailable=unavailable, refinement_pairs=pairs)


def summarize(files):
    counts = dict(files_expected=len(files), files_compared_in_full=0, arrays_compared=0,
                  elements_compared=0, numeric_elements=0, text_elements=0)
    maxima = {"max_absolute": None, "max_relative": None}
    for path, entry in files.items():
        if "counts" not in entry:
            continue
        if not entry["missing_comparisons"]:
            counts["files_compared_in_full"] += 1
        for key in ("arrays_compared", "elements_compared", "numeric_elements", "text_elements"):
            counts[key] += entry["counts"][key]
        for key in maxima:
            if entry[key] is not None:
                maxima[key] = larger(maxima[key], dict(file=path, **entry[key]))
    return dict(**counts, **maxima)


def run(input_dir, raw_dir, tag):
    require(tag in CASES, "Unknown tag")
    files = {path: dict(status="not attempted", issues=[], missing_comparisons="all")
             for _, _, path in schedule(tag)}
    issues = []
    report = {
        "tag": tag, "scope": "Independent diagnostics only. No experiment verdict.",
        "method": "Hermitian line eigensystems, Gauss-Legendre current, real-space curl divergence",
        "quadrature_nodes": ORDER,
        "error_convention": {
            "absolute": "abs(saved - fresh), complex modulus for z",
            "relative": "absolute / abs(fresh), 0/0 = 0, nonzero/0 = string Infinity",
            "location": "zero-based full indices, first C-order maximum, field names sorted",
            "text": "exact Unicode values counted separately",
        },
        "runtime": {}, "input": {"file": f"{tag}.csv", "verified": False},
        "summary": {}, "issues": issues, "observation_index": None,
    }
    try:
        runtime(report["runtime"])
        source = input_dir / f"{tag}.csv"
        require(not source.is_symlink(), "Symlinked CSV")
        start = decode(source.read_bytes(), tag, report["input"])
        data = {}
        for m, arm, path in schedule(tag):
            try:
                data[m, arm] = audit_file(tag, start, m, arm, raw_dir / path, files[path])
            except Exception as exc:
                files[path]["issues"].append("File audit: " + reason(exc))
                files[path]["status"] = "issues"
                data[m, arm] = {}
        report["original_array_checks"], report["conditional_replays"] = observe(
            data, start, issues)
        report["observation_index"] = observation_index(report["original_array_checks"])
    except (Exception, KeyboardInterrupt) as exc:
        issues.append("Audit interrupted: " + reason(exc))
    summary = report["summary"] = summarize(files)
    report["files"] = files
    # Independent census from FORMAT.md. Each complex scalar counts once.
    expected = dict(files_compared_in_full=16, arrays_compared=237,
                    numeric_elements=2974 * math.prod(CASES[tag][0]) + 265, text_elements=179)
    expected["elements_compared"] = expected["numeric_elements"] + expected["text_elements"]
    summary["expected_counts"] = expected
    summary["all_counts_match"] = all(summary[k] == v for k, v in expected.items())
    if not summary["all_counts_match"]:
        issues.append("Comparison census incomplete or inconsistent")
    summary["issue_count"] = len(issues) + sum(len(file["issues"]) for file in files.values())
    return report


def main():
    if len(sys.argv) != 5 or sys.argv[3] not in CASES:
        print("Usage: python -I -B audit_eigen.py INPUTS_DIR RAW_DIR TAG OUTPUT_JSON",
              file=sys.stderr)
        return 2
    inputs, raw, tag, output = sys.argv[1:]
    try:
        # Reserve a new destination before touching any evidence or running a step.
        with Path(output).open("x", encoding="utf-8", newline="\n") as destination:
            report = run(Path(inputs), Path(raw), tag)
            encoded = json.dumps(report, ensure_ascii=True, indent=2, allow_nan=False)
            destination.write(encoded + "\n")
    except (OSError, ValueError, TypeError) as exc:
        print("Cannot create or finish a new audit JSON: " + reason(exc), file=sys.stderr)
        return 2
    summary = report["summary"]
    largest = summary["max_absolute"]
    at = "unavailable" if largest is None else (
        f"{largest['value']} in {largest['file']} {largest['field']}{list(largest['index'])}")
    print(f"{tag}: {summary['files_compared_in_full']}/{summary['files_expected']} files compared, "
          f"{summary['elements_compared']} elements, max |error| {at}, "
          f"{summary['issue_count']} audit issues. Diagnostics only.")
    return 1 if summary["issue_count"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
