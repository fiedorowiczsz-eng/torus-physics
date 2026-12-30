"""Independent Taylor reference for the two locked periodic lattice cases."""

import hashlib
import json
import math
import os
from pathlib import Path
import sys

# Set thread limits before loading NumPy or its numerical libraries.
for variable in (
    "OMP_NUM_THREADS", "OMP_THREAD_LIMIT", "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS",
):
    os.environ[variable] = "1"

import numpy as np


USAGE = "usage: python -I -B taylor.py INPUTS_DIR TAG OUTPUT_DIR"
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
HEADER = "case,x,y,z,u0,v0,u1,v1,ax,ay,az,ex,ey,ez,chi"
LEVELS = ((6, 1.0 / 40), (12, 1.0 / 80), (24, 1.0 / 160))
STAGES = ("entry", "P", "B", "X", "Y", "Z", "S", "Z", "Y", "X", "B", "P")
AXIS = {"X": 0, "Y": 1, "Z": 2}
KAPPA = LAMBDA = CHARGE = 0.5


def read_case(directory, tag):
    """Authenticate the original bytes and decode in x, y, z order (z fastest)."""
    shape, expected = CASES[tag]
    raw = (directory / (tag + ".csv")).read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != expected:
        raise ValueError(f"{tag} input SHA-256 mismatch")

    volume = math.prod(shape)
    lines = raw.decode("ascii").splitlines()
    if len(lines) != volume + 1 or lines[0] != HEADER:
        raise ValueError(f"{tag} header or row count mismatch")

    words = np.empty(shape + (11,), dtype=np.int64)
    for site, line in zip(np.ndindex(shape), lines[1:], strict=True):
        row = line.split(",")
        if len(row) != 15 or row[:4] != [tag, *map(str, site)]:
            raise ValueError(f"{tag} malformed or misplaced row at {site}")
        words[site] = [int(field) for field in row[4:]]

    # Sum integer squares before any rounding. The last column (chi) is unused.
    matter = words[..., :4]
    total = int(np.sum(matter * matter, dtype=np.int64))
    rho_bar = np.float64(total / (16384 * volume))
    z = np.empty(shape + (2,), dtype=np.complex128)
    z.real = matter[..., 0::2] / 128.0
    z.imag = matter[..., 1::2] / 128.0
    A = words[..., 4:7] / 64.0
    E = words[..., 7:10] / (32768.0 * volume)
    return (z, A, E), rho_bar, digest


def magnetic_force(A):
    """Scatter the oriented flux of each plaquette once to its four edges."""
    shape = A.shape[:3]
    force = np.zeros_like(A)
    for r in np.ndindex(shape):
        ahead = [
            r[:a] + ((r[a] + 1) % shape[a],) + r[a + 1:]
            for a in range(3)
        ]
        for a, b in ((0, 1), (0, 2), (1, 2)):
            e0 = r + (a,)
            e1 = ahead[a] + (b,)
            e2 = ahead[b] + (a,)
            e3 = r + (b,)
            flux = (A[e1] - A[e3]) - (A[e2] - A[e0])
            force[e0] += flux
            force[e1] += flux
            force[e2] -= flux
            force[e3] -= flux
    return force


def axis_flow(z, A, axis, tau, degree):
    """Propagate every line on one axis and integrate its signed link currents."""
    length = z.shape[axis]
    sites = np.arange(length)
    plus = (sites + 1) % length
    minus = (sites - 1) % length
    U = np.exp(1j * CHARGE * A[..., axis])
    forward_link = U.conj()[..., None]
    backward_link = np.take(U, minus, axis=axis)[..., None]

    # c[j] multiplies (t/tau)**j. Both spinor components use the same links.
    c = [z]
    forward = []
    for j in range(degree + 1):
        forward.append(forward_link * np.take(c[j], plus, axis=axis))
        if j < degree:
            backward = backward_link * np.take(c[j], minus, axis=axis)
            Lc = KAPPA * (2.0 * c[j] - forward[j] - backward)
            c.append((-1j * tau / (j + 1)) * Lc)

    # Sum high powers first. Retain all pairs, including j + k > degree.
    z_out = np.zeros_like(z)
    integral = np.zeros(U.shape, dtype=np.complex128)
    for j in range(degree, -1, -1):
        z_out += c[j]
        bra = c[j].conj()
        row = np.zeros_like(integral)
        for k in range(degree, -1, -1):
            ket = forward[k]
            inner = bra[..., 0] * ket[..., 0] + bra[..., 1] * ket[..., 1]
            row += inner / (j + k + 1)
        integral += row
    return z_out, (2.0 * KAPPA * tau) * integral.imag


def history(first, count):
    values = np.empty((count,) + first.shape, dtype=first.dtype, order="C")
    values[0] = first
    return values


def trajectory(initial, rho_bar, tag, degree, m, h):
    """Start from untouched input arrays for every degree and level."""
    z, A, E = (field.copy(order="C") for field in initial)
    tau = h / 2.0
    result = {
        "z": history(z, m + 1),
        "A": history(A, m + 1),
        "E": history(E, m + 1),
        "n": np.arange(m + 1, dtype=np.int64),
        "h": np.array(h, dtype=np.float64),
        "tag": np.array(tag, dtype=np.str_),
        "degree": np.array(degree, dtype=np.int64),
        "rho_bar": np.array(rho_bar, dtype=np.float64),
    }
    if degree == 12:
        result["trace_z"] = history(z, len(STAGES))
        result["trace_A"] = history(A, len(STAGES))
        result["trace_E"] = history(E, len(STAGES))
        result["stages"] = np.array(STAGES, dtype=np.str_)
        currents, axes = [], []

    for step in range(m):
        tracing = degree == 12 and step == 0
        for index, stage in enumerate(STAGES[1:], start=1):
            if stage == "P":
                A -= tau * E
            elif stage == "B":
                b = magnetic_force(A)
                if tracing and "b" not in result:
                    result["b"] = b
                E += tau * b
            elif stage == "S":
                rho = np.sum(z.real * z.real + z.imag * z.imag, axis=-1)
                z *= np.exp(-1j * h * LAMBDA * rho)[..., None]
            else:
                axis = AXIS[stage]
                z, Q = axis_flow(z, A, axis, tau, degree)
                E[..., axis] -= CHARGE * Q
                if tracing:
                    currents.append(Q)
                    axes.append(axis)

            if tracing:
                result["trace_z"][index] = z
                result["trace_A"][index] = A
                result["trace_E"][index] = E

        result["z"][step + 1] = z
        result["A"][step + 1] = A
        result["E"][step + 1] = E

    if degree == 12:
        result["Q"] = np.stack(currents)
        result["axes"] = np.array(axes, dtype=np.int64)
    return result


def file_hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    if (len(sys.argv) != 4 or sys.argv[2] not in CASES
            or not sys.flags.isolated or not sys.flags.dont_write_bytecode):
        raise SystemExit(USAGE)
    if (sys.implementation.name != "cpython" or sys.version_info[:3] != (3, 12, 16)
            or np.__version__ != "2.3.5"):
        raise SystemExit("Required runtime: CPython 3.12.16 and NumPy 2.3.5")

    inputs, tag, output = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
    source = Path(__file__)
    source_sha = file_hash(source)
    np.seterr(all="raise")
    initial, rho_bar, input_sha = read_case(inputs, tag)

    output_hashes = {}
    # Leave partial files in place on failure. Never reuse the directory.
    output.mkdir(parents=False, exist_ok=False)
    for m, h in LEVELS:
        for degree in (12, 16):
            fields = trajectory(initial, rho_bar, tag, degree, m, h)
            for key, value in fields.items():
                if value.dtype.hasobject or not value.flags.c_contiguous:
                    raise ValueError(f"Invalid storage for {key}")
                if value.dtype.kind in "fc" and not np.isfinite(value).all():
                    raise FloatingPointError(f"Nonfinite values in {key}")
            path = output / f"R{degree}_m{m}.npz"
            with path.open("xb") as stream:
                np.savez(stream, allow_pickle=False, **fields)
            output_hashes[path.name] = file_hash(path)
    if file_hash(source) != source_sha:
        raise RuntimeError("Source changed during execution")

    print(json.dumps({
        "tag": tag, "input_sha256": input_sha, "source_sha256": source_sha,
        "output_sha256": output_hashes,
    }, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
