"""Static measurements for M12.3. No solver, stepping or dependency on run summaries."""

from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import math
import hashlib
import json
import struct
import numpy as np

ALPHA, Q, J, S = 1 / 16, 1 / 2, 4.0, 4.0
RAYS = ((-113, 17, 29, 53), (-127, -37, 11, 43))
XYZ = (0, 1, 2)
PLANES = ((1, 2), (2, 0), (0, 1))
PAIRS = tuple(combinations(range(4), 2))
FRACTIONS = ("B5", "A5", "B7", "H5", "H7")
RADII = ("R50B_min", "R50B_max", "R50H_min", "R50H_max")
GATES = {
    "B5": (">=", 0.45),
    "A5": (">=", 0.43),
    "B7": (">=", 0.60),
    "H5": (">=", 0.35),
    "H7": (">=", 0.50),
    "R50B_min": (">=", 2.0),
    "R50B_max": ("<=", 7.0),
    "R50H_min": (">=", 2.0),
    "R50H_max": ("<=", 7.0),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def out_json(value):
    return (
        json.dumps(value, ensure_ascii=False, allow_nan=False, sort_keys=True, indent=2)
        + "\n"
    )


def strict_pairs(pairs):
    result = {}
    for k, v in pairs:
        require(k not in result, "duplicate key " + k)
        result[k] = v
    return result


def finite_tree(value):
    if isinstance(value, dict):
        for v in value.values():
            finite_tree(v)
    elif isinstance(value, (list, tuple)):
        for v in value:
            finite_tree(v)
    elif isinstance(value, float):
        require(math.isfinite(value), "non-finite number")


def parse_json(raw):
    v = json.loads(raw, object_pairs_hook=strict_pairs)
    finite_tree(v)
    return v


def read_bytes(file):
    file = Path(file)
    require(file.is_file() and not file.is_symlink(), "missing or linked " + file.name)
    return file.read_bytes()


def numbers(raw, length):
    require(len(raw) == 8 * length, "binary length")
    z = np.frombuffer(raw, "<f8")
    require(np.isfinite(z).all(), "non-finite binary field")
    return z


def decode(raw, n):
    m = n**3
    x = numbers(raw, 14 * m)
    return (
        x[: 4 * m].reshape((n, n, n, 4)),
        x[4 * m : 8 * m].reshape((n, n, n, 4)),
        x[8 * m : 11 * m].reshape((3, n, n, n)),
        x[11 * m :].reshape((3, n, n, n)),
    )


def encode(state):
    return b"".join(np.asarray(v, dtype="<f8", order="C").tobytes() for v in state)


def sup(a):
    x = float(np.max(np.abs(a)))
    require(math.isfinite(x), "non-finite residual")
    return x


def dot(a, b):
    return (a * b).sum(-1)


def forward(a, i):
    return np.roll(a, -1, i)


def curl(t):
    return np.stack(
        [t[i] - forward(t[i], j) + forward(t[j], i) - t[j] for i, j in PLANES]
    )


def divergence(e):
    return sum(e[i] - np.roll(e[i], 1, i) for i in XYZ)


def chart(state):
    u, p, t, e = state
    require(all(np.isfinite(x).all() for x in state), "non-finite state")
    phi = curl(t)
    f = dict(
        unit_error=sup(dot(u, u) - 1),
        tangent_error=sup(dot(u, p)),
        min_dot=min(float(dot(u, forward(u, i)).min()) for i in XYZ),
        max_p=float(np.sqrt(dot(p, p).max())),
        max_E=sup(e),
        max_phi=sup(np.angle(np.exp(1j * phi))),
    )
    require(f["unit_error"] < 1e-11 and f["tangent_error"] < 1e-11, "manifold")
    require(
        f["min_dot"] > 0.6
        and f["max_p"] <= 0.1
        and f["max_E"] < 1
        and f["max_phi"] < math.pi / 3 - 0.08,
        "chart",
    )
    x = e / S
    w = np.sqrt(1 - x * x) * np.exp(1j * t)
    f["bloch_inf"] = sup(x * x + abs(w) ** 2 - 1)
    require(f["bloch_inf"] <= 1e-11, "Bloch sphere")
    return f


def face_energy(t, e):
    # Evaluate the real loss in an oriented clock product stably near unity.
    log_r = 0.5 * np.log1p(-((e / S) ** 2))
    result = []
    for phase, (a, b) in zip(curl(t), PLANES):
        z = log_r[a] + log_r[b] + forward(log_r[a], b) + forward(log_r[b], a)
        result.append(J * (-np.expm1(z) + 2 * np.exp(z) * np.sin(0.5 * phase) ** 2))
    return np.stack(result)


def energy_map(state):
    u, p, t, e = state
    u = u / np.linalg.norm(u, axis=-1, keepdims=True)
    # Quaternion left translation identifies each tangent space with R^3.
    a, b = u[..., :1], u[..., 1:]
    z = []
    for direction in (1, -1):
        for axis in XYZ:
            y = np.roll(u, -direction, axis)
            d = dot(u, y)[..., None]
            v = a * y[..., 1:] - y[..., :1] * b - np.cross(b, y[..., 1:])
            z.append(v * (2 * (2 * d + 1) / (3 * (2 * d - 1) * (d + 1))))
    area = sum(
        np.sum(np.cross(z[i], z[j]) ** 2, axis=-1)
        for i, j in combinations(range(6), 2)
        if j - i != 3
    )
    star = ALPHA * (sum(dot(v, v) for v in z) / 4 + 2 * area) + dot(p, p) / (2 * ALPHA)
    h = sum(np.roll(star, bits, XYZ) for bits in product((0, 1), repeat=3)) / 8
    for v, (i, j) in zip(face_energy(t, e), PLANES):
        h += sum(np.roll(v, bits, (i, j)) for bits in product((0, 1), repeat=2)) / 4
    require(np.isfinite(h).all() and h.min() >= 0, "energy map")
    return h


# Four body diagonals. Signs include the orientation of the primal coordinate frame.
def splits():
    for mask in range(4):
        for axes in permutations(XYZ):
            parity = sum(
                i > j for a, i in enumerate(axes) for j in axes[a + 1 :]
            ) + bin(mask).count("1")
            vertices = [mask]
            for i in axes:
                vertices.append(vertices[-1] ^ (4 >> i))
            yield mask, (-1) ** parity, tuple(vertices)


SPLITS = tuple(splits())


@lru_cache(maxsize=3)
def cells(n):
    ids = np.arange(n**3).reshape((n, n, n))
    return np.stack(
        [
            np.roll(ids, tuple(1 - x for x in c), XYZ).ravel()
            for c in product((0, 1), repeat=3)
        ],
        axis=1,
    )


def ivec(row):
    # A positive power of two per vertex leaves its ray and all cone signs unchanged.
    p = [v.as_integer_ratio() for v in row]
    scale = max(d for a, d in p)
    return tuple(a * (scale // d) for a, d in p)


def idot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def minors(a, b):
    x, y, z, t = a
    u, v, w, r = b
    return (
        x * v - y * u,
        x * w - z * u,
        x * r - t * u,
        y * w - z * v,
        y * r - t * v,
        z * r - t * w,
    )


def det(a, b, c, d):
    x, y, z, t, u, v = minors(a, b)
    i, j, k, l, m, n = minors(c, d)
    return x * n - y * m + z * l + t * k - u * j + v * i


def degree(u, expected):
    n = len(u)
    points = [
        ivec(row)
        for row in struct.iter_unpack(
            "<4d", np.asarray(u, dtype="<f8", order="C").tobytes()
        )
    ]
    norms = [idot(a, a) for a in points]
    require(min(norms) > 0, "zero vertex")
    indices = np.arange(n**3).reshape((n,) * 3)
    for axis in XYZ:
        for i, j in enumerate(forward(indices, axis).ravel().tolist()):
            p = idot(points[i], points[j])
            require(
                p > 0 and 4 * p * p > 3 * norms[i] * norms[j], "exact edge certificate"
            )
    rows = []
    for ray in RAYS:
        counts = [0] * 4
        hits = [0] * 4
        # A great circle in span(e0,e1) misses both rays. This also covers
        # completely singular simplices in the dispersion control.
        outside = not np.any(u[..., 2:]) and any(ray[2:])
        active = 0
        if not outside:
            possible = np.asarray([idot(v, ray) > 0 for v in points])
            candidates = cells(n)
            for cell in candidates[possible[candidates].any(1)].tolist():
                corners = [points[i] for i in cell]
                for part, orient, idx in SPLITS:
                    a, b, c, d = (corners[i] for i in idx)
                    if not any(possible[cell[i]] for i in idx):
                        continue
                    active += 1
                    den = det(a, b, c, d)
                    terms = (
                        det(ray, b, c, d),
                        det(a, ray, c, d),
                        det(a, b, ray, d),
                        det(a, b, c, ray),
                    )
                    if den == 0:
                        require(
                            any(terms), "singular tetrahedron without ray exclusion"
                        )
                        continue
                    sign = 1 if den > 0 else -1
                    smallest = min(terms) if den > 0 else -max(terms)
                    if smallest < 0:
                        continue
                    require(smallest > 0, "preimage on boundary")
                    counts[part] += orient * sign
                    hits[part] += 1
        require(counts == [expected] * 4, "wrong degree")
        rows.append(
            dict(
                ray=list(ray),
                degree=counts,
                preimages=hits,
                cone_tests=active,
                plane_exclusion=bool(outside),
            )
        )
    return rows


# Independent tetrahedron integration. Pair two edges and integrate their
# relative weight s, then their internal fractions t,w. The normalized
# Jacobian is 6 s (1-s). No recurrence, table or rule from the engine is used.
ORDERS = (2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 20, 24, 28, 32, 36)
TARGETS = (2e-8, 3e-13)


@lru_cache(maxsize=None)
def edge_rule(k):
    def unit(n):
        x, w = np.polynomial.legendre.leggauss(n)
        return (x + 1) * 0.5, w * 0.5

    x, a = unit(k + 1)
    y, b = unit(k)
    s, t, w = [u.ravel() for u in np.meshgrid(x, y, y, indexing="ij")]
    wt = np.einsum("i,j,k->ijk", a, b, b).ravel() * 6 * s * (1 - s)
    lam = (s * t, s * (1 - t), (1 - s) * w, (1 - s) * (1 - w))
    require(abs(wt.sum() - 1) < 1e-12, "edge quadrature")
    return np.stack([2 * lam[i] * lam[j] for i, j in PAIRS]), wt / wt.sum()


def averages(d, rho, eps):
    # For 0<=T<=rho expand (1-T)^(-2) about rho/2. All powers below
    # order k are integrated exactly in real arithmetic by the paired rule.
    left = np.arange(len(d))
    ans = np.empty(len(d))
    worst = 0
    for k in ORDERS:
        if not len(left):
            break
        x = rho[left]
        choose = 2 * (k + 1) * (x / (2 - x)) ** k / (1 - x) ** 2 <= eps
        ids = left[choose]
        left = left[~choose]
        if len(ids):
            worst = k
            pair, wt = edge_rule(k)
            width = max(1, 180000 // len(wt))
            for i in range(0, len(ids), width):
                block = ids[i : i + width]
                val = 1 - d[block] @ pair
                np.square(val, out=val)
                np.reciprocal(val, out=val)
                ans[block] = val @ wt
    require(len(left) == 0, "unsupported reader order")
    return ans, worst


def charges(u):
    n = len(u)
    sums = np.zeros((2, n**3))
    orders = [0, 0]
    if np.any(u[..., 2:]):
        v = (u / np.linalg.norm(u, axis=-1, keepdims=True)).reshape(-1, 4)
        corners = cells(n)
        for _, sign, idx in SPLITS:
            w = v[corners[:, idx]]
            dets = sign * np.linalg.det(w) / (48 * math.pi**2)
            dist = np.stack(
                [0.5 * dot(w[:, i] - w[:, j], w[:, i] - w[:, j]) for i, j in PAIRS],
                axis=1,
            )
            mid = w[:, 1] + w[:, 2]
            mid /= np.linalg.norm(mid, axis=1, keepdims=True)
            z = np.einsum("ijk,ik->ij", w, mid).min(1)
            require(z.min() > 0, "tetrahedral chart")
            rho = np.maximum(0, np.minimum(0.75 * dist.max(1), 1 - z * z)) + 2e-14
            for j, eps in enumerate(TARGETS):
                mean, k = averages(dist, rho, eps)
                orders[j] = max(orders[j], k)
                sums[j] += dets * mean
    lo, hi = sums.reshape((2, n, n, n))
    gap = sup(hi - lo)
    require(
        gap <= 1e-9 and abs(float(lo.sum() - hi.sum())) <= 1e-7,
        "quadrature disagreement",
    )
    return (
        lo,
        hi,
        dict(
            orders=orders, totals=[float(lo.sum()), float(hi.sum())], max_difference=gap
        ),
    )


def fields(state, sector):
    u, p, t, e = state
    limits = chart(state)
    counts = degree(u, sector)
    h = energy_map(state)
    low, b, quadrature = charges(u)
    g = sup(divergence(e) / Q - b + sector / b.size)
    require(abs(float(b.sum()) - sector) <= 1e-9, "integrated charge")
    require(g <= 1e-10, "Gauss residual")
    return (
        b,
        h,
        low,
        dict(
            chart=limits,
            rays=counts,
            quadrature=quadrature,
            gauss=g,
            H=float(h.sum()),
            N=float(b.sum()),
        ),
    )


@lru_cache(maxsize=3)
def offsets(n):
    x = np.arange(n)
    v = (x + n // 2) % n - n // 2
    dr = np.array(np.meshgrid(v, v, v, indexing="ij"))
    return dr, (dr * dr).sum(0)


def level_weights(values, r2):
    return np.bincount(r2.ravel(), weights=values.ravel())


def half_and_outer(shells):
    total = float(shells.sum())
    require(total > 0, "empty radial measure")
    c = np.cumsum(shells)
    return [math.sqrt(int(np.searchsorted(c, total * p))) for p in (0.5, 0.9)]


def flux(mask, e, sector):
    n = len(mask)
    chi = mask.astype(float)
    return float(
        sum(np.sum((chi - forward(chi, i)) * e[i]) for i in XYZ) / Q
        + sector * np.sum(chi) / n**3
    )


def radial(b, h, low, e, sector, center):
    d, r2 = offsets(len(h))
    r2 = np.roll(r2, center, XYZ)
    d = np.roll(d, center, (1, 2, 3))
    shell_h = level_weights(h, r2)
    shell_b = level_weights(b, r2)
    shell_a = level_weights(abs(b), r2)
    total = float(h.sum())
    require(total > 0, "empty energy")
    r50h, r90h = half_and_outer(shell_h)
    row = dict(
        center=list(center),
        R50H=r50h,
        R90H=r90h,
        RMS_H=math.sqrt(float((h * r2).sum() / total)),
        energy_offset=[float((h * x).sum() / total) for x in d],
        shells=dict(H=shell_h.tolist(), B=shell_b.tolist(), absB=shell_a.tolist()),
    )
    if sector:
        row["R50B"], row["R90B"] = half_and_outer(shell_a)
        row["charge_offset"] = [float((b * x).sum() / b.sum()) for x in d]
    for r in (5, 7):
        mask = r2 <= r * r
        high = float(b[mask].sum())
        coarse = float(low[mask].sum())
        cut = flux(mask, e, sector)
        require(
            abs(cut - high) <= 1e-7 and abs(coarse - high) <= 1e-7,
            "Gauss cut or order disagreement",
        )
        row["B" + str(r)] = high
        row["H" + str(r)] = float(h[mask].sum() / total)
        row["cut" + str(r)] = cut
        row["low_B" + str(r)] = coarse
        if sector:
            row["A" + str(r)] = float(abs(b[mask]).sum() / shell_a.sum())
    return row


def peaks(b, h, low, e, sector):
    require(float(h.sum()) > 0, "zero energy")
    if not sector:
        # Exact periodic ball membership. FFT locates the maximum over every
        # site, followed by a direct sum over that ball as a consistency check.
        _, r2 = offsets(len(h))
        mass = np.fft.ifftn(np.fft.fftn(h) * np.fft.fftn(r2 <= 25)).real
        pos = tuple(int(i) for i in np.unravel_index(mass.argmax(), mass.shape))
        high = float(h[np.roll(r2, pos, XYZ) <= 25].sum() / h.sum())
        require(abs(high - mass.max() / h.sum()) < 1e-12, "ball scan")
        row = radial(b, h, low, e, 0, (0, 0, 0))
        return dict(
            H5_origin=row["H5"], H5_peak=high, scan_center=list(pos), profiles=[row]
        )
    rows = [
        radial(b, h, low, e, sector, tuple(map(int, c)))
        for c in np.argwhere(h == h.max())
    ]
    scores = {k: min(row[k] for row in rows) for k in FRACTIONS}
    for k in ("R50B", "R50H"):
        scores[k + "_min"] = min(x[k] for x in rows)
        scores[k + "_max"] = max(x[k] for x in rows)
    return dict(scores=scores, profiles=rows)


def misses(scores):
    require(set(scores) == set(GATES), "score keys")
    bad = []
    for k, (relation, limit) in GATES.items():
        x = scores[k]
        require(type(x) in (float, int) and math.isfinite(x), "invalid score " + k)
        if x < limit if relation == ">=" else x > limit:
            bad.append(k)
    return bad
