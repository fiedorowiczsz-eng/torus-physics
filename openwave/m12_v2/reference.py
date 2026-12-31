"""Independent one-step reference for small, regular states (NumPy only).

Use the scalar Gram energy, complex clocks, oriented determinants and
fixed Gauss-Legendre integration after a Duffy map. No C++ data tables.
"""

from functools import lru_cache
from itertools import permutations, product, combinations
from math import pi
import numpy as np

alpha, q, S, J = 1 / 16, 0.5, 4.0, 4.0
axes = ((0, 1, 2), (1, 2, 0), (2, 0, 1))


def dot(x, y):
    return np.sum(x * y, axis=-1)


def scaled(a, x):
    return a[..., None] * x


def project(u, p):
    return p - scaled(dot(u, p), u)


def shift(x, axis):
    return np.roll(x, -1, axis)


def normal(x, y, z):
    # Cofactors of the last row in det(x,y,z,v).
    mat = np.stack((x, y, z), axis=-2)
    return np.stack(
        [(-1) ** (3 - i) * np.linalg.det(np.delete(mat, i, axis=-1)) for i in range(4)],
        axis=-1,
    )


def gradient(u):
    # Differentiate s_a=f_a^2(1-t_a^2) and
    # z_a.z_b=f_a f_b(y_a.y_b - t_a t_b) on the unit manifold.
    y = np.stack([np.roll(u, -sign, ax) for sign in (1, -1) for ax in range(3)])
    t = dot(u, y)
    f = (2 / 3) * (2 * t + 1) / ((2 * t - 1) * (t + 1))
    lf = 2 / (2 * t + 1) - 2 / (2 * t - 1) - 1 / (t + 1)
    s = f * f * (1 - t * t)
    ds = 2 * (s * lf - t * f * f)
    dt = ds / 4
    dy = np.zeros_like(y)
    for i, j in combinations(range(6), 2):
        if j == i + 3:
            continue
        r = f[i] * f[j]
        gij = r * (dot(y[i], y[j]) - t[i] * t[j])
        for a, b in ((i, j), (j, i)):
            dt[a] += 2 * ds[a] * s[b] - 4 * gij * (gij * lf[a] - r * t[b])
            dy[a] -= scaled(4 * gij * r, y[b])
    grad = scaled(dt, y).sum(0)
    for i in range(6):
        grad += np.roll(dy[i] + scaled(dt[i], u), 1 if i < 3 else -1, i % 3)
    return alpha * project(u, grad)


def circulation(t):
    return np.stack([t[b] + shift(t[c], b) - shift(t[b], c) - t[c] for a, b, c in axes])


def transpose(f):
    r = np.zeros_like(f)
    for a, b, c in axes:
        r[b] += f[a] - np.roll(f[a], 1, c)
        r[c] += np.roll(f[a], 1, b) - f[a]
    return r


def link_rates(t, e):
    w = np.sqrt(1 - (e / S) ** 2) * np.exp(1j * t)
    faces = np.stack(
        [w[b] * shift(w[c], b) * np.conj(shift(w[b], c) * w[c]) for a, b, c in axes]
    )
    g = np.zeros_like(t)
    for a, b, c in axes:
        g[b] += faces[a].real + np.roll(faces[a].real, 1, c)
        g[c] += faces[a].real + np.roll(faces[a].real, 1, b)
    return -q * J * e * g / (S * S - e * e), q * J * transpose(faces.imag)


@lru_cache(maxsize=None)
def gauss(n):
    x, w = np.polynomial.legendre.leggauss(n)
    return (x + 1) / 2, w / 2


@lru_cache(maxsize=None)
def simplex(d, k):
    x, w = gauss(k)
    t = np.stack(np.meshgrid(*[x] * d, indexing="ij"), axis=-1).reshape(-1, d)
    weight = np.prod(
        np.stack(np.meshgrid(*[w] * d, indexing="ij"), axis=-1), axis=-1
    ).ravel()
    left = np.ones(len(weight))
    columns = []
    for j in range(d):
        weight *= left
        columns.append(left * t[:, j])
        left = left * (1 - t[:, j])
    lam = np.column_stack(columns + [left])
    products = np.stack(
        [2 * lam[:, i] * lam[:, j] for i, j in combinations(range(d + 1), 2)]
    )
    weight /= weight.sum()
    return products, weight, lam


def integrate(v, dim, k):
    pair, weight, lam = simplex(dim, k)
    v = v.reshape(-1, dim + 1, 4)
    factors = np.stack(
        [1 - dot(v[:, i], v[:, j]) for i, j in combinations(range(dim + 1), 2)], axis=-1
    )
    w = weight if dim == 3 else weight[:, None] * lam
    return np.concatenate(
        [
            (1 / (1 - g @ pair) ** 2) @ w
            for g in np.array_split(factors, 1 + len(v) // 320)
        ]
    )


def charge(u):
    # Signed determinants use the four body diagonals separately.
    total = np.zeros(u.shape[:-1])
    for y, z in product((0, 1), repeat=2):
        for perm in permutations(range(3)):
            start = np.array([0, y, z])
            offsets = (
                np.vstack(
                    [
                        start,
                        start
                        + np.cumsum(
                            np.eye(3, dtype=int)[list(perm)] * (1 - 2 * start), axis=0
                        ),
                    ]
                )
                - 1
            )
            verts = np.stack(
                [np.roll(u, tuple(-v), axis=(0, 1, 2)) for v in offsets], axis=-2
            )
            sign = (1 if perm in axes else -1) * (1 - 2 * y) * (1 - 2 * z)
            total += (
                sign
                * np.linalg.det(verts)
                * integrate(verts, 3, 10).reshape(total.shape)
            )
    return total / (48 * pi * pi)


def triangle_map(u):
    ids = np.arange(len(u) ** 3).reshape(u.shape[:-1])
    faces = []
    for a, b, c in axes:
        corners = [
            np.roll(ids, (1, 1), (b, c)),
            np.roll(ids, 1, c),
            ids,
            np.roll(ids, 1, b),
        ]
        faces.append(
            np.stack(
                [
                    np.stack([corners[(i + j) % 4] for j in range(3)], axis=-1)
                    for i in range(4)
                ],
                axis=-2,
            )
        )
    index = np.stack(faces)
    pts = u.reshape(-1, 4)[index.reshape(-1, 3)]
    area = normal(*pts.transpose(1, 0, 2)) / (8 * pi * pi)
    coeff = integrate(pts, 2, 12)
    return index, (coeff[..., None] * area[:, None, :]).reshape(index.shape + (4,))


def field_step(u, p, theta, e, h):
    dt = np.zeros_like(theta)
    de = np.zeros_like(e)
    for _ in range(20):
        x, y = link_rates(theta + dt / 2, e + de / 2)
        x *= h
        y *= h
        diff = max(np.max(abs(x - dt)), np.max(abs(y - de)))
        dt, de = x, y
        if diff < 2e-17:
            break
    else:
        raise ArithmeticError("reference midpoint")
    index, g = triangle_map(u)
    correction = np.zeros_like(p.reshape(-1, 4))
    np.add.at(correction, index.ravel(), (g * dt[..., None, None, None]).reshape(-1, 4))
    return u, p + correction.reshape(p.shape), theta + dt, e + de


def magnetic(u, v, f):
    # Integrate directly on the segment instead of evaluating I and K analytically.
    out = np.zeros_like(u)
    for ax in range(3):
        x = np.roll(u, 1, ax)
        y = np.roll(v, 1, ax)
        n0 = normal(x, u, y)
        n1 = normal(x, u, v)
        for t, w in zip(*gauss(10)):
            z = (1 - t) * x + t * u
            cross = scaled(
                w * f[ax] / (2 * pi * pi * dot(z, z) ** 2), (1 - t) * n0 + t * n1
            )
            out += t * cross + (1 - t) * shift(cross, ax)
    return out


def chord(u, b, t):
    y = (1 - t) * u + t * b
    norm = np.sqrt(dot(y, y))[..., None]
    x = y / norm
    return x, project(x, b - u) / norm, norm


def drift(u, p, theta, e, h):
    f = np.angle(np.exp(1j * circulation(theta)))
    a = h / alpha
    delta = a * project(u, p)
    for _ in range(16):
        co = np.sqrt(1 - dot(delta, delta))
        b = scaled(co, u) + delta
        left, right = np.zeros_like(p), np.zeros_like(p)
        for t, w in zip(*gauss(6)):
            x, v, norm = chord(u, b, t)
            mag = w * magnetic(x, v, f) / norm
            left += (1 - t) * mag
            right += t * mag
        trial = a * project(u, p - left)
        if np.max(abs(trial - delta)) < 2e-17:
            break
        delta = trial
    else:
        raise ArithmeticError("reference chord")
    momentum = (scaled(co, delta) - scaled(dot(delta, delta), u)) / a - project(
        b, right
    )
    transport = np.zeros_like(e)
    for t, w in zip(*gauss(6)):
        x, v, _ = chord(u, b, t)
        ix, g = triangle_map(x)
        transport += w * dot(g, v.reshape(-1, 4)[ix]).sum(axis=(-1, -2))
    return b, momentum, theta, e + q * transport


def step(state, h):
    u, p, t, e = state
    mid = field_step(u, p - h * gradient(u) / 2, t, e, h / 2)
    out = drift(*mid, h)
    u, p, t, e = field_step(*out, h / 2)
    return u, p - h * gradient(u) / 2, t, e


def gauss_field(b):
    # Input construction only. Remove the scalar zero mode in the periodic Poisson solve.
    k = 4 * np.sin(np.pi * np.arange(len(b)) / len(b)) ** 2
    lap = k[:, None, None] + k[None, :, None] + k[None, None, :]
    inv = np.divide(1.0, lap, out=np.zeros_like(lap), where=lap > 0)
    v = np.fft.ifftn(np.fft.fftn(b) * inv).real
    return q * np.stack([v - shift(v, a) for a in range(3)])
