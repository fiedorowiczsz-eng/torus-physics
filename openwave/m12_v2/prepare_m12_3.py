"""Build M12.3 input bytes and check t=0 only. This file never evolves a state."""

import argparse
from pathlib import Path
import math
import numpy as np
from measure_m12_3 import (
    ALPHA,
    Q,
    J,
    S,
    XYZ,
    PLANES,
    decode,
    encode,
    fields,
    peaks,
    divergence,
    curl,
    forward,
    face_energy,
    dot,
    sup,
    require,
    sha,
    out_json,
    read_bytes,
    misses,
)

ROOT = Path(__file__).resolve().parent
REST = {
    18: "994ff5da3893fd65e9cada617cdafcf7b615b4718f58065249d35e340121840c",
    24: "49ba5ef9d95af072b0b077c401d41802c33cd60e33d17114787786766614cdae",
}


def stationarity(raw, n):
    """Only on the two static, pinned rest states. No trial update.
    At rest the E derivative must be a periodic gradient including zero mean.
    With A=-j the constrained matter derivative is grad V + q A^T W_E.
    """
    require(sha(raw) == REST[n], "rest identity before static differentiation")
    u, p, t, e = decode(raw, n)
    require(not np.any(p) and not np.any(t), "rest momenta or phase")
    from reference import gradient, triangle_map

    r = np.sqrt(1 - (e / S) ** 2)
    g = np.zeros_like(e)
    for a, b in PLANES:
        f = r[a] * r[b] * forward(r[a], b) * forward(r[b], a)
        g[a] += f + np.roll(f, 1, b)
        g[b] += f + np.roll(f, 1, a)
    g *= J * e / (S * S - e * e)
    freq = 4 * np.sin(np.pi * np.arange(n) / n) ** 2
    lap = freq[:, None, None] + freq[None, :, None] + freq[None, None, :]
    rhs = np.fft.fftn(divergence(g))
    psi = np.fft.ifftn(np.divide(rhs, lap, out=np.zeros_like(rhs), where=lap > 0)).real
    gauge = np.stack([psi - forward(psi, i) for i in XYZ])
    ids, blocks = triangle_map(u)
    pull = np.zeros_like(u).reshape(-1, 4)
    np.add.at(pull, ids.ravel(), (g[..., None, None, None] * blocks).reshape(-1, 4))
    matter = gradient(u)
    coupling = Q * pull.reshape(u.shape)
    residual = matter + coupling
    residual -= dot(residual, u)[..., None] * u
    out = dict(
        gradient_projection=sup(g - gauge),
        tangent_residual=sup(residual),
        matter_term=sup(matter),
        coupling_term=sup(coupling),
        curl=sup(curl(g)),
        harmonic=sup(g.mean(axis=(1, 2, 3))),
    )
    require(
        max(
            out["gradient_projection"],
            out["tangent_residual"],
            out["curl"],
            out["harmonic"],
        )
        < 1e-10,
        "constrained stationarity",
    )
    return out


def check_start(raw, n, arm, rest_H=None):
    """The three prospective arms receive algebraic tests only."""
    z = decode(raw, n)
    sector = int(arm != "F")
    b, h, low, a = fields(z, sector)
    a.update(peaks(b, h, low, z[-1], sector))
    a.update(sha256=sha(raw), bytes=len(raw), n=n, arm=arm)
    require(0 < a["H"] <= 25, "initial energy")
    if sector:
        require(not misses(a["scores"]), "initial localization")
    if arm == "rest":
        require(
            20 <= a["H"] <= 24.4 and h[0, 0, 0] == h.max(), "uncentered or out of scale"
        )
        a["stationarity"] = stationarity(raw, n)
    elif arm == "F":
        require(
            abs(a["H"] / rest_H - 0.02) <= 1e-11 and a["H5_origin"] >= 0.75,
            "dispersal start",
        )
        require(
            not np.any(z[0][..., 1:])
            and np.all(z[0][..., 0] == 1)
            and not np.any(z[1][..., [0, 2, 3]])
            and not np.any(z[2])
            and not np.any(z[3]),
            "free plane",
        )
    else:
        require(
            arm in ("C-R", "C-A") and abs(a["H"] / rest_H - 1.02) <= 1e-11,
            "charged launch",
        )
    return a


def normalized(p):
    size = float(np.sqrt(np.sum(p * p)))
    require(0 < size < math.inf, "empty direction")
    return p / size


def construct(raw, n, H):
    require(sha(raw) == REST[n], "wrong rest")
    u, _, _, e = decode(raw, n)
    delta = 0.02 * H
    x = np.indices((n,) * 3, dtype=float)
    scale = 2 * math.pi / n

    def g(r, a):
        return np.exp((np.cos(scale * r) - 1).sum(axis=0) / (scale * a) ** 2)

    # Coordinates are unwrapped indices. Trigonometric functions supply the period.
    dual = x + 0.5
    axes = np.eye(3)[:, :, None, None, None]
    clock = np.stack([c * g(x + 0.5 * axes[i], 2.25) for i, c in enumerate((2, -3, 1))])
    size = float(np.sqrt(np.sum(curl(clock) ** 2)))
    require(0 < size < math.inf, "field denominator")
    t = math.sqrt(0.4 * delta / J) * clock / size
    cost = float((face_energy(t, e) - face_energy(np.zeros_like(t), e)).sum())
    require(0 <= cost <= 0.2 * delta, "field share")
    proj = [v - u * u[..., i : i + 1] for i, v in enumerate(np.eye(4)[:3])]
    s = np.sin(scale * dual)[..., None]
    p_r = proj[0]
    p_a = (
        (1 + 0.35 * s[0] - 0.21 * s[1]) * proj[0]
        + 0.23 * s[2] * proj[1]
        + 0.17 * s[0] * proj[2]
    )
    arms = {}
    for key, v in (("C-R", p_r), ("C-A", p_a)):
        p = math.sqrt(2 * ALPHA * (delta - cost)) * normalized(
            g(dual, 3.6)[..., None] * v
        )
        arms[key] = encode((u, p, t, e))
    plane = np.zeros_like(u)
    plane[..., 0] = 1.0
    direction = np.zeros_like(u)
    f = g(dual, 1.8)
    direction[..., 1] = f - f.mean()
    p = math.sqrt(2 * ALPHA * delta) * normalized(direction)
    arms["F"] = encode((plane, p, np.zeros_like(t), np.zeros_like(e)))
    return arms


def build(dest, only_rest=False):
    require(not dest.exists(), "destination must be new")
    raw = {n: read_bytes(ROOT / f"rest_{n}.bin") for n in REST}
    summaries = {}
    for n in REST:
        require(sha(raw[n]) == REST[n], "rest digest")
        summaries[f"rest_{n}.bin"] = check_start(raw[n], n, "rest")
    # Both static qualifications precede construction of any disturbance.
    outputs = {}
    if not only_rest:
        for n in REST:
            h = summaries[f"rest_{n}.bin"]["H"]
            for key, buf in construct(raw[n], n, h).items():
                name = f"{key}_{n}.bin"
                summaries[name] = check_start(buf, n, key, h)
                outputs[name] = buf
    dest.mkdir()
    for k, data in outputs.items():
        with (dest / k).open("xb") as f:
            f.write(data)
    report = dict(method="t=0 only", time_steps=0, substeps=0, states=summaries)
    (dest / "static.json").write_text(out_json(report), encoding="utf-8")
    print(out_json({k: v["sha256"] for k, v in summaries.items()}), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--rest-only", action="store_true")
    args = parser.parse_args()
    build(args.destination, args.rest_only)
