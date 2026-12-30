"""M12. Periodic 3D lattice, two complex amplitudes and real U(1) link fields.

Clean NumPy port of the author's T3KernelEM fixed-parameter dynamics.
Use arrays z[x,y,z,component] and A[direction,x,y,z], E[direction,x,y,z].
No rescaling of the norm, line-closure correction, projection, or external fields.
"""
from dataclasses import dataclass
import math
import numpy as np


def require(test, reason):
    if not test:
        raise ValueError(reason)


def density(z):
    return (z.real**2 + z.imag**2).sum(axis=-1)


def diff(u, axis):
    return np.roll(u, -1, axis=axis) - u


def back(u, axis):
    return u - np.roll(u, 1, axis=axis)


def divergence(E):
    return sum(back(E[d], d) for d in range(3))


def curl(A):
    return np.stack([diff(A[j], i) - diff(A[i], j)
                     for i, j in ((1, 2), (2, 0), (0, 1))])


def magnetic_force(A):
    # The adjoint plaquette curl applied to curl(A), positive semidefinite.
    b = curl(A)
    return np.stack([back(b[k], j) - back(b[j], k)
                     for j, k in ((1, 2), (2, 0), (0, 1))])


def peak(x):
    return float(np.max(np.abs(x)))


def frequency(trace, h):
    """Interior three-sample least squares, with no supplied frequency."""
    v = np.asarray(trace, dtype=np.float64)
    require(v.ndim == 1 and len(v) >= 4 and np.isfinite(v).all() and h > 0,
            "invalid samples or time step")
    den = 2 * math.fsum(v[1:-1] ** 2)
    require(den > 0 and math.isfinite(den), "zero or nonfinite signal power")
    c = math.fsum(v[1:-1] * (v[:-2] + v[2:])) / den
    require(-1 <= c <= 1, "invalid arccos argument")
    return math.acos(c) / h


@dataclass(frozen=True)
class Model:
    kappa: float = 0.5
    lam: float = 0.5
    q: float = 0.5

    def gauss(self, z, E, background):
        return divergence(E) - self.q * (density(z) - background)

    def energy(self, z, A, E):
        value = (np.sum(E**2) + np.sum(curl(A)**2) +
                 self.lam * np.sum(density(z)**2)) / 2
        for d in range(3):
            U = np.exp(1j * self.q * A[d])
            value += self.kappa * np.sum(density(np.roll(z, -1, axis=d) - U[..., None]*z))
        return float(value)

    def line_data(self, A_d, d, dt):
        """Gauge every periodic line to its own mean link phase."""
        n = A_d.shape[d]
        shape = [1, 1, 1]
        shape[d] = n
        index = np.arange(n).reshape(shape)
        phase = self.q * A_d
        mean = phase.mean(axis=d, keepdims=True)
        prefix = np.cumsum(phase, axis=d) - phase
        G = np.exp(1j * (index * mean - prefix))
        angle = (2 * np.pi / n) * index - mean
        evolution = np.exp(-2j * dt * self.kappa * (1 - np.cos(angle)))
        # Unnormalised forward FFT. This is the weight in the sum of currents.
        flux_weight = (2 * self.kappa / n) * np.sin(angle)
        return G, evolution, flux_weight

    def axis_flow(self, z, d, dt, line):
        """Simultaneous hopping on all bonds, plus the time-integrated link current."""
        G, evolution, flux_weight = line
        modes = np.fft.fft(z * G[..., None], axis=d)
        line_current = np.sum(flux_weight * density(modes), axis=d, keepdims=True)
        result = np.fft.ifft(modes * evolution[..., None], axis=d) * G.conj()[..., None]
        # Q_j = C - sum_{i<=j} delta rho_i from continuity.
        # The conserved total current fixes the remaining harmonic part C.
        prefix = np.cumsum(density(result) - density(z), axis=d)
        C = (dt * line_current + prefix.sum(axis=d, keepdims=True)) / z.shape[d]
        return result, C - prefix

    def step(self, z, A, E, h, *, omit_first_x=False):
        """P B X Y Z S Z Y X B P. Input arrays are left intact.

        The omission switch is used only for the published negative control.
        """
        require(z.ndim == 4 and z.shape[-1] == 2 and
                (3,) + z.shape[:3] == A.shape == E.shape, "inconsistent dimensions")
        require(A.dtype == E.dtype == np.float64 and z.dtype == np.complex128,
                "binary64 arrays required")
        dt = h / 2
        snapshot("entry", None, z, A, E)
        A = A - dt * E
        snapshot("P", None, z, A, E)
        kick = dt * magnetic_force(A)
        magnetic(1, "before", E)
        E = E + kick
        magnetic(1, "after", E)
        snapshot("B", None, z, A, E)
        lines = [self.line_data(A[d], d, dt) for d in range(3)]
        for d in (0, 1, 2):
            z, Q = self.axis_flow(z, d, dt, lines[d])
            if not (omit_first_x and d == 0):
                if d == 1:
                    E[d] += self.q * Q
                else:
                    E[d] -= self.q * Q
            snapshot("XYZ"[d], d, z, A, E)
        z = z * np.exp(-1j * self.lam * h * density(z))[..., None]
        snapshot("S", None, z, A, E)
        for d in (2, 1, 0):
            z, Q = self.axis_flow(z, d, dt, lines[d])
            E[d] -= self.q * Q
            snapshot("XYZ"[d], d, z, A, E)
        magnetic(2, "before", E)
        E += kick
        magnetic(2, "after", E)
        snapshot("B", None, z, A, E)
        A -= dt * E
        snapshot("P", None, z, A, E)
        return z, A, E
