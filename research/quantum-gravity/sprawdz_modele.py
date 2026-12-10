"""Reproduce the exponential metric contractions and four-branch phase estimates."""
from functools import lru_cache

import mpmath as mp
import sympy as sp


def check_exponential_metric():
    t, r, theta, phi = sp.symbols("t r theta phi", real=True)
    mass, energy = sp.symbols("M E", positive=True)
    coords = (t, r, theta, phi)
    a = sp.exp(-2 * mass / r)
    radius = r * sp.exp(mass / r)
    g = (-a, 1 / a, radius**2, radius**2 * sp.sin(theta)**2)

    @lru_cache(None)
    def connection(i, j, k):
        value = (sp.diff(g[i], coords[j]) if i == k else 0)
        value += (sp.diff(g[i], coords[k]) if i == j else 0)
        value -= (sp.diff(g[j], coords[i]) if j == k else 0)
        return sp.simplify(value / (2 * g[i]))

    @lru_cache(None)
    def curvature(i, j, k, l):
        if k == l:
            return sp.S.Zero
        value = sp.diff(connection(i, j, l), coords[k]) - sp.diff(connection(i, j, k), coords[l])
        for h in range(4):
            value += connection(i, h, k) * connection(h, j, l) - connection(i, h, l) * connection(h, j, k)
        return sp.trigsimp(sp.simplify(value), method="fu")

    tangent = (energy / a, -energy, 0, 0)
    screen = (0, 0, 1 / radius, 0)

    def parallel_residual(vector):
        return [sp.simplify(sum(tangent[j] * sp.diff(vector[i], coords[j]) for j in range(4)) +
                            sum(connection(i, j, k) * tangent[j] * vector[k]
                                for j in range(4) for k in range(4))) for i in range(4)]

    assert sp.simplify(sum(g[i]*tangent[i]**2 for i in range(4))) == 0
    assert sp.simplify(sum(g[i]*screen[i]**2 for i in range(4))) == 1
    assert parallel_residual(tangent) == parallel_residual(screen) == [0]*4
    ricci = sp.Matrix(4, 4, lambda j, l: sp.simplify(sum(curvature(i,j,i,l) for i in range(4))))
    expected_ricci = sp.diag(0, -2*mass**2/r**4, 0, 0)
    assert (ricci - expected_ricci).applyfunc(sp.trigsimp) == sp.zeros(4)
    ricci_null = sp.factor((sp.Matrix(tangent).T * ricci * sp.Matrix(tangent))[0])
    tidal = sp.factor(sum(curvature(2,j,2,l)*tangent[j]*tangent[l] for j in range(4) for l in range(4)))
    assert sp.simplify(tidal + mass**2 * energy**2/r**4) == 0
    kretschmann = sp.factor(sp.trigsimp(sum(
        g[i] * curvature(i,j,k,l)**2/(g[j]*g[k]*g[l])
        for i in range(4) for j in range(4) for k in range(4) for l in range(4)), method="fu"))
    expected_k = 4*mass**2*sp.exp(-4*mass/r)*(7*mass**2-16*mass*r+12*r**2)/r**8
    assert sp.simplify(kretschmann - expected_k) == 0
    assert sp.limit(kretschmann, r, 0, dir="+") == 0
    assert sp.limit(-tidal, r, 0, dir="+") == sp.oo
    print("Null geodesic, orthogonal unit screen and parallel transport: OK")
    print("Ric(k,k) =", ricci_null, "  R(e,k,e,k) =", tidal)
    print("Kretschmann scalar =", kretschmann)


def check_matter_phase():
    mp.mp.dps = 100

    for u in (mp.mpf("0.1"), mp.mpf("2e-6")):
        lapse = mp.exp(-u)
        schwarzschild = mp.sqrt(1 - 2*u*lapse)
        gap = 2*lapse*(mp.sinh(u)-u)
        assert mp.almosteq(schwarzschild**2-lapse**2,gap)
        print("Equal areal radius: u =",mp.nstr(u,8),"R/M =",mp.nstr(1/(u*lapse),14),
              "N_Schwarzschild − N_exponential =",mp.nstr(schwarzschild-lapse,16))

    def phase_case(label, scale, depths):
        signs = (1, -1, -1, 1)
        phases = [-scale*mp.expm1(-x) for x in depths]
        exact = sum(sign*phase for sign, phase in zip(signs, phases))
        newton = scale*sum(sign*x for sign, x in zip(signs, depths))
        error_bound = abs(scale)*sum(x**2 for x in depths)
        assert abs(exact - newton) <= error_bound
        amplitudes = [mp.exp(1j*phase)/2 for phase in phases]
        determinant = amplitudes[0]*amplitudes[3] - amplitudes[1]*amplitudes[2]
        concurrence = 2*abs(determinant)
        assert mp.almosteq(concurrence, abs(mp.sin(exact/2)))
        print(label)
        for key,value in (("Δ",exact), ("Δ_Newton",newton), ("Δ−Δ_Newton",exact-newton),
                          ("error bound",error_bound), ("pure-state concurrence",concurrence)):
            print("  ",key,mp.nstr(value,18))

    phase_case("Dimensionless proof witness", mp.mpf(1200), [1/mp.mpf(x) for x in (400,300,300,200)])
    speed = mp.mpf(299792458)
    hbar = mp.mpf("6.62607015e-34")/(2*mp.pi)
    gravity = mp.mpf("6.67430e-11")
    mass = mp.mpf("1e-14")
    duration = mp.mpf(1)
    length = mp.mpf("1e-4")
    distances = [length*k for k in (4,3,3,2)]
    phase_case("Illustrative SI parameters: equal masses 1e-14 kg, T=1 s, d=1e-4 m",
               mass*speed**2*duration/hbar, [gravity*mass/(speed**2*r) for r in distances])


def check_two_pulse_detector():
    """Square first-order amplitudes for a vacuum mode and four real drives."""
    unit = mp.mpc(0, 1)
    # Choose κ=1. A vacuum-to-one tidal matrix element is 1 and then exp(iπ/2).
    matrix_elements = (mp.mpf(1), mp.exp(unit * mp.pi / 2))
    vacuum = [abs(matrix_elements[0] + phase * matrix_elements[1])**2 for phase in (unit, -unit)]
    real_sources = [(x, y) for x in (-1, 1) for y in (-1, 1)]
    classical = [sum(abs(x + phase * y)**2 for x, y in real_sources)/4 for phase in (unit, -unit)]
    assert mp.almosteq(vacuum[0], 0) and mp.almosteq(vacuum[1], 4)
    assert all(mp.almosteq(value, 2) for value in classical)
    print("Two pulses, normalized leading weights (excitation, de-excitation): vacuum (0, 4), classical (2, 2)")


if __name__ == "__main__":
    check_exponential_metric()
    check_matter_phase()
    check_two_pulse_detector()
