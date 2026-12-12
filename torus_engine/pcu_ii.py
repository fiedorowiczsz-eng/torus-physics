"""Numerical readouts for The Primordial Creation Unit II.

Q is the original quadrature rotation, parameterized here by its angle in radians.
F explicitly adds an antiunitary reflection. It is outside E140 and is not a
deterministic quantum channel on arbitrary unknown qubits. All arithmetic here is
floating point. Exact identities are stated in PrimordialGeneration.lean.
"""
from __future__ import annotations

from math import cos, sin, pi
from .primordial_creation_unit import czterowektor_spinora

Spinor = tuple[complex, complex]


def dial(u: Spinor) -> complex:
    """Relative phase readout C = Z + iY. Zero gives no direction."""
    a, b = u
    return (a + b) * (a - b).conjugate()


def quadrature(u: Spinor, angle: float) -> Spinor:
    """Q at any angle, including the missing point of the Cayley chart."""
    c, s = cos(angle), 1j * sin(angle)
    return c * u[0] + s * u[1], s * u[0] + c * u[1]


def reflected_step(u: Spinor, angle: float) -> Spinor:
    """Apply F = Q J, reversing the Bloch X coordinate and conjugating Ω."""
    reflected = (1j * u[0].conjugate(), -1j * u[1].conjugate())
    return quadrature(reflected, angle)


def pulse(u: Spinor) -> int:
    """Test the incoming state. Near X=0 or Z=0 rounding can change the sign."""
    _, x, _, z = czterowektor_spinora(u)
    return int(x < 0 and z > 0)


def tick(u: Spinor, register: int) -> tuple[Spinor, int]:
    """F at π/3 with a supplied integer register. No hidden turn counter."""
    return reflected_step(u, pi / 3), register + pulse(u)


def untick(u: Spinor, register: int) -> tuple[Spinor, int]:
    """Reverse a tick. The pulse is evaluated on the recovered incoming state."""
    previous = reflected_step(u, -pi / 3)
    return previous, register - pulse(previous)


def read_return(u: Spinor, register: int) -> int:
    """Decode only at returns with a positive initial X and odd steps per turn.

    The autonomous tick realizes this encoding for three steps per turn from
    the positive real dial section, X > 0. No monotone count is implied off it.
    """
    return 2 * register + int(czterowektor_spinora(u)[1] < 0)
