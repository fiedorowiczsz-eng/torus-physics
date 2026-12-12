#!/usr/bin/env python3
"""Independent, finite integer checks for the examples. No Lean build required."""
from math import gcd, lcm, prod


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def coefficients(n):
    return {p: n // p * e for p, e in factors(n).items()}


def derivative(n, primes):
    return sum(value * primes.get(p, 0) for p, value in coefficients(n).items())


def invariants(a, b):
    c = a + b
    assert a > 1 and b > 1 and gcd(a, b) == 1
    R = prod(factors(a * b * c))
    A, B, C = (gcd(*coefficients(x).values()) for x in (a, b, c))
    D = a * b * c // R
    G = gcd(c * A * B, b * A * C, a * B * C) // gcd(A, B, C)
    k = lcm(*(h // gcd(h, x) for h, x in zip((A, B, C), (a, b, c))))
    return R, D, G, k


def check():
    assert invariants(3, 13) == (78, 8, 16, 2)
    assert 3 * 7 - 13 * 1 == 8
    original = {2: 0, 3: -1, 13: 1}
    vals = tuple(derivative(x, original) for x in (3, 13, 16))
    assert vals == (-1, 1, 0) and 3 * vals[1] - 13 * vals[0] == 16

    assert invariants(32, 49) == (42, 3024, 3024, 20)
    rows = {0: (-80, -28, -108), 1: (-48, 21, -27), 20: (560, 952, 1512)}
    for t, (u, v, z) in rows.items():
        assert (u, v, z) == (-80 + 32*t, -28 + 49*t, -108 + 81*t)
        assert 32*v - 49*u == 3024 and u + v == z
    assert rows[1][0] % 80
    for t, weights in [(0, (-1, -2, -1)), (20, (7, 68, 14))]:
        assignment = dict(zip((2, 7, 3), weights))
        assert tuple(derivative(n, assignment) for n in (32, 49, 81)) == rows[t]

    # Enumerate local lifts directly, then recover the two integer parameters.
    checked = 0
    for u in range(-1600, 1601, 16):
        for v in range(-2100, 2101, 7):
            z = u + v
            if z % 27:
                continue
            m, rem = divmod(32*v - 49*u, 3024)
            assert rem == 0
            t, rem = divmod(u + 80*m, 32)
            assert rem == 0 and v == -28*m + 49*t and z == -108*m + 81*t
            extends = u % 80 == v % 14 == z % 108 == 0
            assert extends == (t % 20 == 0)
            if extends:
                s = t // 20
                weights = {2: -m + 8*s, 7: -2*m + 70*s, 3: -m + 15*s}
                assert tuple(derivative(n, weights) for n in (32, 49, 81)) == (u, v, z)
            checked += 1
    print(f"Checked both examples and {checked} local triples, including determinant zero.")

    for j in range(1, 5):
        n = 2**j
        c = 3**n
        a = next(x for x in range(2, c - 1, 12)
                 if 3 not in factors(x * (c - x)) and max(factors(x * (c - x)).values()) == 1)
        R, D, G, k = invariants(a, c - a)
        assert R > c and D == G == 3**(n - 1) and k == n
        print(f"{a} + {c-a} = {c}  D = G = {G}  k = {k}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    check()
