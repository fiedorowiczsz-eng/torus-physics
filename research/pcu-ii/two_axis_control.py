"""Porównanie jednej osi z dwiema. Dokładne ułamki, bez bibliotek zewnętrznych.
Python 3.10+ bez -O. To kontrola matematyczna proponowanego testu.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import prod


def step(u, a, axis):
    # u koduje (x+iy, z+iw).  r²+s²=1 dla każdego a.
    x, y, z, w = u
    r, s = (1 - a*a)/(1 + a*a), 2*a/(1 + a*a)
    if axis == 'X':  # reguła Cayleya z TorusPhysics
        return r*x-s*w, r*y+s*z, r*z-s*y, r*w+s*x
    if axis == 'Z':  # dodatkowy obrót diag(r+is, r-is)
        return r*x-s*y, r*y+s*x, r*z+s*w, r*w-s*z
    raise ValueError(axis)


def bloch_row(u):
    x, y, z, w = u
    return (Q(1), 2*(x*z+y*w), 2*(x*w-y*z), x*x+y*y-z*z-w*w)


def det(rows):
    assert len(rows) == 4
    out = Q(0)
    for p in permutations(range(4)):
        inv = sum(p[i] > p[j] for j in range(4) for i in range(j))
        out += (-1)**inv * prod(row[p[i]] for i, row in enumerate(rows))
    return out


def trial(a, alternating):
    u = Q(1), Q(0), Q(0), Q(0)
    rows = [bloch_row(u)]
    bit = 0
    for _ in range(3):
        axis = 'Z' if alternating and bit else 'X'
        nxt = step(u, a, axis)
        assert sum(v*v for v in nxt) == 1
        assert step(nxt, -a, axis) == u
        u = nxt
        bit = 1-bit
        rows.append(bloch_row(u))
    return det(rows)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Uruchom bez opcji -O.')
    print('a           X X X          X Z X')
    for a in [Q(0), Q(1,8), Q(1,3), Q(1,2), Q(1), Q(2)]:
        one, two = trial(a, False), trial(a, True)
        r, s = (1-a*a)/(1+a*a), 2*a/(1+a*a)
        c, h = r*r-s*s, 2*r*s
        assert one == 0
        assert two == 2*h**3*c*(1-c)
        if a == Q(1,2):
            assert two == Q(-6193152,9765625)
        print(f'{str(a):<12}{str(one):<15}{two}')
