"""Numerical checks of PCU II using the engine and independent geometric identities."""
from itertools import combinations
from math import cos, sin, sqrt, pi, tan
import numpy as np
from torus_engine.pcu_ii import (
    reflected_step as F, dial as C, tick, untick, pulse, read_return, quadrature,
)
from torus_engine.primordial_creation_unit import (
    krok_jednostki_kreacji, klin_omega, czterowektor_spinora,
)

def Q(u, w):
    return krok_jednostki_kreacji(*u, tan(w / 2))

def B(u):
    return np.array(czterowektor_spinora(u)[1:])

def interval(u, v):
    return 4 * abs(klin_omega(u, v)) ** 2

def initial():
    z = sqrt(2/3)
    return sqrt((1+z)/2), sqrt((1-z)/2)

def records(rule, u, w, count):
    for _ in range(count):
        yield u
        u = rule(u, w)

def check(a, b):
    np.testing.assert_allclose(a, b, atol=1e-10, rtol=0)

def test_e140_magnitude_and_wedge_are_different():
    u, v = (1,0), (0,1)
    g = lambda t: (1j*t[0],1j*t[1])
    check(czterowektor_spinora(g(u))[0], czterowektor_spinora(u)[0])
    check(interval(g(u),g(v)), interval(u,v))
    assert klin_omega(g(u),g(v)) == -1 and klin_omega(u,v) == 1

def test_e140_exact_wedge_excludes_F():
    u, v = (1,0), (0,1j)
    for w in [0,pi/3,pi/4,-0.83]:
        check(klin_omega(Q(u,w),Q(v,w)), 1j)
        check(klin_omega(F(u,w),F(v,w)), -1j)
        check(interval(F(u,w),F(v,w)), interval(u,v))

def test_zero_interval_for_dependent_inputs():
    for u in [(0,0),initial(),(1j,2-3j)]:
        check(interval(u, tuple((1+2j)*z for z in u)),0)

def test_the_same_dial_and_different_adjacent_intervals():
    for u in [(1j,1-2j),initial(),(0,0),(1,1)]:
        x = B(u)[0]
        for w in (0,-1.23,pi/4,pi/3):
            q,f = Q(u,w),F(u,w)
            check(C(q),C(f))
            check(C(q),complex(cos(2*w),sin(2*w))*C(u))
            check([B(q)[0],B(f)[0]],[x,-x])
            check(interval(u,f)-interval(u,q),4*x*x)
            check(F(f,-w),u)
            check(F(f,w),Q(q,w))

def test_square_and_regular_tetrahedron_have_different_rank():
    for rule in (Q,F):
        p = list(records(rule, initial(), pi/4, 4))
        edges = [interval(p[i],p[j]) for i,j in combinations(range(4),2)]
        differences = np.array([B(u)-B(p[0]) for u in p[1:]])
        gram = differences @ differences.T
        check(np.linalg.det(gram), 256/27 if rule is F else 0)
        if rule is F:
            check(edges,[8/3]*6)
        else:
            check(sorted(edges),[4/3]*4+[8/3]*2)

def test_rank_degenerates_when_a_factor_vanishes():
    for u,w in [((1,0),pi/3),((1,1),pi/3),(initial(),pi/2),(initial(),0)]:
        p = np.array([B(t) for t in records(F,u,w,4)])
        check(np.linalg.det(p[1:]-p[0]),0)

def test_count_at_odd_returns_and_full_return():
    for q in (2,3,4,5):
        seq=list(records(F,initial(),pi/q,2*q+1))
        check(C(seq[q]),C(seq[0]))
        check(B(seq[q])[0],(-1)**q*B(seq[0])[0])
        check(seq[2*q],seq[0])

def test_three_step_counter_reads_only_the_incoming_state():
    for phi in [-0.48,0,0.48]:
        u,j = Q(initial(),phi/2),0
        for n in range(600):
            if n%3==0:
                assert read_return(u,j)==n//3
            new=tick(u,j)
            u0,j0=untick(*new)
            check(u0,u)
            assert j0==j
            u,j=new

def test_finite_register_reaches_the_bound_on_each_horizon():
    for K in range(1,102):
        capacity=(K+1)//2
        u,j=initial(),0
        states=[]
        for k in range(K):
            bit=int(B(u)[0]<0)
            assert k==2*j+bit
            states.append((j,bit))
            for _ in range(3):
                u,j=tick(u,j)
                j %= capacity
        assert len(set(states))==K
        assert len(set(j for j,bit in states if bit==0))==capacity

def test_angle_chart_and_pulse_sections():
    u = (1+1j, 2-1j)
    for w in (-1.5, 0, pi/3, pi/2):
        check(quadrature(u, w), Q(u, w))
    check(quadrature(u, pi), tuple(-z for z in u))
    assert pulse((2, -1)) == 1
    assert pulse((1, -1)) == pulse((1, 0)) == pulse((0, 0)) == 0
    assert C((1, 1)) == 0
