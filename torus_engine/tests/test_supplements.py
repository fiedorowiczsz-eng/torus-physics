"""Independent integer and field checks for the new supplements."""
import numpy as np
from torus_engine import KowariantnySilnikFazowy


def test_pasten_fibre_all_congruence_classes():
    # The formal result handles all integers. Here we separately check signs,
    # zero, complete periods and the equality of attainable determinants.
    for m in (-7, -1, 0, 1, 13):
        for t in range(-40, 41):
            u, v, z = -80*m + 32*t, -28*m + 49*t, -108*m + 81*t
            assert u + v == z and 32*v - 49*u == 3024*m
            assert u % 16 == v % 7 == z % 27 == 0
            assert (u % 80 == v % 14 == z % 108 == 0) == (t % 20 == 0)


def test_pasten_zero_determinant_need_not_extend():
    # The lifts (0,0,0) and (32,49,81) both attain W=0, only the first extends.
    u, v, z = 32, 49, 81
    assert u + v == z and 32*v - 49*u == 0
    assert u % 16 == v % 7 == z % 27 == 0 and u % 80 != 0


def test_field_transport_and_velocity_under_local_rephasing():
    # Test the force by a separate indexed sum including the wraparound link.
    n = 7
    j = np.arange(n)
    g = np.exp(0.13j * j**2)
    links = np.exp(-0.19j * (j + 1))
    u = np.column_stack([1j**j, (j+1j) / n])
    v = np.column_stack([0.3j*j, np.cos(j)])
    engine = KowariantnySilnikFazowy(n, 0.6, 1.3, 0.45, links)
    grad = np.array([links[x].conjugate()*u[(x+1) % n] + links[x-1]*u[x-1]
                     - 2*u[x] for x in range(n)])
    direct = 0.6*grad - np.array([(1.3**2 + 0.45*np.vdot(q,q).real)*q for q in u])
    np.testing.assert_allclose(engine.sila(u), direct, atol=1e-14, rtol=0)
    other = KowariantnySilnikFazowy(n, 0.6, 1.3, 0.45, np.roll(g,-1)*links*g.conjugate())
    h = 1/100
    a, b = engine.ewoluuj(u, v, h, 75)
    c, d = other.ewoluuj(g[:,None]*u, g[:,None]*v, h, 75)
    for left, right in ((c, a), (d, b)):
        np.testing.assert_allclose(left, g[:,None]*right, atol=1e-13, rtol=0)
    assert abs(engine.ladunek_noether(a,b)-engine.ladunek_noether(u,v)) < 1e-12
    np.testing.assert_array_equal(engine.links, links)
