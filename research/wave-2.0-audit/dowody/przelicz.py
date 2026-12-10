"""Niezależne rachunki i próbki kontrolne. Argument to katalog rozpakowanego wydania."""
import cmath
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from torus_engine import redukcja_do_gpe, tablica_mendelejewa
from torus_engine.layer_b_relativistic import KowariantnySilnikFazowy

def prime_factors(n):
    p = 2
    factors = []
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p += 1
    return factors + ([n] if n > 1 else [])

def derivative(n):
    return sum((n // p) * valuation(n, p) for p in prime_factors(n))

def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

a, b, c = 2, 3**10 * 109, 23**5
rad = math.prod(prime_factors(a*b*c))
delta = derivative(c)-derivative(a)-derivative(b)
w_ab = a*derivative(b)-b*derivative(a)
print("Reyssat",a,b,c, a+b == c, math.gcd(a,b),rad,c/rad,"Delta",delta,"W_ac",w_ab+a*delta,"expected",-13*23**4)
for primes in [(3,5),(3,5,7),(3,5,7,11)]:
    N = math.prod(primes)
    roots = [x for x in range(N) if x*x%N==1]
    y = min(x for x in roots if 1<x<N-1)
    print("CRT",N,"root count",len(roots),"min root",y,"divisor", math.gcd(y-1,N))
for p in (3,5,7,11,13,17,19,23):
    count=1+sum((y*y-x**3+x)%p==0 for x in range(p) for y in range(p))
    trace=p+1-count
    alpha=(trace+cmath.sqrt(trace**2-4*p))/2
    print("E/Fp",p,count,trace,abs(alpha)/math.sqrt(p))
lam=Fraction(1,5)
j=256*(1-lam+lam**2)**3/(lam**2*(1-lam)**2)
print("Legendre j",j,float(j),"display",float(Fraction(288,5)))
print("shadow", 2*math.e/(3*math.sqrt(3))-1)
# Quadratura na punktach środkowych, niezależna od implementacji AGM w projekcie.
theta=(np.arange(100000)+0.5)*(np.pi/200000)
def elliptic(m):
    return np.mean(1/np.sqrt(1-m*np.sin(theta)**2))*np.pi/2
y=elliptic(.8)/elliptic(.2)
q=math.exp(-math.pi*y)
alpha_inv=y/(q/math.sqrt(2)+q*q/3)
alpha_g=6.67430e-11*(9.1093837139e-31)**2/(1.054571817e-34*299792458)
print("nome", q, "inverse alpha",alpha_inv,"relative residual",alpha_inv/137.035999177-1)
print("gravity", .6*q**24, alpha_g, "relative residual", .6*q**24/alpha_g-1)
print("mass ratio",6*math.pi**5,6*math.pi**5/1836.152673426-1)
for k in (24,29):
    print("Madelung",tablica_mendelejewa()["pierwiastki"][k-1])
for N,mu,dt,T in [(64,25.,.0005,1.2),(16,5.,.001,4.)]:
    modes = np.array([1,2])
    lap = 4*np.sin(np.pi*modes/N)**2
    om = np.sqrt(mu**2+lap)
    oc = lap/(2*mu)
    bug = 4*np.sin(np.pi*modes)**2/(2*mu)
    amp = np.array([.7,.3j])
    def error(diff):
        return np.linalg.norm(amp*diff)/np.linalg.norm(amp)
    phase_exact=np.exp(-1j*(om-mu)*T)
    phase_c=np.exp(-1j*oc*T)
    basis=np.exp(2j*np.pi*np.arange(N)[:,None]*modes[None,:]/N)/math.sqrt(N)
    psi=np.zeros((N,2),dtype=complex)
    pi=np.zeros_like(psi)
    psi[:,0]=basis@amp
    pi[:,0]=basis@(-1j*om*amp)
    model=KowariantnySilnikFazowy(N=N,kappa=1,mu=mu,lam=0.)
    evolved,_=model.ewoluuj(psi,pi,dt,round(T/dt))
    ref=basis@(amp*phase_c)
    corrected=np.linalg.norm(np.exp(1j*mu*T)*evolved[:,0]-ref)/np.linalg.norm(ref)
    print("GPE",N,mu,T,"expected omega_C",oc.tolist(),"release omega_C",bug.tolist(),
          "physical approximation error",error(phase_exact-phase_c),"correct stencil+Verlet error",corrected,
          "release reports",redukcja_do_gpe(N,1.,mu,dt,T)["blad_wzgledny_L2"])
