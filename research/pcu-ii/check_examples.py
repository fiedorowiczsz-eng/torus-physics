"""Reproduce the geometry and memory examples with Python 3 and no dependencies."""
from fractions import Fraction as R
from math import sqrt, pi, sin, cos, prod
from itertools import permutations, combinations

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def det4(rows):
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2)) *
               prod(r[p[i]] for i,r in enumerate(rows)) for p in permutations(range(4)))

def J(u):
    return (1j*u[0].conjugate(), -1j*u[1].conjugate())

def step(u,w,flip=True):
    a,b=J(u) if flip else u
    return (cos(w)*a+1j*sin(w)*b, 1j*sin(w)*a+cos(w)*b)

def bloch(u):
    a,b=u
    return (2*(a*b.conjugate()).real,2*(a.conjugate()*b).imag,abs(a)**2-abs(b)**2)

def points(q,flip=True):
    z=sqrt(2/3)
    u=(sqrt((1+z)/2), sqrt((1-z)/2))
    seq=[u]
    for _ in range(2*q):
        seq.append(step(seq[-1],pi/q,flip))
    return seq

def check():
    tol=1e-10
    for q in range(1,38):
        states=points(q)
        A=[bloch(u) for u in states]
        B=[bloch(u) for u in points(q,False)]
        for n,(p,v) in enumerate(zip(A,B)):
            assert abs(p[0]-(-1)**n/sqrt(3))<tol
            assert abs(p[1]-v[1])+abs(p[2]-v[2])<tol
            assert abs(dot(p,p)-1)<tol
            if n>0:
                assert sum(abs(a-b) for a,b in zip(step(states[n],-pi/q),states[n-1]))<tol
        assert sum(abs(a-b) for a,b in zip(states[0],states[-1]))<tol
        for i,j in combinations(range(len(A)),2):
            u,v=states[i],states[j]
            I=4*abs(u[0]*v[1]-u[1]*v[0])**2
            assert abs(I-sum((x-y)**2 for x,y in zip(A[i],A[j])))<tol
        if q<2:continue
        VA=det4([(1,*p) for p in A[:4]])
        VB=det4([(1,*p) for p in B[:4]])
        assert abs(VA-8*sin(2*pi/q)**3/sqrt(3)*2/3)<tol and abs(VB)<tol
        if q==3: assert abs(VA-2)<tol
        if q==4:
            assert abs(27*VA**2-256)<tol
            assert all(abs(dot(u,v)+1/3)<tol for u,v in combinations(A[:4],2))
        if q in (2,3,4,5):print(f'q={q}, signed determinant {VA:.10f}, X at return {A[q][0]:.10f}')
    # The six-step trigger is autonomous. Check a band of initial phases.
    checked=0
    for theta in [0.09,0.25,0.37,0.61,0.76]:
        for phase in [-0.48,-0.23,0,0.23,0.48]:
            u=step((cos(theta),sin(theta)),phase/2,False)
            reg=0
            for n in range(180):
                x,y,z=bloch(u)
                if n%3==0: assert 2*reg+int(x<0)==n//3
                if x<0 and z>0:reg+=1
                u=step(u,pi/3)
                checked+=1
    print('Autonomous trigger:',checked,'steps in 25 trajectories.')
    # Exact rational check using the induced rotation and rational Cayley parameters.
    for i in range(-10,11):
        a=R(i,7)
        r=(1-a*a)/(1+a*a)
        h=2*a/(1+a*a)
        c,s=r*r-h*h,2*r*h
        x,y,z=R(24,25),R(0),-R(7,25)
        rows=[(1,x,y,z)]
        expected=8*s**3*x*(y*y+z*z)
        for _ in range(3):
            x,y,z=-x,c*y+s*z,c*z-s*y
            rows.append((1,x,y,z))
        assert det4(rows)==expected
    for K in range(101):
        memory=0
        pairs=[]
        for k in range(K):
            bit=k%2
            assert 2*memory+bit==k
            pairs.append((bit,memory))
            memory+=bit
        assert len(set(m for b,m in pairs))==(K+1)//2 and len(set(pairs))==K
    print('PASS. 37 spinor runs, 21 rational determinant checks, 101 memory horizons.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    check()
