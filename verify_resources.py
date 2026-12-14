"""Sanity checks for Sections 6-7, including nonproduct states across pairs.
All randomness is seeded. These are finite numerical checks, not global optimizations.
"""
from itertools import product
from math import log2, sqrt
import numpy as np
from verify_filters import bells, X, Z, kron

if not __debug__:
    raise RuntimeError("Use Python without -O")
rng=np.random.default_rng(173126)
Y=1j*X@Z
paulis=[X,Y,Z]
phi=np.outer(bells[0],bells[0])/2
def state(d):
    A=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    A=A@A.conj().T
    return A/np.trace(A)
def ebit(x):
    if x<=.5:return 0
    if x>=1:return 1
    return 1+x*log2(x)+(1-x)*log2(1-x)
def kl(p,q):
    mask=p>0
    return sum(p[mask]*np.log2(p[mask]/q[mask]))
def spin(rho):
    F=np.trace(phi@rho).real
    t=np.array([[np.trace(kron(a,b)@rho).real for a in paulis] for b in paulis])
    u=np.linalg.svd(t,compute_uv=False)
    b=2*np.linalg.norm(u[:2])
    s=np.diag(t)*[1,-1,1]
    assert abs(s.sum()-4*F+1)<1e-12
    assert b+1e-12>=sqrt(2)*max(abs(s[i]+s[j]) for i,j in [(0,1),(1,2),(2,0)])
    assert b+1e-12>=2*sqrt(2)*abs(4*F-1)/3
    return b
for k in range(101):
    f=k/100
    W=f*phi+(1-f)*(np.eye(4)-phi)/3
    assert abs(spin(W)-2*sqrt(2)*abs(4*f-1)/3)<1e-12
    spin(f*phi+(1-f)*state(4))
print('CHSH checks on 101 isotropic and 101 perturbed states')
print('CHSH overlap threshold %.10f, three-link input %.10f'%((1+3/sqrt(2))/4,(1+sqrt(3+3*sqrt(2)))/4))
print('Relative entropy at 0.72 = %.10f bits'%ebit(.72))
for m in range(1,5):
    events=np.array(list(product([0,1],repeat=m)))
    # Computational basis for all Alice systems followed by all Bob systems.
    d=2**m
    P0=np.eye(4)-phi
    B=np.array([kron(*[(P0,phi)[i] for i in x]).reshape([2]*(4*m)).transpose(
        [j for s in (0,2*m) for r in (0,1) for j in range(s+r,s+2*m,2)]).reshape(d*d,d*d)
        for x in events])
    for k in range(12):
        prod=kron(state(d),state(d))
        Q=np.einsum('ijk,kj->i',B,prod).real
        assert min(Q)>0 and abs(sum(Q)-1)<1e-12
        for x in events:
            assert Q[(events>=x).all(axis=1)].sum()<=(.5**sum(x))+1e-12
        P=rng.dirichlet(np.ones(len(events)))*.53
        P[-1]+=.47
        vals=P@events
        s=np.maximum(0,np.log2(vals/(1-vals)))
        mgf=sum(Q*2**(events@s))
        assert mgf<=np.prod((1+2**s)/2)+1e-12
        assert kl(P,Q)+1.e-12>=sum(ebit(f) for f in vals)
        # Product minimizer compared with product boundary reference.
        f=rng.random(m)
        q=np.minimum(.5,f)
        def dist(v):return np.prod(np.where(events,v,1-v),axis=1)
        assert abs(kl(dist(f),dist(q))-sum(ebit(t) for t in f))<1.e-12
print('48 subset and tilted entropy checks with up to four pairs, plus product equalities')
for k in range(500):
    p0=rng.dirichlet(np.ones(16))
    f=rng.random(16)
    q=rng.random(16)
    a,b=min(q),max(q)
    p=q@p0
    v=q@(p0*f)
    F=p0@f
    assert max(a*F,p-b*(1-F))<=v+1e-12 and v<=min(b*F,p-a*(1-F))+1e-12
print('500 acceptance bounds for nonuniform records')
