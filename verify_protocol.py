"""Independent tests of the physical perturbation and the measurement protocol.
No theorem parameters are fitted. Run with assertions enabled.
"""
from itertools import product
from functools import reduce
from operator import xor
import numpy as np
from verify_filters import I, X, Z, frame, pauli, kron, bells, char

if not __debug__:
    raise RuntimeError("Enable assertions")


def close(a,b):
    assert np.max(np.abs(a-b)) < 2e-12


def check(n,h):
    f = (1 + 3**(1-1/n))/4
    r = (1-f)/3
    eps = r**n / 2
    p = X if h[0]==2 else Z
    V = kron(*([p]*(2*n))) @ kron(I,*(kron(pauli[t],pauli[t]) for t in h),I)
    B = [np.outer(v,v)/2 for v in bells]
    D = kron(*([f*B[0]+r*sum(B[1:])]*n))
    records = list(product(range(4),repeat=n-1))
    M = len(records)
    projections = [kron(I,frame[reduce(xor,y)]) @
                   kron(I,*(bells[i].reshape(1,4)/np.sqrt(2) for i in y),I)
                   for y in records]
    sel = np.array([np.prod([char(i,j) for i,j in zip(h,y)]) for y in records])
    assert np.sum(sel)==0
    # Independently mix all bilateral Paulis, one input link at a time.
    # To avoid dense matrix multiplications, exploit signed permutations.
    def dephase(rho):
        for i in range(n):
            mix = np.zeros_like(rho)
            for q in pauli:
                G = kron(*([I]*(2*i)+[q,q]+[I]*(2*(n-i-1))))
                perm = np.argmax(abs(G),axis=1)
                signs = G.sum(axis=1)
                mix += rho[np.ix_(perm,perm)]*np.outer(signs,signs)/4
            rho = mix
        return rho

    for sign in (1,-1):
        rho = D+sign*eps*V
        assert np.linalg.eigvalsh(rho).min()>0
        close(dephase(rho),D)
        parts = np.array([K@rho@K.T for K in projections])
        close(parts.trace(axis1=1,axis2=2),1/M)
        close(parts.sum(axis=0),B[0]/2+sum(B[1:])/6)
        # Mixed rule keeps all plus records and one quarter of the rest.
        for weights, factor in [(sel>0,1),(np.where(sel>0,1,.25),.6)]:
            out = (weights@parts.reshape(M,16)).reshape(4,4)
            out /= np.trace(out)
            close(np.trace(B[0]@out), .5+sign*eps*M*factor)
            pt = out.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
            assert sign*np.linalg.eigvalsh(pt).min() < -1.e-8


if __name__ == "__main__":
    for n in (3,4):
        cases = list(product(range(4),repeat=n-1))[1:]
        for h in cases:
            check(n,h)
        print("n =",n,"characters",len(cases),"inputs",2*len(cases),
              "conditional PPT tests",4*len(cases),"passed")
