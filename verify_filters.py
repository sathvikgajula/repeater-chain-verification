"""Exact finite checks of the nonconstant-filter theorem, independent of the rational example.
Input Bell labels and station characters use different bit positions below:
integer 2a+b for the state, integer 2u+v for (ZZ)^u(XX)^v.
All matrix calculations use integers (unnormalized Bell bras).
"""
from itertools import product
from functools import reduce
import numpy as np

if not __debug__:
    raise RuntimeError("Use Python without -O")

I = np.eye(2,dtype=np.int64)
Z = np.diag([1,-1])
X = np.array([[0,1],[1,0]],dtype=np.int64)

def kron(*args):
    return reduce(np.kron,args)

def char(h, m):
    return 1-2*((h & m).bit_count()%2)

pauli = [I,X,Z,Z@X]
frame = [I,Z,X,X@Z]
bells = [kron(I,p) @ np.array([1,0,0,1]) for p in frame]
for h, p in enumerate(pauli):
    for m, b in enumerate(bells):
        assert np.array_equal(kron(p,p) @ b,char(h,m)*b)

def physical_checks():
    Vbasis = kron(*([np.column_stack(bells)]*3))
    records = []
    for a,b in product(range(4),repeat=2):
        records.append(kron(I,frame[a^b]) @ kron(I,bells[a].reshape(1,4),
                                                  bells[b].reshape(1,4),I))
    signs = []
    for j,k in list(product(range(4),repeat=2))[1:]:
        t = X if j==2 else Z
        P = kron(t,t)
        H = kron(I,pauli[j],pauli[j],pauli[k],pauli[k],I)
        V = kron(*([t]*6)) @ H
        assert np.array_equal(V,V.T) and np.array_equal(V@V,np.eye(64))
        assert not (Vbasis.T@V@Vbasis).diagonal().any()
        for i in range(3):
            assert not V.reshape((4,)*6).trace(axis1=i,axis2=i+3).any()
        row = []
        for y,A in enumerate(records):
            # Each of the two unnormalized Bell bras contributes sqrt(2).
            out = A @ V @ A.T
            s = int(out[0] @ P[0])//4
            assert s == char(4*j+k,y)
            assert np.array_equal(out,4*s*P) and out.trace() == 0
            row.append(s)
        signs.append(row)
    return np.array(signs,dtype=np.int64)

def exhaust_masks(signs):
    assert np.array_equal(signs @ signs.T,16*np.eye(15))
    assert not signs.sum(axis=1).any()
    # All nonempty proper subsets, with no lookup of the predicted character.
    masks = (np.arange(1,65535)[:,None] >> np.arange(16)) & 1
    coeff = masks@signs.T
    sizes = masks.sum(axis=1)
    assert np.array_equal((coeff**2).sum(axis=1), sizes*(16-sizes))
    peak = np.abs(coeff).max(axis=1)
    assert np.all((peak>0)&(peak<=sizes))
    # For n=3, 4^(n-1) times epsilon is below 16/216.
    assert np.all(6*16*peak < 216*sizes)
    print(len(masks),"nontrivial deterministic masks have a nonzero response")

def support_checks():
    total = 0
    for n in range(3,9):
        for h in product(range(4),repeat=n-1):
            if not any(h):
                continue
            t = 1 if h[0]==2 else 2
            # Multiply the strings modulo single-site Pauli phases.
            local = [t]+[t^v for v in h for _ in range(2)]+[t]
            links = list(zip(local[::2],local[1::2]))
            assert sum(a!=0 or b!=0 for a,b in links)>=3
            assert any(a!=b for a,b in links)
            total += 1
    print(total,"nontrivial characters at lengths 3 through 8 passed support checks")

if __name__ == "__main__":
    signs = physical_checks()
    print("15 characters x 16 corrected records checked with exact six-qubit matrices")
    exhaust_masks(signs)
    support_checks()
