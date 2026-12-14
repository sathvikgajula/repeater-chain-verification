"""Separate and joint cube optima in the proper-subset proof."""
if not __debug__: raise RuntimeError("Enable assertions")
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from itertools import product
from numpy import ones,array
from fractions import Fraction as Q
for n in range(2,9):
    X=list(product(range(3),repeat=n))
    lines={}
    for j,x in enumerate(X):
        for i in range(n):
            key=i,x[:i]+x[i+1:]
            lines.setdefault(key,[]).append(j)
    I,J=zip(*[(i,j) for i,g in enumerate(lines.values()) for j in g])
    A=coo_matrix((ones(len(J)),(I,J)),shape=(len(lines),len(X)))
    def optimize(c):
        r=linprog(-array(c,dtype=float),A_ub=A,b_ub=ones(len(lines)),method='highs')
        assert r.success
        return -r.fun
    single=optimize([0 not in x for x in X])
    joint=optimize([3-len(set(x)) for x in X])
    assert abs(single-2**(n-1))<1e-8 and abs(joint-3*(2**(n-1)-n%2))<1e-8
    print(n,single,joint,3*single-joint,flush=True)
assert Q(3*2**3,4)*Q(1,30)**2==Q(1,150)
