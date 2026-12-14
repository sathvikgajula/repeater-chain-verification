"""Theorem 5. Construct exact witnesses. Independently optimize over unsymmetrized words."""
from fractions import Fraction as R
from math import comb
from itertools import combinations, product
from functools import reduce
from operator import xor
import numpy as np
from scipy.sparse import coo_matrix, vstack, hstack, eye, csr_matrix
from scipy.optimize import linprog
from pairwise import witness, target, success, color, add

if not __debug__:
    raise RuntimeError("Use Python without -O")

def endpoints(n,e,eps,eta):
    C=comb(n,2)
    h=min(eps/2,eta)
    low=1-n*(e+h)+(n-1)*max(0,e*e+h-eps/2)
    high=1-n*e+4*C*e*e/3+C*eps+n*(n-2)*h
    return max(0,low), min(1,high)

def construct(n,e,eps,eta,top):
    old=target(n,e)[top]
    if old==top:
        return witness(n,e,top)
    h=min(eta,eps/2)
    C=comb(n,2)
    if top:
        d=eps/2+h
        m={ (2,0,0):C*(e*e/3+d), (1,1,1):2*C*e*e/9 }
        m[1,0,0]=n*(e+h)-2*m[2,0,0]-3*m[1,1,1]
    else:
        q=max(0,e*e+h-eps/2)
        m={c:p*q for c,p in color(n,False).items()}
        m[1,0,0]=n*(e+h-q)
    m[0,0,0]=1-sum(m.values())
    i=(1,0,0) if top else (0,0,0)
    if m[i]<0:
        ref=witness(n,e,top)
        return add(ref,m,ref[i]/(ref[i]-m[i]))
    return m

def check(n,e,eps,eta,top):
    m=construct(n,e,eps,eta,top)
    assert min(m.values())>=0 and sum(m.values())==1
    assert sum(success(c)*p for c,p in m.items())==endpoints(n,e,eps,eta)[top]
    # Random positions and a common random relabeling. Reconstruct all 16 entries.
    one=two=same=R(0)
    for c,p in m.items():
        k=sum(c)
        one+=p*k/n
        two+=p*k*(k-1)/(n*(n-1))
        same+=p*sum(i*(i-1) for i in c)/(n*(n-1))
    v=[1-one]+[one/3]*3
    w=[1-e]+[e/3]*3
    pair=[[1-2*one+two if not(i or j) else (one-two)/3 if not(i and j)
           else same/3 if i==j else (two-same)/6 for j in range(4)] for i in range(4)]
    assert all(sum(t)==x for t,x in zip(pair,v)) and min(map(min,pair))>=0
    assert sum(abs(x-y) for x,y in zip(v,w))<=2*eta
    assert sum(abs(pair[i][j]-w[i]*w[j]) for i,j in product(range(4),repeat=2))<=2*eps

def problem(n):
    words=np.array(list(product(range(4),repeat=n)))
    dim=len(words)
    groups=[words[:,i] for i in range(n)]
    groups.extend(4*words[:,i]+words[:,j] for i,j in combinations(range(n),2))
    sizes=[4]*n+[16]*comb(n,2)
    offsets=np.cumsum([0]+sizes)
    P=vstack([coo_matrix((np.ones(dim),(g,np.arange(dim))),shape=(s,dim))
              for g,s in zip(groups,sizes)])
    I=eye(offsets[-1])
    sums=coo_matrix((np.ones(offsets[-1]),(np.repeat(np.arange(len(sizes)),sizes),
                      np.arange(offsets[-1]))),shape=(len(sizes),offsets[-1]))
    A=vstack([hstack([P,-I]),hstack([-P,-I]),hstack([csr_matrix((len(groups),dim)),sums])]).tocsr()
    eq=csr_matrix(np.r_[np.ones(dim),np.zeros(offsets[-1])][None,:])
    score=np.r_[[int(reduce(xor,x)==0) for x in words],np.zeros(offsets[-1])]
    def solve(e,eps,eta):
        p=np.array([1-float(e)]+[float(e)/3]*3)
        ref=np.r_[np.tile(p,n),np.tile(np.outer(p,p).ravel(),comb(n,2))]
        b=np.r_[ref,-ref,[2*float(eta)]*n,[2*float(eps)]*comb(n,2)]
        for s,bound in zip((1,-1),endpoints(n,e,eps,eta)):
            sol=linprog(s*score,A,b,eq,[1.],method='highs',options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
            assert sol.success,sol.message
            assert abs(s*sol.fun-float(bound))<1e-8,(n,e,eps,eta,bound,s*sol.fun)
    return solve

if __name__=='__main__':
    exact=lp=0
    for n in [*range(3,24),32,64,100,1000]:
        for e in sorted(set([R(i,20) for i in range(11)]+[R(1,n-1),min(R(1,2),R(3,2*(n-1))),R(1,2*n)])):
            L,U=target(n,e)
            for eps in set(map(R,[0,R(1,1000),R(1,100),R(1,10),R(1,2),1,2*e*e,2*L/n,2*(1-U)/(n*(2*n-3))])):
                for eta in {R(0),eps/5,eps/2,R(1)}:
                    for top in (0,1):
                        check(n,e,eps,eta,top)
                        exact+=1
    print(exact,'exact noisy endpoint constructions including coincident and clipped endpoints')
    for n in (3,4,5):
        solve=problem(n)
        for e in [R(0),R(1,20),R(1,10),R(1,5),R(1,2)]:
            for eps,eta in [(R(1,100),R(0)),(R(1,100),R(1,500)),(R(1,100),R(1)),(R(1,5),R(0)),(R(3,20),R(1,50)),(R(1),R(1))]:
                solve(e,eps,eta)
                lp+=2
    print(lp,'full-word LP endpoints with individual single-link and pair TV constraints within 1e-8')
