"""Reproducible checks for a homogeneous qubit repeater chain.
Python 3.12, NumPy, SciPy. All exact checks use integers or fractions.
Launch with python verify.py, not python -O.
"""
import csv
import itertools as it
from fractions import Fraction as Q
from functools import reduce
from operator import xor
from math import prod, comb, factorial
import numpy as np
from scipy.sparse import coo_matrix, eye, hstack, vstack
from scipy.optimize import linprog

if not __debug__: raise RuntimeError("Assertions must be enabled")
def formula(n,f):
    assert n>=2 and Q(1,2)<=f<=1
    r=(1-f)/3
    ref=(1+3*(f-r)**n)/4
    if r==0: return f,f,f
    D=2**(n-1)-n%2
    a=ref-3*(-4*r)**n/4
    b=ref+3*(-2*r)**n*(D/r-2**n)/4
    return min(a,b),ref,max(a,b)

def weight(word,n):
    if n%2==0: return Q(int(all(word.count(j)%2==0 for j in (1,2,3))))
    return Q(int(len(set(word))==2),2)

def witnesses(n,f):
    # Complete zero lines rather than evaluating the Fourier objective.
    r=(1-f)/3
    p=[f,r,r,r]
    P={x:prod(p[j] for j in x) for x in it.product(range(4),repeat=n)}
    scores=[]
    for top in (False,True):
        d={x: r**(n-1)*(weight(x,n) if top else 0)-r**n
           for x in it.product((1,2,3),repeat=n)}
        for i in range(n):
            for x in list(d):
                if x[i]!=1: continue
                def key(a): return x[:i]+(a,)+x[i+1:]
                d[key(0)]=-sum(d[key(j)] for j in (1,2,3))
        assert len(d)==4**n and sum(d.values())==0
        assert all(P[x]+d[x]>=0 for x in P)
        for i in range(n):
            for x in it.product(range(4),repeat=n-1):
                assert sum(d[x[:i]+(j,)+x[i:]] for j in range(4))==0
        scores.append(sum(P[x]+d[x] for x in P if reduce(xor,x)==0))
    lo,mid,hi=formula(n,f)
    assert sorted(scores)==[lo,hi] and 0<=lo<=mid<=hi<=1
    assert sum(p0 for x,p0 in P.items() if reduce(xor,x)==0)==mid
    return scores

def optimize(c,A,b,U=None,v=None):
    ans=[]
    for sign in (1,-1):
        sol=linprog(sign*c,A_ub=U,b_ub=v,A_eq=A,b_eq=b,method='highs',
                    options={'primal_feasibility_tolerance':1e-10,
                             'dual_feasibility_tolerance':1e-10})
        if not sol.success: raise ArithmeticError(sol.message)
        assert max(abs(A@sol.x-b))<1.e-8
        if U is not None: assert max(U@sol.x-v)<1.e-8
        ans.append(sign*sol.fun)
    return ans

def raw(n,f,eps=0):
    # No symmetry reduction. Every (n-1)-link marginal is constrained.
    p=[f]+[(1-f)/3]*3
    words=list(it.product(range(4),repeat=n))
    idx={x:i for i,x in enumerate(words)}
    c=np.array([float(reduce(xor,x)==0) for x in words])
    rows=[];cols=[];b=[]
    for i in range(n):
        for y in it.product(range(4),repeat=n-1):
            for j in range(4):
                rows.append(len(b));cols.append(idx[y[:i]+(j,)+y[i:]])
            b.append(prod(p[z] for z in y))
    A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(b),len(c))).tocsr()
    if eps==0:return optimize(c,A,np.array(b))
    return noisy(c,A,np.array(b),n,eps)

def noisy(c,A,b,num,eps):
    m,d=A.shape
    B=coo_matrix((np.ones(m),(np.arange(m)//(m//num),np.arange(m))),shape=(num,m))
    U=vstack([hstack([A,-eye(m)]),hstack([-A,-eye(m)]),
              hstack([coo_matrix((num,d)),B])]).tocsr()
    v=np.r_[b,-b,np.full(num,2*eps)]
    return optimize(np.r_[c,np.zeros(m)],np.r_[np.ones(d),np.zeros(m)][None,:],np.ones(1),U,v)

def hist(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1) for b in range(n-a+1)
            for c in range(n-a-b+1)]
def sym(n,f,eps=0):
    # Full histogram over four Bell labels. The reference is multinomial.
    X=hist(n); Y=hist(n-1); ind={y:i for i,y in enumerate(Y)}
    c=np.array([float(reduce(xor,(k for k in range(4) if x[k]%2),0)==0) for x in X])
    ii=[];jj=[];vv=[]
    for j,x in enumerate(X):
        for k,num in enumerate(x):
            if not num:continue
            z=list(x);z[k]-=1
            ii.append(ind[tuple(z)]);jj.append(j);vv.append(num/n)
    A=coo_matrix((vv,(ii,jj)),shape=(len(Y),len(X))).tocsr()
    p=[f]+[(1-f)/3]*3
    b=np.array([factorial(n-1)*prod(p[j]**y[j]/factorial(y[j]) for j in range(4)) for y in Y])
    return noisy(c,A,b,1,eps) if eps else optimize(c,A,b)

def bell_operator(n):
    # Interleaved qubits L1,R1,L2,...Rn. Build the entire POVM effect
    # from simultaneous Bell projectors, including all classical outcomes.
    def bell(j):
        v=np.zeros((2,2))
        for k in (0,1):v[k,k^(j&1)]=(-1)**(k*(j>>1))/np.sqrt(2)
        return v.ravel()
    def kron(xs):return reduce(np.kron,xs)
    op=np.zeros((4**n,4**n))
    for y in it.product(range(4),repeat=n-1):
        v=kron([bell(reduce(xor,y))]+[bell(j) for j in y])
        # endpoint qubits followed by the internal measured pairs
        v=v.reshape([2]*(2*n)).transpose([0,*range(2,2*n),1]).ravel()
        op+=np.outer(v,v)
    U=kron([np.column_stack([bell(j) for j in range(4)])]*n)
    diag=[int(reduce(xor,x)==0) for x in it.product(range(4),repeat=n)]
    residual=np.max(abs(U.T@op@U-np.diag(diag)))
    assert residual<1.e-12
    return residual

def main():
    print("Independent Bell-basis operator checks")
    for n in (2,3,4):print(n, 'maximum absolute entry residual',bell_operator(n))
    exact=0; max_err=0; cases=0
    with open('exact.csv','w',newline='') as g:
        a=csv.writer(g);a.writerow(['links','f','lower','independent','upper','min_float','ref_float','max_float'])
        for n in range(2,8):
            for f in (Q(1,2),Q(3,5),Q(3,4),Q(9,10),Q(19,20),Q(99,100),Q(1)):
                ans=formula(n,f)
                a.writerow([n,f,*ans,*map(float,ans)])
                witnesses(n,f);exact+=2
                if n<=5:
                    for solver in (raw,sym):
                        got=solver(n,float(f))
                        e=max(abs(got[0]-float(ans[0])),abs(got[1]-float(ans[-1])))
                        max_err=max(e,max_err);cases+=2
                        assert e<2e-8,(n,f,solver,got,ans)
    print(exact,'exact witnesses;',cases,'LP endpoints; max absolute difference',max_err)
    with open('sensitivity.csv','w',newline='') as g:
        a=csv.writer(g);a.writerow(['links','f','TV_radius_each_deletion','lower','upper','raw_vs_hist_max_abs'])
        for n in range(2,6):
            prev=(1.,0.)
            for eps in (0,.0001,.001,.005,.01,.02):
                s=sym(n,.9,eps);r=raw(n,.9,eps)
                diff=max(abs(x-y) for x,y in zip(s,r))
                assert diff<2e-8 and s[0]<=prev[0]+1e-8 and s[1]>=prev[1]-1e-8
                a.writerow([n,.9,eps,*s,diff]);prev=s
    print('24 paired sensitivity cases passed.')
    print('Three links at 0.9:',formula(3,Q(9,10)))
if __name__=='__main__':main()
