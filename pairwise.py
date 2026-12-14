"""Exact exchangeable witnesses and independent finite optimization checks."""
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb
from functools import reduce
from operator import xor
from collections import defaultdict
import csv
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from verify import hist, optimize
def target(n,e):
    assert n>=3 and 0<=e<=Q(1,2)
    return max(Q(0),1-n*e+(n-1)*e**2),min(Q(1),1-n*e+Q(4,3)*comb(n,2)*e**2)
def add(x,y,t):
    a=defaultdict(Q)
    assert 0<=t<=1
    for k,v in x.items():a[k]+=(1-t)*v
    for k,v in y.items():a[k]+=t*v
    return {k:v for k,v in a.items() if v}
def active(n,weights,mu):
    assert sum(weights.values())==1
    p={k:mu*w/k for k,w in weights.items() if w}
    p[0]=1-sum(p.values())
    assert p[0]>=0
    return p
def lower_hist(n,e):
    t=(n-1)*e;mu=n*e
    high={1:1-e,n:e}
    if t<=1: return active(n,high,mu)
    if t<=2:low={1:1-t/2,3:t/2}
    else:
        k=int(t)+1
        low={k:k-t,k+1:t-k+1}
    def total(w):return mu*sum(u/k for k,u in w.items())
    a,b=total(low),total(high)
    assert a<=1<=b
    return active(n,low if a==1 else add(low,high,(1-a)/(b-a)),mu)
def upper_hist(n,e):
    t=(n-1)*e;mu=n*e;v=comb(n,2)*e**2
    if t<=Q(3,2):
        p={1:mu-4*v/3,2:v/3,3:2*v/9}
        p[0]=1-sum(p.values())
        return p
    if t<=3:w=add({2:Q(1,2),3:Q(1,2)},{4:Q(1)},(2*t-3)/3)
    elif t<=5:w=add({4:Q(1)},{6:Q(1)},(t-3)/2)
    else:
        k=int(t)+1
        w={k:k-t,k+1:t-k+1}
    return active(n,w,mu)
def balanced(k):
    a,b=divmod(k,3)
    return tuple(a+int(i<b) for i in range(3))
def success(c):return int(c[0]%2==c[1]%2==c[2]%2)
def pairs(c):return sum(comb(i,2) for i in c)
def color(k,top):
    if k<=1:return {(k,0,0):Q(1)}
    if top and k==2:return {(2,0,0):Q(1)}
    if top and k==3:return {(1,1,1):Q(1)}
    if top:
        assert k==4 or k>=6
        h=k%2
        a=tuple(2*i+h for i in balanced((k-3*h)//2))
        b=(k-2*h,h,h)
    else:
        assert k>=3
        a=balanced(k)
        if k%3==0:a=(k//3+1,k//3,k//3-1)
        b=(k-1,1,0)
    assert success(a)==success(b)==int(top)
    u,v=pairs(a),pairs(b);g=Q(comb(k,2),3)
    assert u<=g<=v
    return {a:Q(1)} if u==v else add({a:Q(1)},{b:Q(1)},(g-u)/(v-u))
def witness(n,e,top):
    p=(upper_hist if top else lower_hist)(n,e)
    dist={}
    for k,w in p.items():
        if not w:continue
        assert 0<=k<=n and w>=0
        for c,h in color(k,top).items():
            assert min(c)>=0 and sum(c)==k
            dist[c]=dist.get(c,0)+w*h
    assert sum(dist.values())==1 and min(dist.values())>=0
    assert sum(sum(c)*v for c,v in dist.items())==n*e
    assert sum(comb(sum(c),2)*v for c,v in dist.items())==comb(n,2)*e**2
    assert sum(pairs(c)*v for c,v in dist.items())==comb(n,2)*e**2/3
    assert sum(success(c)*v for c,v in dist.items())==target(n,e)[int(top)]
    return dist
def tiny(n,e):
    # Direct constraints for every pair, no symmetry assumed.
    words=list(product(range(4),repeat=n));p=[1-e,e/3,e/3,e/3]
    idx=list(combinations(range(n),2))
    a=[(16*i+4*x[u]+x[v],j) for i,(u,v) in enumerate(idx) for j,x in enumerate(words)]
    A=coo_matrix((np.ones(len(a)),tuple(zip(*a))),shape=(16*len(idx),len(words))).tocsr()
    b=np.tile(np.outer(p,p).ravel(),len(idx))
    c=np.array([float(reduce(xor,x)==0) for x in words])
    return optimize(c,A,b)
def agg(n,e):
    X=hist(n)
    c=np.array([float(success(x[1:])) for x in X])
    A=np.array([[1,(n-x[0])/n,comb(n-x[0],2)/comb(n,2),pairs(x[1:])/comb(n,2)] for x in X]).T
    return optimize(c,A,np.array([1,e,e*e,e*e/3]))
if __name__=='__main__':
    cnt=0
    for n in [*range(3,101),128,256,512,1000]:
        for e in [Q(i,100) for i in range(51)]+[Q(j,2*(n-1)) for j in (2,3,4,6,10) if j<=n-1]:
            for top in (False,True):
                witness(n,e,top);cnt+=1
    print('Exact endpoint constructions, including repeated boundaries:',cnt)
    with open('pairwise_witnesses.csv','w',newline='') as out:
        a=csv.writer(out);a.writerow(['n','link_fidelity','extremum','target_fidelity','I','X','Z','Y','orbit_mass'])
        for n,e in [(3,Q(1,5)),(3,Q(1,10)),(16,Q(1,10)),(31,Q(1,20))]:
            for top in (False,True):
                for c,v in witness(n,e,top).items():
                    a.writerow([n,1-e,'upper' if top else 'lower',target(n,e)[top],n-sum(c),*c,v])
    for solver,N in [(tiny,5),(agg,20)]:
        diff=[]
        for n in range(3,N+1):
            for e in (Q(0),Q(1,20),Q(1,10),Q(1,5),Q(1,3),Q(1,2),Q(1,n-1),Q(3,2*(n-1))):
                if e>Q(1,2):continue
                got=solver(n,float(e))
                diff.extend(abs(a-float(b)) for a,b in zip(got,target(n,e)))
        assert max(diff)<1e-8
        print(solver.__name__,len(diff),'LP endpoints. Max absolute deviation',max(diff))
