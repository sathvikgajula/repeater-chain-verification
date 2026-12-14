"""Independent rational checks for 3-hop measurements and a graph-level example."""
from fractions import Fraction as Q
import itertools as it
from math import prod
from functools import reduce
from operator import xor
from collections import Counter
from verify import formula, raw, sym
import csv
labels=range(4)
def pair_class(x):
    i,j=x
    return 0 if not(i or j) else 1 if not(i and j) else 2 if i==j else 3
def triplet(x):
    m=len([i for i in x if i])
    return [0,1,2+(len(set(x))==3),3+len(set(x))][m]
def lower(p):return p[0]-p[1]/2
def upper(p):return lower(p)+4*p[2]+p[3]
def pair(x):
    return [Q(sum(pair_class(y)==k for y in it.combinations(x,2)),3) for k in labels]
def check_extreme(p,top):
    a,b,c,d=p
    w=([a-b/2+c,3*b/2-3*c,3*c,0,0,0,d] if top else
       [a-b/2,3*b/2,0,0,c-d/2,3*d/2,0])
    assert min(w)>=0 and sum(w)==1
    X=list(it.product(labels, repeat=3))
    counts=Counter(map(triplet,X))
    law={x:Q(w[triplet(x)],counts[triplet(x)]) for x in X}
    for i in range(3):
        for y in it.product(labels,repeat=2):
            m=sum(law[y[:i]+(j,)+y[i:]] for j in labels)
            k=pair_class(y)
            assert m==p[k]/[1,6,3,6][k]
    out=[sum(law[x] for x in X if reduce(xor,x)==k) for k in labels]
    assert out[0]==(upper(p) if top else lower(p)) and out[1]==out[2]==out[3]
    return out
def sign(j,k):
    # chi_k(j) = (-1) raised to a binary dot product.
    return 1 if (j&k).bit_count()%2==0 else -1
def verify_scores():
    for i,j in it.product(labels,repeat=2):
        p=[Q(int(k==pair_class((i,j)))) for k in labels]
        L=U=0
        for k,h in it.product((1,2,3),repeat=2):
            x,y=sign(i,k),sign(j,h)
            L+=1-Q(9,4)*(x!=y)
            if k==h:U+=1-Q(9,8)*(x+y)+Q(9,4)*x*y
        assert L/9==lower(p) and U/3==upper(p)
    for x in it.product(labels,repeat=3):
        p=pair(x);value=int(reduce(xor,x)==0)
        assert lower(p)<=value<=upper(p)
        assert sum(1-Q(3,2)*(prod(sign(j,k) for j in x)<0) for k in (1,2,3))/3==value
def paths():
    # Same undirected topology as examples/02_routing.py in SimDisQ-Net.
    E={tuple(sorted((i,(i+1)%6))) for i in range(6)}|{(0,3)}
    def simple(a,b,path):
        if a==b:
            yield path
            return
        for z in range(6):
            if z not in path and tuple(sorted((a,z))) in E:
                yield from simple(z,b,path+(z,))
    with open('graph.csv','w',newline='') as out:
        g=csv.writer(out);g.writerow(['src','dst','path','links','min','product','max','product_above_half_but_min_not'])
        total=amb=0
        for a,b in it.combinations(range(6),2):
            for path in simple(a,b,(a,)):
                n=len(path)-1;f=Q(4,5)
                l,m,h=formula(n,f) if n>=2 else [f]*3
                fail=l<=Q(1,2)<m
                total+=1;amb+=int(fail)
                g.writerow([a,b,'-'.join(map(str,path)),n,float(l),float(m),float(h),fail])
    print('Individual path scenarios:',total,'threshold disagreements:',amb)
verify_scores()
print('Exact pair scores: 16 label pairs. Exact bounds and direct scores: 64 triples.')
count=0
for i in range(50,101):
    f=Q(i,100);e=1-f;b=2*f*e;c=e**2/3
    ref=[f*f,b,c,2*c]
    for top in [False,True]:
        cap=(b-2*c)/3 if top else 2*lower(ref)/3
        for eps in (0,cap/2,cap):
            p=list(ref)
            if top:p[1]-=eps;p[2]+=eps
            else:p[0]-=eps;p[1]+=eps
            assert sum(abs(u-v) for u,v in zip(p,ref))/2==eps
            v=check_extreme(p,top)[0]
            assert v==formula(3,f)[2 if top else 0]+(Q(9,2) if top else -Q(3,2))*eps
            count+=1
print(count,'rational noisy extremizers passed.')
for f in (Q(4,5),Q(9,10)):
    lo,mid,hi=formula(3,f)
    print('Three links',f,lo,mid,hi)
    for eps in [Q(0),Q(1,1000),Q(1,100),Q(1,50)]:
        for solver in (raw,sym):
            l,h=solver(3,float(f),float(eps))
            assert abs(l-float(lo-3*eps/2))<1e-8 and abs(h-float(hi+9*eps/2))<1e-8
paths()
