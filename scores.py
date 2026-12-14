"""Local Pauli scores checked against the word-level counting inequalities."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb
from collections import Counter
if not __debug__:
    raise RuntimeError("Enable assertions")

def sign(x,k):
    return (-1)**((x&k).bit_count())

def scores(n,s,z):
    a=2-s-z
    b=(1-s)*(1-z)
    return (1-Q(3*n,8)*a+Q(9*(n-1),16)*b,
            1-Q(3*n,8)*a+Q(3*comb(n,2),4)*b)

def mean_scores(n,x,y):
    lo=hi=0
    for i,j in product((1,2,3),repeat=2):
        a,b=scores(n,sign(x,i),sign(y,j))
        lo+=a
        if i==j: hi+=b
    return lo/9,hi/3

def word_bounds(n,k,t):
    # Directly from the counting inequality. k counts nonzero labels.
    # t counts unordered pairs with two identical nonzero labels.
    return 1-k+Q(2,n)*comb(k,2),1-k+comb(k,2)+t

def main():
    cases=changed=words=0
    for n in [*range(3,101),128,256,512,1000]:
        means={}
        for x,y in product(range(4),repeat=2):
            k=int(x!=0)+int(y!=0)
            lo,hi=means[x,y]=mean_scores(n,x,y)
            # Horvitz-Thompson expansion to all sites and all pairs.
            K=Q(n*k,2)
            V=comb(n,2)*int(k==2)
            T=comb(n,2)*int(x==y!=0)
            assert lo==1-K+Q(2,n)*V
            assert hi==1-K+V+T
            changed+=int(lo!=1-K+int(k==2))
            cases+=1
        if n<=7:
            for w in product(range(4),repeat=n):
                counts=Counter(w)
                k=n-counts[0]
                t=sum(comb(counts[j],2) for j in (1,2,3))
                synd=0
                for x in w: synd^=x
                a,b=word_bounds(n,k,t)
                assert a<=int(synd==0)<=b
                pairs=list(combinations(w,2))
                assert sum(means[u][0] for u in pairs)==len(pairs)*a
                assert sum(means[u][1] for u in pairs)==len(pairs)*b
                words+=1
        for e in (Q(0),Q(1,10),Q(1,5),Q(1,2)):
            p=[1-e,e/3,e/3,e/3]
            assert sum(p[x]*p[y]*ab[0] for (x,y),ab in means.items())==1-n*e+(n-1)*e**2
            assert sum(p[x]*p[y]*ab[1] for (x,y),ab in means.items())==1-n*e+Q(4,3)*comb(n,2)*e**2
    assert cases==1632 and words==21824 and changed==918
    for s,z in product((-1,1),repeat=2):
        assert scores(3,s,z)[0]==1-Q(9,4)*int(s!=z)
    assert mean_scores(3,1,2)[0]==0
    print(cases,'exact pair and length cases for both local scores')
    print(words,'full words of lengths 3 to 7 checked against the counting bounds')
    print(changed,'pair and length cases distinguish the omitted-factor formula')
    print('408 product distributions and all four length-three readouts passed')
if __name__=='__main__':
    main()
