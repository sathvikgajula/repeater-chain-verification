"""Check the two-coherence perturbation in the product Bell basis and in the swap basis."""
from itertools import product
from math import sqrt, comb
from fractions import Fraction as R
from operator import xor
from functools import reduce
import numpy as np
from verify_filters import I, frame, pauli, bells, kron, char
from pairwise import target
if not __debug__:
    raise RuntimeError("Use Python without -O")

def run(n):
    m=4**(n-1)
    Q=np.column_stack(bells)
    # Input Bell word -> corrected endpoint amplitude, all bras and kets unnormalised.
    maps=np.array([kron(I,frame[reduce(xor,y)])@kron(I,*(bells[t].reshape(1,4) for t in y),I)
                   @kron(*([Q]*n)) for y in product(range(4),repeat=n-1)])
    lab=range(4)
    def ind(x):
        return sum(t*4**(len(x)-1-j) for j,t in enumerate(x))
    flip=[] # Read off every product Pauli's signed action from exact local matrices.
    for a,b in product(lab,repeat=2):
        w=Q.T@kron(pauli[a],pauli[b])@Q
        assert np.array_equal(abs(w).sum(axis=0),[2]*4)
        flip.append((w//2).T)
    fc=(n-2+sqrt((n-2)**2+2*(n-1)))/(2*(n-1))
    e=1-fc
    assert abs(1-n*e+(n-1)*e**2-.5)<1e-14
    # A fixed small positive increase makes L strictly larger than a half.
    f=fc+1.e-9
    e=1-f
    low,high=target(n,e)
    assert .5<low<high<1
    Fprod=(1+3*(f-e/3)**n)/4
    total=0
    for h in list(product(lab,repeat=n-1))[1:]:
        a=(0,)+h
        b=h+(0,)
        # h = 2u+v, so Z^u X^v shifts Bell labels by 2v+u.
        delta=tuple(2*((i^j)&1)+((i^j)>>1) for i,j in zip(a,b))
        assert reduce(xor,delta)==0
        J=[i for i,v in enumerate(delta) if v]
        assert len(J)>=2
        k=next(i for i in range(n) if i not in J) if len(J)==2 else 0
        zero=(0,)*n
        # At an unchanged site choose a nonzero label with the same local eigenvalue as B_0.
        g=(2*(a[k]&1)+(a[k]>>1) or 1) if len(J)==2 else 1
        x=tuple(g*int(i==k) for i in range(n))
        # T = (H D + D H)/2, D = projectors on zero minus x.
        coeff={}
        out=np.zeros((m,4,4),dtype=np.int64)
        for w,sign in [(zero,1),(x,-1)]:
            w2=tuple(i^j for i,j in zip(w,delta))
            for i in range(n):
                sign*=int(flip[4*a[i]+b[i]][w[i],w2[i]])
            assert abs(sign)==1
            for u,v in [(w,w2),(w2,w)]:
                coeff[u,v]=sign
                out+=sign*maps[:,:,ind(u),None]*maps[:,None,:,ind(v)]
        assert len(coeff)==4
        for i in range(n):
            for j in range(i):
                red={}
                for (u,v),s in coeff.items():
                    if all(u[l]==v[l] for l in range(n) if l not in (i,j)):
                        key=(u[i],u[j],v[i],v[j])
                        red[key]=red.get(key,0)+s
                assert not any(red.values())
        expected=np.outer(bells[0],bells[0])-np.outer(bells[g],bells[g])
        assert np.array_equal(out,2*np.array([char(ind(h),y) for y in range(m)])[:,None,None]*expected)
        # Sufficient positivity using only the extremizer masses of zero and x
        # and the product floor. Check both edges and two record filters.
        for bound,p0,p1,sign in [(low,low,n*e*f,-1),
                (high,1-n*e+7*comb(n,2)*e*e/9,1-high,1)]:
            t=1.e-7
            lam=sqrt((1-t)*min(p0,p1/(3*n))*t*(e/3)**n)
            center=(1-t)*bound+t*Fprod
            for c in (1.,.6):
                val=center+sign*lam*c
                assert sign*(val-bound)>0
                if sign<0:
                    assert val<.5<center+lam*c
                    assert (1-center)/3+lam*c<.5
                total+=1
    print('n =',n,'exact character perturbations',m-1,'record projections',m*(m-1),'numerical excursions',total)

def check_scale():
    # Algebraic example checked by rational bracketing of the 3-link root.
    f=R(809017,1000000)
    e=1-f
    L,U=target(3,e)
    p=(1+3*(f-e/3)**3)/4
    t=R(1,10000)
    lam=R(1,20000)
    # Positive determinants even for the least massive partner.
    assert (lam/2)**2 < (1-t)*min(L,f*e/3)*t*(e/3)**3
    F=(1-t)*L+t*p
    assert R(1,2)<L<F and F-lam<R(1,2)<F+lam
    assert (1-F)/3+lam<R(1,2)
    print('Exact crossing for f =',f,'L =',L,'selected overlaps',F-lam,F+lam)

if __name__=='__main__':
    check_scale()
    for n in (3,4):
        run(n)
