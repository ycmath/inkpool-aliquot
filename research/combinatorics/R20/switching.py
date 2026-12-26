"""Exact checks for all cube face types and the local cost profile."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
from lower import K
if not __debug__:raise RuntimeError('enable assertions')
n,A,B=16,18,14
s=K(5,-3)/14
peak=K(9)*s*s/4
def Q(t,k):
    return F(A,n)*(n-1+t*t)-F(B,n*n)*(k+t)**2
def main():
    c=F(B,A*n-B)
    assert c==F(7,137) and c*(n-1)<1
    fs={}
    for r in product((-1,1),repeat=n-1):
        k=sum(r)
        t=k*c
        v=Q(t,k)
        assert abs(t)<1 and (A*n-B)*t==B*k
        assert v==F(A*(n-1),n)-F(A*B,n*(A*n-B))*k*k
        fs[k]=v
    high=max(fs.values())
    assert sorted(k for k,v in fs.items() if v==high)==[-1,1]
    assert high/A==F(128,137)<Q(F(0),1)/A
    assert Q(c,1)==Q(-c,-1)==high
    print('section corner tests',2**(n-1),'max Q',high,'ratio',high/A)
    print('zero-coordinate upper ratio',Q(F(0),1)/A)
    print('fixed folded law switching floor',peak*high/A)
    target=set(range(8)); steps=0
    for I in combinations(range(n),8):
        S=set(I)
        while S!=target:
            i=min(S-target); j=min(target-S)
            S.remove(i)
            assert len(S)==7
            S.add(j)
            assert len(S)==8
            steps+=1
    print('balanced exchanges toward a reference vertex',steps)
    counts={};faces=0
    for m in range(n+1):
        for p in range(m+1):
            k=2*p-m
            t=F(7*k,32+7*m)
            assert abs(t)<1 and A*n*t==B*(k+(n-m)*t)
            val=F(A,n)*(m+(n-m)*t*t)-F(B,n*n)*(k+(n-m)*t)**2
            assert val/A==F(1,n)*(m-k*t)
            number=comb(n,m)*comb(m,p)
            faces+=number
            if val>=high:counts[n-m,k]=number
    assert faces==3**16 and set(counts)=={(0,k)for k in (0,-2,2,-4,4)}|{(1,-1),(1,1)}
    E=counts[1,1]*2
    V=counts[0,0]+2*counts[0,2]
    iso=2*counts[0,4]
    assert (V,E,E-V+1,iso)==(35750,205920,170171,16016)
    print('weighted face count',faces,'main vertices',V,'edges',E,'cycle rank',E-V+1,'isolated',iso)
    assert (25,-140,196)==(207-7*26,-7*20,7*28)
    assert 0<s<F(1,10) and (26+20*s-28*s*s)/9==3
    assert 20-56*F(1,10)>0
    assert F(3,2)+10*F(1,10)-14*F(1,100)==2+4*F(1,10)-4*F(1,100)==F(59,25)<F(26,9)
    assert F(9,4)*F(9,20)**2==F(729,1600)
    print('local inverse polynomial, endpoint bounds and onset coefficient verified')
    # Normalization and homotopy constants. eta=(X2+X3)/sqrt(2).
    b2=F(137,128)
    bound=(2+3*b2)/(1-b2/2)
    assert bound==F(1334,119) and 25*s*s*bound<1
    assert s*s*72<1
    u=F(1,5)
    assert F(3,2)+10*u-14*u*u==F(147,50)<3
    assert 2+4*u-4*u*u==F(66,25)<3
    assert (10-28*u)>0 and (4-8*u)>0
    assert 30*4<400
    assert 1/(1+F(1,500*16))==F(8000,8001)
    assert F(14,16)<F(128,137)<F(8000,8001)
    print('homotopy normalized sup^2 bound',bound,'separation ratio',F(8000,8001))
    print('PASS')
if __name__=='__main__':main()
