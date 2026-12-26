"""Classify the tiles needed in the proof, including C=3. No floating point."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
from math import prod
from paths import mon, sel, mm, tr, inv
from star7 import check
D=(1,2,4,8,16,31)
Y=mon(1)
def wt(x):
    return min(x.bit_count(),6-x.bit_count())
def pair(x,y):
    return (15,5,-1,-3)[wt(x^y)]
def data(T):
    a,b,c,d=T
    w=[sum(pair(z,i)for i in T)for z in range(32)]
    sig=sum((-1)**i.bit_count()for i in T)
    c4=3*(sig//2)**2+4*sum(wt(i^j)==3 for i,j in combinations(T,2))
    assert 4*c4==96-sum(w[i] for i in T)
    gap=min(w[i] for i in T)-max(w[i] for i in range(32)if i not in T)
    return c4,wt(a^b^c^d),F(gap,4)
def orbit(T):
    def perm(z,d):
        r=0
        for i in range(5):
            if (z>>i)&1:r^=d[i]
        return r
    return {tuple(sorted(x^z for z in B)) for d in permutations(D)
            for B in [[perm(t,d)for t in T]] for x in range(32)}
def main():
    rows={T:data(T) for T in combinations(range(32),4)}
    assert sorted({a for a,b,c in rows.values() if a<=12})==[0,3,4,7,8,11,12]
    cases=[(0,0,6,(0,1,2,3)),(3,3,3,(0,1,2,4)),(4,2,2,(0,1,3,7)),
           (7,3,1,(3,5,10,11)),(8,0,2,(0,1,6,7))]
    for c,w,g,T in cases:
        L={t for t,d in rows.items()if d[:2]==(c,w)}
        assert orbit(T)==L and all(rows[t][2]==g for t in L)
        print('4c, xor weight, gap, representative, count',c,w,g,T,len(L))
    assert all(w=={0:0,3:3,4:2}[c] for c,w,g in rows.values() if c in (0,3,4))
    hist=Counter()
    for t,(c,w,g) in rows.items():
        if (c,w)!=(8,2):continue
        assert g>=0
        U=sel(Y,t)
        inv(mm(U,tr(U)))   # exact rank four
        hist[g]+=1
    print('cost 2 xor of weight 2, gap histogram',sorted(hist.items()))
    assert hist=={0:2880,2:1440}
    T=[0,1,3,7]
    U=sel(Y,T)
    V=[[prod(y)*b for b in y] for y in U]
    M=mm(mm(tr(U),inv(mm(U,tr(U)))),V)
    check(tuple(T),0,2,1,[[6*z for z in row] for row in M],64)
    # Constants of the square predictor. c acts on the centered 4-space.
    c,f=F(-2,9),F(13,10)
    assert f*f/6<=c*c+(1-c*c)/4
    u=2+6*c*c
    e1=4+3*(1+c)**2+2*(2-f)**2
    e2=4*(1-c)**2+2*(4*f/3)**2
    for A in product((-1,1),repeat=4):
        n=(4-abs(sum(A)))//2
        a=F(sum(A),4)
        pred=[c*i+(1-c)*a for i in A]
        delta=sum(i*j-1 for i,j in combinations(A,2))
        e=sum((prod(A)*i-p)**2 for i,p in zip(A,pred))+2*(prod(A)-1-f*delta/6)**2
        assert e==[0,e1,e2][n]
    k=F(5,96)+max(e1/36,e2/64)/(8-u)
    assert k==F(47221,554400)<F(43,500)
    print('square predictor',u,e1,e2,k)
    print('PASS')
if __name__=='__main__':main()
