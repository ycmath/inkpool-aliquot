"""Deterministic, exact calculations for Appendices C and D."""
from fractions import Fraction as F
from math import comb, perm, isqrt
from functools import lru_cache
import json

def walsh4(m):
    # Eight slot count via cycle inclusion-exclusion. Do not use H_L formula.
    types=[]
    for c in range(4):
        word=sum((1-((c&r).bit_count()%2))<<r for r in range(4))
        n=m//4+(m%4 if c==0 else 0)
        types.extend([(word,n),(word^15,n)])
    @lru_cache(None)
    def compatible(B):
        return sum(h for word,h in types if all(((word>>(a//2))&1)==(a%2) for a in range(8) if B>>a&1))
    @lru_cache(None)
    def count(D):
        if not D:return 1
        rem=D^(D&-D)
        ans=0
        B=rem
        while True:
            U=B|(D&-D)
            j=B.bit_count()
            ans+=(-1)**j*perm(j,j)*compatible(U)*count(D^U)
            if B==0:return ans
            B=(B-1)&rem
    d=2*(m//4)
    h=2*d*(m-d)
    assert count(15)==perm(m,2)**2-h
    def H(s):
        return F(comb(s,2)*h,m*m*(m-1))+(m-s+1)*(F(count((1<<(2*s))-1),perm(m,s)**2)-1)
    g=H(4)-4*H(3)
    ratio=g*m*m*perm(m,3)/(3*d*d)
    assert g>0
    return dict(m=m,slots8=count(255),d=d,G=str(g),ratio=str(ratio),decimal=float(ratio),scaled_error=float(m*(ratio-F(7,3))))

def many(m,s):
    k=1<<(isqrt(m).bit_length()-1)
    d=(m//k)*k//2
    n=[s//k+(j<s%k) for j in range(k)]
    # E number of cross pairs, U number of distinct-type triples
    E=(s**2-sum(x*x for x in n))//2
    U=(s**3-3*s*sum(x*x for x in n)+2*sum(x**3 for x in n))//6
    W=(comb(E,2)-sum(x*comb(s-x,2) for x in n))*d*d
    Q=F(2*d*(m-d)*E,m*m*(m-1))
    r=1-F(2*d,m)
    T=F(m*U,2*(m-1)**2*(m-2))*(1-3*r*r+2*r**3)
    L=F(W,m*m*perm(m,3))
    lo,hi=(Q-T-(m-s+1))/L,(Q-T)/L
    assert L>0 and L<=Q/8 and 0<=T<=m*(s-2)*Q/(3*(m-1)*(m-2))
    return dict(m=m,s=s,k=k,d=d,W=W,Q=str(Q),T=str(T),lo=str(lo),hi=str(hi),decimal_bounds=[float(lo),float(hi)])
if __name__=='__main__':
    assert __debug__
    grid=[(1<<i)+j for i in [2,3,4,6,8,12,16,20,24] for j in range(4)]
    four=[walsh4(m) for m in grid]
    dense=[many(m,m-b) for m in grid if m>=16 for b in [0,isqrt(m)]]
    assert max(abs(F(x['ratio'])-F(7,3)) for x in four[-4:])<F(1,10000)
    assert all(abs(F(x[l])-F(16,3))<F(1,100) for x in dense[-8:] for l in ('lo','hi'))
    print(json.dumps(dict(config=dict(seed=None,arithmetic="exact rational, decimal display",status="exploratory",
        dense="Bounds on G/Lambda from Q, T, W and 0<=f<=1. No large permanent evaluated."),
        four=four,dense=dense),indent=2))

