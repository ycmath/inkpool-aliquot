"""Exact verification for the six-sign centered-law vertex lemma.
Python 3.10+, no input, no seed. Run python3 triple_extremes.py.
"""
from itertools import combinations_with_replacement as multisets, product
from collections import Counter
from math import gcd, isqrt, comb
from fractions import Fraction as F
if not __debug__: raise RuntimeError("enable assertions")
P=1009
assert all(P%i for i in range(2,isqrt(P)+1)) and 7**7<P*P
def rank(rows):
    # Every integer minor of any +/-1 matrix used has |det| <= 7^(7/2) < P.
    A=[list(r) for r in rows]
    if not A:return 0
    i=0
    for j in range(len(A[0])):
        pivot=next((t for t in range(i,len(A)) if A[t][j]%P),None)
        if pivot is None:continue
        A[i],A[pivot]=A[pivot],A[i]
        inv=pow(A[i][j],-1,P)
        for t in range(i+1,len(A)):
            a=A[t][j]*inv%P
            if a:A[t]=[(x-a*y)%P for x,y in zip(A[t],A[i])]
        i+=1
        if i==len(A):break
    return i
def partitions(k,n,m=1):
    if k==1:
        if n>=m:yield (n,)
    else:
        for i in range(m,n//k+1):
            for rest in partitions(k-1,n-i,i):yield (i,)+rest
def enumerate_vertices(k):
    candidates=[(1,)+s for s in product((-1,1),repeat=k-1)]
    # A_i = +/-1 k by k full rank, constant first row. Its cofactor
    # minors from replacing a column by (1,0,..,0) are divisible by 2^(k-2).
    limit=isqrt(k**k)//2**(k-2)
    for n in range(2,limit+1,2):
        for p in partitions(k,n):
            if gcd(*p)>1:continue
            C=[c for c in candidates if sum(u*v for u,v in zip(c,p))==0]
            if len(C)<k-1 or rank(C)!=k-1:continue
            for inds in multisets(range(len(C)),6):
                if len(set(inds))<k-1:continue
                Q=[C[i] for i in inds]
                if rank(Q)!=k-1:continue
                yield p,Q
def main():
    cnt=Counter()
    for k in range(2,8):
        patterns=set();num=0;peak=F(0)
        for p,Q in enumerate_vertices(k):
            patterns.add(p);num+=1
            # Sum of squared triple means by the cubic elementary symmetric polynomial.
            A=list(zip(*Q))
            acc=0
            for i,u in enumerate(A):
                for j,v in enumerate(A):
                    t=sum(a*b for a,b in zip(u,v))
                    acc+=p[i]*p[j]*(t**3-16*t)
            H=F(acc,6*sum(p)**2)
            peak=max(peak,H)
            if H>=6:
                t=tuple(sorted(Counter(Q).values(),reverse=True))
                assert p==(1,1,1,1)
                assert (H,t) in [(F(8),(2,2,2)),(F(6),(3,2,1))]
                cnt[(int(H),t)]+=1
            else:assert H<=F(136,25)
        print("support",k,"primitive partitions",len(patterns),"column multisets",num,"maximum",peak)
    print("H >= 6",sorted(cnt.items()))
    assert cnt=={(6,(3,2,1)):6,(8,(2,2,2)):1}
if __name__=="__main__":main()
