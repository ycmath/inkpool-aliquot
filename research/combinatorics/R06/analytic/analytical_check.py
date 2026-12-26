"""Deterministic checks for the activated-subset and protected-contraction argument."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from math import factorial, comb, perm
from functools import cache
import json

def all_columns(n):
    return [sum(1<<i for i in group) for group in combinations(range(n-1),n//2)]

def sample(n,d):
    # Include repeated types, near copies and geometrically remote columns.
    e=(1<<(n//2))-1
    p=((e^(1<<0))|(1<<(n//2)))
    return [e,e,p]+[sum(1<<u for u in sorted(range(n),key=lambda u:((i*17+u*37+u*u*i*13)%(n+1),u))[:n//2]) for i in range(3,d)]

def verify(n,slot_masks):
    d=len(slot_masks)
    assert n>=5*(d-1) and n>=2*d and all(x.bit_count()==n//2 for x in slot_masks)
    all_colors=(1<<n)-1
    @cache
    def inj(t,mask):
        if not t:return 1
        f,*rest=t
        value=(mask.bit_count()-2*(mask&f).bit_count())*inj(tuple(rest),mask)
        for a,row in enumerate(rest):
            value-=inj(tuple(sorted(rest[:a]+rest[a+1:]+[f^row])),mask)
        return value
    # pi*m_1 by the beta integral. Even moments are rational.
    r=n//2
    M=[Q(1),Q(4**r*factorial(r-1)*factorial(r),factorial(2*r))]
    for j in range(d-1): M.append(M[j]*Q(j+1,n-j-1))
    lo,hi=Q(333,106),Q(355,113)
    def lower(a,b):return a+b/(hi if b>=0 else lo)
    def upper(a,b):return a+b/(lo if b>=0 else hi)
    # Recover per-subset probabilities as rational a+b/pi.
    probs=[]
    for j in range(d+1):
        p=[Q(0),Q(0)]
        for k in range(j,d+1):
            p[k%2]+=(-1)**(k-j)*comb(d-j,k-j)*M[k]
        assert lower(*p)>=0
        probs.append(p)
    for j in range(d+1):
        tails=[sum(comb(d-j,k-j)*probs[k][h] for k in range(j,d+1)) for h in range(2)]
        assert tails[j%2]==M[j] and tails[1-j%2]==0
    states={}
    M1={}
    for s in range(1<<d):
        T=tuple(slot_masks[i] for i in range(d) if s>>i&1)
        k=len(T)
        states[s]=Q(inj(tuple(sorted(T)),all_colors),perm(n,k))
        if k<=d-2:
            M1[s]=[Q(inj(tuple(sorted(T)),all_colors^(1<<j)),perm(n-1,k)) for j in range(n)]
    edges=stars=0
    for S,m in states.items():
        k=S.bit_count()
        for i in range(d):
            if not S>>i&1:continue
            adj=S^(1<<i)
            y=[Q(0),Q(0)];y[k%2]=abs(m)/M[k];y[1-k%2]=abs(states[adj])/M[k-1]
            assert y[0]+hi*y[1]<=1
            edges+=1
            if k<2:continue
            # Star with i fixed before averaging, compared by exact signed sums.
            L=Q(0)
            for j in range(d):
                if not adj>>j&1: continue
                b=slot_masks[i]^slot_masks[j]
                L+=sum((1-2*((b>>c)&1))*q for c,q in enumerate(M1[adj^(1<<j)]))/n
            assert L==-(n-k+1)*m
            stars+=1
    # A repeated row is allowed. No random prior is used.
    return dict(n=n,d=d,columns=slot_masks,activation_rows=d+1,adjacent=edges,star_sums=stars)
if __name__=='__main__':
    assert __debug__
    data=[verify(n,sample(n,d)) for n,d in ((10,3),(16,4),(20,5),(26,6),(30,7),(36,8))]
    print(json.dumps(data,indent=2))
