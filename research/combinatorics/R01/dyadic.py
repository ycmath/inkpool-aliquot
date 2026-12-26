"""Deterministic, exact arithmetic. Python >=3.10. No Lean claims."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial,log2
import json

@lru_cache(None)
def M(n,r,a,b):
    """Canonical filled heap with n leaves. M[j] = b**(height*j) E[W^j]."""
    if n==1: return (1,)*(r+1)
    h=(n-1).bit_length()
    s=1<<max(0,h-2)
    left=min(1<<(h-1),n-s)
    def child(m):
        t=M(m,r,a,b)
        q=b**(h-1-(m-1).bit_length())
        return tuple(x*q**i for i,x in enumerate(t))
    L,R=child(left),child(n-left)
    return (1,)+tuple(a*b**(j-1)*sum(comb(j,i)*L[i]*R[j-i] for i in range(j+1)) for j in range(1,r+1))

def bound(n,r,T,a,b):
    """Ratio of ordinary pruning upper bound to required count 2^(103+r)."""
    assert 1<=a<=b<=2*a
    d=T+r-1
    return Q(M(n,r,a,b)[r]*b**d,2**(103+r)*r**r*a**d*b**(r*(n-1).bit_length()))

def mass(r,k,f):
    """Improvement factor using k colors occupying at least fraction f of the perfect level."""
    assert 0<k<r and 0<=f<=1
    return (1-f)*Q(r**r*(r-k-1)**(r-k-1),(r-k)**(r-k)*(r-1)**(r-1))

def proof():
    cert=[]
    def record(label,x):
        assert 0<=x<1, (label,x)
        cert.append(dict(case=label,ratio=str(x),margin=log2(x)))
    n=2**20
    record('H20 r7 T95 big', bound(n,7,95,3,5)*mass(7,1,Q(1,4)))
    record('H20 r7 T95 small',bound(7*n//8,7,95,3,5))
    record('H20 r8 T90',bound(n,8,90,8,15))
    for r in range(1,7):
        record('H20 r%d product'%r,Q(n**r,r**r*2**(103+r)))
    for w,F in [(21,2068),(16,2028)]:
        for r in range(9,(F-53)//(w+49)+1):
            T=(F-53-r*(w+49))//16
            record(f'H20 w{w} r{r} T{T} half',Q(factorial(r)*21**(r-1)*2**T,r**r*2**(103+r)))
    n=2**24
    record('H24 r5 T103 half color',bound(n,5,103,21,25)*mass(5,1,Q(1,2)))
    record('H24 r5 T103 three quarters',bound(n,5,103,21,25)*mass(5,3,Q(3,4)))
    record('H24 r5 T103 small',bound(7*n//8,5,103,91,100))
    record('H24 r6 T94 half color',bound(n,6,94,11,20)*mass(6,1,Q(1,2)))
    record('H24 r6 T94 three quarters',bound(n,6,94,11,20)*mass(6,3,Q(3,4)))
    record('H24 r6 T94 <=11/16',bound(11*n//16,6,94,557,1000))
    record('H24 r6 T93 any',bound(n,6,93,6,11))
    return cert

def grid(H,r):
    n=1<<H
    def rec(K,left,rem,need):
        if left==0:
            if need<=0: yield K
            return
        mx=min(K[-1] if K else H,(rem-left+1).bit_length()-1)
        for i in range(mx,0,-1):
            if left*i<need:break
            yield from rec(K+(i,),left-1,rem-(1<<i),need-i)
    yield from rec((),r,n,103+r)

@lru_cache(None)
def influence(n,r,a,b):
    """Rows (multiplicity, vector): component j is b^(height*j) E[I_leaf W^(j-1)] for j>0."""
    if n==1:return ((1,(0,)+(1,)*r),)
    h=(n-1).bit_length()
    s=1<<max(0,h-2)
    left=min(1<<(h-1),n-s)
    def child(m):
        side=n-m
        u=b**(h-1-(m-1).bit_length())
        v=b**(h-1-(side-1).bit_length())
        R=[q*v**i for i,q in enumerate(M(side,r,a,b))]
        for size,D in influence(m,r,a,b):
            yield size,(0,)+tuple(a*b**(j-1)*sum(comb(j-1,i-1)*D[i]*u**i*R[j-i] for i in range(1,j+1)) for j in range(1,r+1))
    if left*2==n:return tuple((2*x,y) for x,y in child(left))
    return tuple(child(left))+tuple(child(n-left))

def best(K,T,a,b):
    n=sum(1<<i for i in K)
    r=len(K)
    inf=sorted((row[r],w) for w,row in influence(n,r,a,b))
    Z=M(n,r,a,b)[r]
    assert sum(x*w for x,w in inf)==Z
    opt=Q(1)
    for k in range(1,r):
        t=sum(1<<i for i in K[:k])
        J=0
        for x,w in inf:
            used=min(t,w)
            J+=x*used
            t-=used
        opt=min(opt,mass(r,k,Q(J,Z)))
    return opt*bound(n,r,T,a,b)


def sweep():
    n=2**24
    groups={'half':0,'three_quarters':0,'small_tree':0,'kraft':0,'influence':0,'unexcluded':0}
    rows=[]
    u=bound(n,6,94,11,20)
    for K in grid(24,6):
        L=sum(1<<i for i in K)
        if K[0]>=23:
            groups['half']+=1
            continue
        if K[2]>=22:
            groups['three_quarters']+=1
            continue
        if L<=11*n//16:
            groups['small_tree']+=1
            continue
        # Canonical heap has n-L shallow leaves, adding one unit of Kraft mass each.
        # A group with B leaves receives at least B of n units, and its complement
        # receives at most 2*(L-B).
        cuts=[]
        for k in range(1,6):
            B=sum(1<<i for i in K[:k])
            f=Q(max(B,n-2*(L-B)),n)
            cuts.append(mass(6,k,f))
        if u*min(cuts)<1:
            groups['kraft']+=1
            continue
        val,a=min((best(K,94,i,1000),i) for i in (550,552,554,556,557,558,559,560,561))
        label='influence' if val<1 else 'unexcluded'
        groups[label]+=1
        rows.append(dict(K=K,a=a,b=1000,label=label,margin=log2(val),ratio=str(val)))
    assert sum(groups.values())==4003
    assert [q['K'] for q in rows if q['label']=='unexcluded']==[(22,22,21,21,21,21),(22,21,21,21,21,21),(21,21,21,21,21,21)]
    return dict(search='H24 r6 T94, all descending K>=1 with sum K>=109 and L<=2^24',groups=groups,rows=rows)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Requires assertions')
    print(json.dumps(dict(seed=None,proof=proof(),sweep=sweep()),indent=2))
