"""Integer recursion and independent exponential-bin enumeration."""
import json,math,itertools
from functools import cache
from collections import defaultdict
from fractions import Fraction

def group(p,r,cyclic=False):
    n=p**r
    def digits(z): return [(z//p**i)%p for i in range(r)]
    @cache
    def add(a,b):
        if cyclic: return (a+b)%n
        return sum(((x+y)%p)*p**i for i,(x,y) in enumerate(zip(digits(a),digits(b))))
    def dot(a,b): return sum(x*y for x,y in zip(digits(a),digits(b)))%p
    @cache
    def rec(T):
        if not T: return 1
        if T[0]==0: return (n-len(T)+1)*rec(T[1:])
        return -sum(rec(tuple(sorted(T[:i]+T[i+1:-1]+(add(v,T[-1]),))))
                    for i,v in enumerate(T[:-1]))
    def total(t):
        a=0
        for b in t: a=add(a,b)
        return a
    @cache
    def bins(T):
        if not T: return {0:[1]+[0]*(p-1)}
        new=defaultdict(lambda:[0]*p)
        a=T[-1]
        shifts=[dot(a,j) for j in range(n)]
        for m,v in bins(T[:-1]).items():
            t=((1<<n)-1)^m
            while t:
                z=t&-t; t-=z
                w=new[m|z]; h=shifts[z.bit_length()-1]
                for i,u in enumerate(v): w[(i+h)%p]+=u
        return dict(new)
    def vp(y):
        assert y
        i=0
        while y%p==0: y//=p; i+=1
        return i
    count=[0,0,0]; sample=None
    for k in range(n+1):
        itr=itertools.combinations if n==16 else itertools.combinations_with_replacement
        for T in itr(range(1,n),k):
            val=rec(T); count[0]+=1
            zero=total(T)==0
            if not zero:
                assert not val
                continue
            count[1]+=1
            if p==6:
                if val==0 and sample is None:
                    hist=[0]*6
                    for y in itertools.permutations(range(6),k):
                        hist[sum(a*b for a,b in zip(T,y))%6]+=1
                    assert hist[0]-hist[2]-hist[3]+hist[5]==hist[1]+hist[2]-hist[4]-hist[5]==0
                    sample=dict(T=T,bins=hist)
                continue
            assert val
            if k: assert vp(val)==r+vp(math.factorial(k-1))
            q=Fraction(val,math.perm(n,k))
            assert (q.numerator-q.denominator)%p==0 and q.denominator%p
            if not cyclic and n<=9:
                b=list(map(sum,zip(*bins(T).values())))
                assert len(set(b[1:]))==1 and b[0]-b[1]==val
                count[2]+=1
    if p==6: assert sample
    return dict(n=n,group='cyclic' if cyclic else 'elementary',multisets=count[0],
                zero_sum=count[1],direct_bin_checks=count[2],vanishing_example=sample,
                distinct_only=n==16)
if __name__=='__main__':
    print(json.dumps([group(*args) for args in ((2,1),(3,1),(2,2),(5,1),(7,1),(2,3),
                  (3,2),(2,3,True),(3,2,True),(2,4),(6,1,True))],indent=2))
