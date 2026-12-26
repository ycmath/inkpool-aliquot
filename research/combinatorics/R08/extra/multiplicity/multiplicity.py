"""Deterministic tests. Python >=3.10, standard library only, assertions enabled."""
from math import factorial as fac, comb
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from functools import cache
from collections import Counter
import json
assert __debug__

def falling(m,k):return fac(m)//fac(m-k)
def rows(m):
    return [1+sum(1<<i for i in t) for t in combinations(range(1,2*m),m-1)]
def edges(m,r):
    return [1<<i|1<<j for i in range(2*m) for j in range(i+1,2*m) if ((r>>i)^(r>>j))&1]

def tests(m,size):
    A=(1<<m)-1
    pool=rows(m)
    counters=Counter()
    @cache
    def E(r):return edges(m,r)
    @cache
    def M(J):
        if not J:return {0:1}
        z=Counter()
        for u,w in M(J[:-1]).items():
            for e in E(J[-1]):
                if not u&e:z[u|e]+=w
        return dict(z)
    @cache
    def H(J):
        t=len(J)
        h=0
        for x,y in combinations(J,2):
            d=(x&~y).bit_count()
            h+=2*d*(m-d)
        f=Q(sum(M(J).values()),falling(m,t)**2)
        return Q(h,m*m*(m-1))+(m-t+1)*(f-1)
    @cache
    def G(J):return H(J)-sum(H(t) for t in combinations(J,3))

    def validate(J):
        q=len(J);b=m-q
        z=0
        for u,w in M(J).items():
            j=(u&A).bit_count()-q
            z+=w*j*j*(j*j-1)
        left=G(J+(A,A))-2*G(J+(A,))+G(J)
        assert left==Q(z,falling(m,q)**2*b*b*(b-1))
        counters['convexity']+=1
        counters['strict_second']+=left>0
        if q!=2:return
        B,C=J
        D=E(B);L=E(C)
        n2=sum(not e&f and ((e|f)&A).bit_count() in (0,4) for e in D for f in L)
        assert z==12*n2
        assert (n2==0)==(A in (B,C) or B==C and (A&~B).bit_count() in (1,m-1))
        for p in range(2,m-1):
            assert G(J+(A,)*p)==Q(6*p*(p-1)*n2,falling(m,4)*m*(m-1)*(m-p))
            counters['outliers']+=1

    if m==4:
        for q in range(3):
            for J in combinations_with_replacement(pool,q):validate(J)
    else:
        for q in range(2,m-1):
            for i in range(size):
                J=tuple(pool[(31*i+7*i*i+(i+11)*j+17*j*j)%len(pool)] for j in range(q))
                validate(J)
    for i in range(size):
        B=pool[(11*i+i*i+3)%len(pool)]
        C=pool[(17*i+5*i*i+5)%len(pool)]
        for p in range(1,m):
            for q in range(1,m-p):
                if p+q<3:continue
                T=(B,)*q+(C,)+(A,)*p
                got=G(T)
                assert got>=p*G((B,)*q+(C,A))>=0
                types=Counter(T)
                d=(min((x&~y).bit_count(),m-(x&~y).bit_count()) for x,y in combinations(types,2))
                assert (got==0)==(max(types.values())>=len(T)-1 or len(types)==2 and next(d)==1)
                counters['two_types_plus_one']+=1
                counters['positive_G']+=got>0
    return dict(m=m,checks=dict(counters))
if __name__=='__main__':
    print(json.dumps([tests(m,40 if m<=5 else 8) for m in (4,5,6,7)],indent=2))
