"""Exact tensor-product Bernstein certificate. No dependencies or random draws."""
from fractions import Fraction as Fr
from itertools import product
from collections import Counter
from math import comb
import json

assert __debug__
def poly(x):
    if isinstance(x,P):return x
    if isinstance(x,dict):return P(x)
    assert isinstance(x,(int,Fr))
    return P({(0,0,0):Fr(x)})

class P(dict):
    def __add__(self,v):
        h=Counter(self)
        h.update(poly(v))
        return poly({k:e for k,e in h.items() if e})
    __radd__=__add__
    def __neg__(self):
        return poly({k:-e for k,e in self.items()})
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return v+(-self)
    def __mul__(self,v):
        h=Counter()
        for k,a in self.items():
            for j,b in poly(v).items():
                h[tuple(x+y for x,y in zip(k,j))]+=a*b
        return poly({k:e for k,e in h.items() if e})
    __rmul__=__mul__
    def __truediv__(self,v):return self*Fr(1,v)
    def __pow__(self,n):
        assert n>=0
        return (self**(n-1))*self if n else poly(1)

def corners():
    m=28
    z=1-Fr(1,m)
    a=Fr(749,1000)
    lower=Fr(3,10)*(1-Fr(2,m))**2*(3*(1-Fr(1,m-1))*(1-Fr(2,m-1))-Fr(32*(m-1),m*m*(m-2)))+2*z/m
    assert lower>a
    assert Fr(1,4*m)>(Fr(1,m-1)+Fr(4,3*(m-2)))**2
    return str(lower)

def certify():
    X,Y,Z=[poly({v:Fr(1)}) for v in [(1,0,0),(0,1,0),(0,0,1)]]
    a=Fr(749,1000)
    t=a+(1-a)*X
    q=t-(2*t*t-t)/27
    L=2*a-q
    def h(v):return 1-t+(t*t-t+a-v)/3
    def tg(v):return t*t-Fr(28,27)*t*(t*t-v)+(t*t*(t*t-t+a-3*v)+2*v*v)/3
    d=(8,4,4)
    grid=list(product(*(range(x+1) for x in d)))
    for e,Q in [(L*Y,2*a-L*Y),(L+(1-L)*Y,q)]:
        u=e*Z/2
        v=e-u
        F=t*t*(h(u)*h(v)+Q-1-Fr(4,78))+tg(u)*tg(v)
        assert tuple(map(max,zip(*F)))==d
        n=len(F)
        for i,deg in enumerate(d):
            F={j:sum(F.get(j[:i]+(k,)+j[i+1:],0)*Fr(comb(j[i],k),comb(deg,k))
                      for k in range(j[i]+1)) for j in grid}
        assert len(F)==225 and min(F.values())>Fr(1,1000)
        yield dict(degrees=d,nonzero_monomials=n,verified=len(F),minimum=str(min(F.values())),index=min(F,key=F.get))

if __name__=='__main__':
    print(json.dumps(dict(seed=None,threshold28=corners(),branches=list(certify())),indent=2))

