from itertools import combinations
from functools import lru_cache
from math import log2
def plus(d,j,v):
    if v: d[j]=d.get(j,0)+v
def combine(L,R,m=6):
    d={}
    for (i,c),v in L.items():
        for (j,e),w in R.items():
            if i+j<=m:plus(d,(i+j,c+e+int((i==0)!=(j==0))),v*w)
    return d
@lru_cache(None)
def forced(k,h=-1):
    if k==0: return {(0,0):1,(1,0):1} if h<0 else {(1,0):1}
    if k==h: return combine(forced(k-1,0),forced(k-1,0))
    return combine(forced(k-1,h),forced(k-1))
