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
def W(k,h): return {c:v for (i,c),v in forced(k,h).items() if i==6}
def Q(w,p,q,t):
    return sum(v*((c+2*p<=t)+(c+2*q<=t)-2*(c+p+q<=t)) for c,v in w.items())
def qs(k,h,T):
    w=W(k,h)
    return [Q(w,p,q,T-12) for p,q in [(2,3),(3,4),(2,4)]]
def join_dp(L,R):
    nxt={}
    for a,lp in L.items():
        for b,rp in R.items():
            if a&b:continue
            d=nxt.setdefault(a|b,{})
            t=int(not a or not b) if a or b else 0
            for c,v in lp.items():
                for e,w in rp.items():plus(d,c+e+t,v*w)
    return nxt
def cell(seq):
    if len(seq)==1:return {0:{0:1},1<<seq[0]:{0:1}}
    h=len(seq)//2
    return join_dp(cell(seq[:h]),cell(seq[h:]))
def power(dp,k):
    for _ in range(k):dp=join_dp(dp,dp)
    return dp
