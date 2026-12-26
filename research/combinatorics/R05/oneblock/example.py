"""Independent exact enumeration with signed diagonal pairs plus four colours."""
import json
from itertools import combinations
from collections import Counter
from functools import cache
from math import comb,perm
from fractions import Fraction as Q

@cache
def avoid(n,p,k):
    # Injections of p slots into n colours avoiding k disjoint forbidden positions.
    if p>n:return 0
    assert 0<=k<=min(n,p)
    return sum((-1)**i*comb(k,i)*perm(n-i,p-i) for i in range(k+1))

@cache
def finish(n,t,u,v):
    z=0
    for i in range(t+1): # diagonal reversed in both slots
        for j in range(t-i+1): # positive slot reversed only
            for k in range(t-i-j+1): # negative slot reversed only
                r=t-i-j-k
                coeff=comb(t,i)*comb(t-i,j)*comb(t-i-j,k)
                for a in range(u+1): # positive-only rows reversed
                    for b in range(v+1): # negative-only rows reversed
                        F=avoid(n-i-k-b,r+k+u-a,r+u-a)
                        G=avoid(n-i-j-a,r+j+v-b,r+v-b)
                        z+=coeff*comb(u,a)*comb(v,b)*F*G
    return z

def pos(i):
    return (0,1+i%3)

@cache
def count(m, labels=None):
    n=m-2
    dp={(0,0,0,0):1}
    for i in (range(n) if labels is None else labels):
        ap=pos(i)
        am=tuple(c for c in range(4) if c not in ap)
        nxt=Counter()
        for (used,t,u,v),freq in dp.items():
            for p in (0,)+tuple(1<<c for c in ap):
                for q in (0,)+tuple(1<<c for c in am):
                    if used&(p|q):continue
                    key=used|p|q,t+(not p and not q),u+(not p and bool(q)),v+(bool(p) and not q)
                    nxt[key]+=freq
        dp=nxt
    return sum(c*finish(n,t,u,v) for (_,t,u,v),c in dp.items())

def direct(m):
    n=m-2
    dp={0:1}
    for i in range(n):
        A=set(pos(i))|{4+2*j+(j==i) for j in range(n)}
        E=[(1<<a)|(1<<b) for a in A for b in set(range(2*m))-A]
        nxt=Counter()
        for e in E:
            for k,c in dp.items():
                if not e&k:nxt[e|k]+=c
        dp=nxt
    return sum(dp.values())

def measurements(m):
    n=m-2
    F=count(m)
    if m<=8:assert F==direct(m)
    S=sum(2*d*(m-d) for i,j in combinations(range(n),2) for d in [2+int(i%3!=j%3)])
    H3=0
    for i,j,k in combinations(range(n),3):
        a,b,c=[m-6+2*(p%3==q%3) for p,q in ((i,j),(j,k),(k,i))]
        det=m**3+2*a*b*c-m*(a*a+b*b+c*c)
        K=Q(det,2)-4*(len({i%3,j%3,k%3})==3)
        gram=K/(m*m*(m-1)**2*(m-2))
        triple_count=count(m,tuple(sorted(x%3 for x in (i,j,k))))
        S3=sum((m*m-z*z)//2 for z in (a,b,c))
        literal=Q(S3,m*m*(m-1))-(m-2)*(1-Q(triple_count,perm(m,3)**2))
        assert literal==gram
        H3+=literal
    scale=perm(m,n)**2
    X=Q(F,scale)
    pair=Q(1)-Q(S,m*m*(m-1)*(m-n+1))
    triple=pair+H3/(m-n+1)
    assert pair<triple<=X
    return dict(m=m,s=n,F=F,aligned=scale,S=S,sum_H3=str(H3),retained=str(X),pair_lower=str(pair),
                triple_lower=str(triple),decimal=[format(float(q),'.9f') for q in (pair,triple,X)])

if __name__=='__main__':
    assert __debug__
    print(json.dumps([measurements(m) for m in (5,6,7,8,45)], indent=2))
