"""Small direct counts, ordered slot expansion and signed sampling."""
import json,random
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product,permutations
from functools import cache
from math import prod,comb,perm,factorial as fac
assert __debug__
SEED=24122026
rng=random.Random(SEED)
def subsets(t):return (S for k in range(t+1) for S in combinations(range(t),k))
def a(r):return prod(Q(2*i-3,2) for i in range(r))
def bits(x):return x.bit_count()
def Kdirect(W,t):
    d=[1]+[0]*(4**t-1)
    for w in W:
        possible=sum(1<<(2*i+((w>>i)&1)) for i in range(t))
        for mask in range(4**t-1,0,-1):
            b=mask&possible
            while b:
                j=b&-b; b-=j
                d[mask]+=d[mask-j]
    m=len(W)//2
    vals={S:Q(d[sum(3<<(2*i) for i in S)],perm(m,len(S))**2) for S in subsets(t)}
    return perm(m,t-1)*sum((-1)**(t-len(S))*(m-len(S)+1)*v for S,v in vals.items())
def signed(W,t):
    m=len(W)//2
    @cache
    def moment(b):
        v=sum((((b>>(2*i))&1)^((b>>(2*i+1))&1))<<i for i in range(t))
        return sum((-1)**bits(w&v) for w in W)
    @cache
    def rec(b):
        if not b:return (1,1)
        first=b&-b; rest=b-first
        ans=ev=0
        x=rest
        while x:
            k=bits(x)
            c=moment(x+first)*(-1)**k*fac(k)
            if c:
                p,q=rec(rest-x)
                ans+=p*c
                if k%2:ev+=q*c
            x=(x-1)&rest
        return ans,ev
    z=[0,0]
    for S in subsets(t):
        u=len(S)
        for i,v in enumerate(rec(sum(3<<(2*j) for j in S))):
            z[i]+=a(t-u)*Q(v,(-4)**u*perm(m,u))
    return z
def anti(Y,t):return [v for y in Y for v in (y,y^(2**t-1))]
def canonical(Y,t):return tuple(sorted(min(x,(2**t-1)^x) for x in Y))
@cache
def cost(Y):
    t=len(Y)
    return Kdirect(anti(Y,t),t)
def sample(W,t):
    m=len(W)//2
    hist=Counter(canonical(W,t))
    coeff=0; neg=0
    for r in product(*[range(t+1) for i in hist]):
        if sum(r)!=t: continue
        c=Q(fac(t),perm(m,t))*prod(prod(Q(n,2)-i for i in range(j))/Q(fac(j))
                                      for n,j in zip(hist.values(),r))
        if not c:continue
        Y=tuple(x for x,j in zip(hist,r) for _ in range(j))
        coeff+=c*cost(Y)
        if c<0:neg+=1
    return coeff,neg
def two(y,z,t):
    delta=lambda w,ij: ((w>>ij[0])^(w>>ij[1]))&1
    b=sum(delta(y,ij)*delta(z,kl) for ij in combinations(range(t),2)
                  for kl in combinations(set(range(t))-set(ij),2))
    return Q(12*fac(t-4)*b,perm(t,2))
def spectral(Y):
    t=len(Y); cols=range(t)
    def f(p):return (-1)**sum((Y[j]>>p[j])&1 for j in cols)
    fs={p:f(p) for p in permutations(cols)}
    v=0
    for S in subsets(t):
        for p in permutations(S):
            h=dict(zip(S,p)); cycles=0
            seen=set()
            for i in S:
                if i not in seen:
                    cycles+=1
                    while i not in seen:
                        seen.add(i);i=h[i]
            q=[h.get(i,i) for i in cols]
            v+=a(t-len(S))*Q(sum(x*fs[tuple(g[i] for i in q)] for g,x in fs.items()),2**cycles*fac(t))
    return v
def check():
    rows=[]; two_count=0; group_count=0
    for t in (4,5,6):
        for j in range(6):
            m=t+(j%2)
            A=[rng.sample(range(2*m),m) for _ in range(t)]
            W=[sum((x in a) << i for i,a in enumerate(A)) for x in range(2*m)]
            if j<2:W=anti([rng.randrange(2**t) for _ in range(m)],t)
            if j in [2,3]:
                W=[sum(((i>>(h%2))&1 if h%3!=2 else bits(i)%2)<<h for h in range(t)) for i in range(4)]
                W+=anti([0]*(m-2),t)
            direct=Kdirect(W,t); tot,even=signed(W,t)
            assert direct==tot
            detail={}
            if j<4 and t<=5:
                e,neg=sample(W,t)
                assert e==even
                detail=dict(negative_weights=neg)
            if j<2:assert even==tot
            rows.append(dict(m=m,t=t,words=W,K=str(tot),even=str(even),odd=str(tot-even),**detail))
        for j in range(8):
            y,z=[rng.randrange(2**t) for _ in range(2)]
            Y=canonical([0]*(t-2)+[y,z],t)
            assert cost(Y)==two(y,z,t)
            two_count+=1
            if t<=5:
                Y=canonical([rng.randrange(2**t) for _ in range(t)],t)
                assert cost(Y)==spectral(Y) and cost(Y)>=0
                group_count+=1
    return dict(seed=SEED,counts=rows,two_column=two_count,group_operator=group_count)
if __name__=='__main__':print(json.dumps(check(),indent=2))
