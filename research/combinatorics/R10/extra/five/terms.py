from functools import cache
from itertools import combinations,product
from collections import Counter
from math import comb,factorial,prod
@cache
def kp(mask,n):
    # Permutation expansion of injective slot moments. Each cycle supplies 2 * mu.
    if not mask: return {():1}
    ans=Counter()
    u=mask&-mask;rest=mask^u;i=rest
    while i:
        a=i|u
        par=sum(((((a>>(2*j))&3).bit_count())%2)<<j for j in range(n))
        if par.bit_count()!=1:
            c=(-1)**i.bit_count()*factorial(i.bit_count())*2
            for term,n0 in kp(mask^a,n).items():ans[tuple(sorted((par,)+term))]+=c*n0
        i=(i-1)&rest
    return {k:v for k,v in ans.items() if v}
def terms(t):
    # 4**t * J_t
    s=Counter()
    for u in range(t+1):
        x=Counter({():prod(2*(2*j-3) for j in range(t-u))*(-1)**u})
        for j in range(u,t):
            X=Counter()
            for a,c in x.items():
                X[(0,)+a]+=c
                X[a]-=j*c
            x=X
        for U in combinations(range(t),u):
            y=sum(3<<(2*i) for i in U)
            for a,c in kp(y,t).items():
                for b,d in x.items():s[b+a]+=c*d
    return {k:v for k,v in s.items() if v}

def mu(words,t):
    return [sum((-1)**((x&z).bit_count()) for x in words)//2 for z in range(1<<t)]

def evaluate(ms,ts):
    return sum(v*prod(ms[i] for i in k) for k,v in ts.items())
if __name__=='__main__':
    t=5;ts=terms(t)
    assert len(ts)==387
    assert all(sum(i.bit_count()%2 for i in k)<=2*(t-len(k)) for k in ts)
    print(len(ts),Counter(len(k) for k in ts))
    print(Counter((len(k),sum(i.bit_count()%2 for i in k)) for k in ts))
    with open('terms.txt','w') as f:
        for k,v in sorted(ts.items()):print(v,*k,*[32]*(t-len(k)),file=f)
