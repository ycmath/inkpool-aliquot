"""Deterministic illustrations of TOP.md. These examples are not used by the proof."""
import json
from math import comb, perm, factorial
from itertools import permutations, combinations
from collections import Counter
from fractions import Fraction as Q

def fall(x,j):
    ans=1
    for i in range(j):ans*=x-i
    return ans

def f(x,j):return Q(fall(x,j)) if j>=0 else Q(1,fall(x-j,-j))
def diff(fun,k,x):return sum((-1)**(k-i)*comb(k,i)*fun(x+i) for i in range(k+1))
def phi(k,d):
    v=sum(2*j*(k*k-j*j)*Q(fall(d,j-1),fall(d+j+1,j)) for j in range(1,k))
    assert v==k*k-(d+1)*(1-Q(comb(2*d,d+k),comb(2*d,d)))
    return v
def psi(r,d):
    v=sum((2*j+1)*(r*(r+1)-j*(j+1))*Q(fall(d,j),fall(d+j+1,j)) for j in range(1,r))
    assert v==d*(r*(r+1)-(d+1)*(1-Q(fall(d-1,r),fall(d+r,r))))
    return v

def check(rows,n,b):
    t=len(rows); c=n-b
    assert t in (n-1,n) and all(x.bit_count()==b and x<1<<n for x in rows)
    D1=sum((x&~y).bit_count() for x,y in combinations(rows,2))
    D2=sum((x&~y).bit_count()**2 for x,y in combinations(rows,2))
    C=D=Z=0
    for x,y,z in combinations(rows,3):
        u,v,w=[(a^e).bit_count() for a,e in combinations((x,y,z),2)]
        zz=b-(x^y^z).bit_count(); Z+=zz
        C+=2*(u*v+u*w+v*w)-u*u-v*v-w*w
        D+=u*v*w+zz*zz

    # Direct count of injections independently of the permutation identity.
    dp=Counter({(0,0):1})
    for x in rows:
        dest=Counter()
        P=[1<<i for i in range(n) if x>>i&1]
        N=[1<<i for i in range(n) if not x>>i&1]
        for (used,p),count in dp.items():
            for col in P:
                if not col&used:
                    dest[col|used,p+1]+=count
                    for y in N:
                        if not y&used:dest[col|y|used,p+1]+=count
            for col in N:
                if not col&used:dest[col|used,p]+=count
        dp=dest
    U=Counter()
    for (used,p),count in dp.items():U[p,used.bit_count()-p]+=count

    K=Counter(); R=Counter()
    for pi in permutations(range(n)):
        X=[x>>a&1 for x,a in zip(rows,pi)]
        l=sum(X)-b
        if t==n:K[abs(l)]+=2
        else:
            R[max(l,-l-1)]+=1
            for x,y in zip(rows,X):
                spare=x>>pi[-1]&1
                if y!=spare:K[abs(l+spare)]+=1
    corr=Q(3*(c-b)*Z,perm(n,4)) if t==n-1 else Q(0)
    values=[]
    for d in range(2+c+n-t):
        V=sum(w*f(d,b-p)*f(d,c-q) for (p,q),w in U.items())
        W=(d+1)*(V-diff(lambda m:fall(m,b)*fall(m,c),t,d))
        W+=2*diff(lambda m:(m*D1-D2)*fall(m-1,b-1)*fall(m-2,c-2),t-2,d+2)
        W-=diff(lambda m:(Q(m*C,2)-D)*fall(m-2,b-2)*fall(m-3,c-3),t-3,d+3)
        e=sum(cnt*phi(k,d) for k,cnt in K.items())/Q(2*factorial(n))
        e+=sum(cnt*psi(r,d) for r,cnt in R.items())/Q(factorial(n))
        assert W/factorial(n)==e+corr,(rows,d,W,e,corr)
        values.append(2*fall(d+c,c)*W)
    N=[diff(lambda k:values[k],i,0) for i in range(len(values))]
    if corr>=0:assert min(N)>=0
    return dict(n=n,b=b,t=t,masks=rows,correction=str(corr),scaled_newton=[int(v) for v in N])
def main():
    samples=[(5,2,[20,9,24,6,17]),(6,3,[50,13,22,41,44,19]),(6,2,[20,9,36,9,48,33]),
             (7,2,[9,65,9,80,9,72,18]),(7,3,[76,67,11,49,49,37,7]),
             (8,4,[15,23,51,85,153,105,170,240]),(8,2,[3,5,9,17,33,65,129,3])]
    tests=[check(rows[:t],n,b) for n,b,rows in samples for t in (n-1,n)]
    print(json.dumps(dict(mode="deterministic illustrative identities",seed=None,
        slack="all integers from 0 through 1+c+n-t",output="top_checks.json",tests=tests),indent=2))
if __name__=='__main__':
    assert __debug__
    main()
