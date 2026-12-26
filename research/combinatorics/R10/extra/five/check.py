"""Additional checks. No randomness. Does not replace the finite proof certificate."""
from terms import terms,mu,evaluate
from itertools import combinations,product
from math import perm,prod
from functools import cache
import json
assert __debug__
ts=terms(5)
A=[bytes(map(int,l.split())) for l in open('atoms.txt')]

def direct(words):
    F=[0]*1024
    F[0]=1
    for x in words:
        sl=[1<<(2*i+((x>>i)&1)) for i in range(5)]
        for k in range(1023,0,-1):
            F[k]+=sum(F[k-i] for i in sl if i&k)
    m=len(words)//2
    if m<5:return 0
    return sum((-1)**(5-j)*perm(m-j,5-j)*perm(m-j+1,5-j)*
            sum(F[sum(3<<(2*i) for i in c)] for c in combinations(range(5),j)) for j in range(6))

@cache
def J(blocks):
    W=sum((list(A[i]) for i in blocks),[])
    x=evaluate(mu(W,5),ts)
    assert x%1024==0
    return x//1024

@cache
def L(b):
    return sum((-1)**(len(b)-k)*J(c) for k in range(len(b)+1) for c in combinations(b,k))

def residual(i,j,k,l):
    return (3*L(tuple(sorted((i,j,k,l))))
        -sum(L(tuple(sorted((j,min(x,31-x),k,l)))) for x in A[i])
        -sum(L(tuple(sorted((i,min(x,31-x),k,l)))) for x in A[j]))

def audit(b):
    v=0
    for r,s in combinations(range(4),2):
        i,j=b[r],b[s]
        p,q=(b[u] for u in range(4) if u!=r and u!=s)
        v+=sum(residual(i,j,min(x,31-x),min(y,31-y)) for x in A[p] for y in A[q])
    # Each pair residual is 3 times its pair correction plus its two singleton terms.
    assert v==12*L(tuple(sorted(b)))
    return v//12

if __name__=='__main__':
    # fixed indices spanning all five masses
    reps=[0,16,37,216,300,750,1400,1534,2026,2700,2872]
    cases=[]
    for i,a in enumerate(reps):
        b=(a,reps[(i+5)%11],reps[-i-1],(7*i+1)%16)
        cases.extend([b[:j] for j in range(1,5)])
    cases.extend((0,0,0,0,i) for i in range(16))
    cases.extend((0,1,2,3,i) for i in range(16))
    for b in cases:
        assert direct(b''.join(A[j] for j in b))==J(b)
    checks=[dict(blocks=b,mixed=audit(b)) for b in cases if len(b)==4]
    print(json.dumps(dict(seed=None,status="exploratory",direct_counts=len(cases),
                          residual_identities=checks),indent=2))

