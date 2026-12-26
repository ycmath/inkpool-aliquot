"""Independent finite checks for Theorem 5 using disjoint edge convolution."""
import json
from itertools import combinations
from math import factorial,comb

def step(r, state, flip):
    edges=[]
    def sign(i):return 1 if i<r//2 else -1
    for a,b in combinations(range(r),2):
        if (a in flip)!=(b in flip):
            edges.append((1<<a|1<<b,sign(a)*sign(b)))
    new={}
    for mask,value in state.items():
        for pair,c in edges:
            if not (pair&mask):
                nxt=pair|mask
                new[nxt]=new.get(nxt,0)+value*c
    return new

def check(r,k):
    q,p=r.bit_length()-1,r//4
    U=set(range(p))|set(range(r//2,r//2+p))
    X={0,r//2}
    d={0:1}
    rows=[]
    for s in range(1,r//2+1):
        l=s//2
        if s%2:
            z=sum(step(r,d,X).values())
            want=-4*(p-1)*factorial(2*l)**2*comb(p-2,l-1)*comb(p,l) if s>1 else 0
        d=step(r,d,U)
        if s%2==0:
            z=sum(d.values())
            want=factorial(s)**2*comb(p,l)**2
        assert z==want and (z!=0)==(s>=2)
        if s>1:
            m=r-s
            cap=1-m+sum(min(1<<i,m) for i in range(k))+q*r-2*s-1
            rows.append(dict(r=r,k=k,order=s,last_cap=cap,mixed_matching_sum=z))
    return rows
if __name__=='__main__':
    if not __debug__: raise ValueError('enable assertions')
    print(json.dumps([row for r,k in [(4,2),(8,17),(16,5)] for row in check(r,k)],indent=2))
