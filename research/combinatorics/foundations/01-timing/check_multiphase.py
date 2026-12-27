"""Exact tests for prescribed reports between component swaps."""
from itertools import permutations,combinations
from math import gcd,lcm

if not __debug__:
    raise RuntimeError("Enable assertions")

def memory(d,subsets):
    n=4*d
    b=[(x%2,*(int(x%4<2 and x//4 in s) for s in subsets)) for x in range(n)]
    while True:
        table={}
        keys=[(b[x],b[(x+1)%n],b[x-1],b[x^1 if x%4<2 else x]) for x in range(n)]
        a=[table.setdefault(k,len(table)) for k in keys]
        if a==b:
            return len(table)
        b=a

def period(d,s):
    return next(k for k in range(1,d+1) if all((x+k)%d in s for x in s))

def verify(limit=6):
    count=0
    for d in range(1,limit+1):
        for r in range(d):
            for J in combinations(range(1,d),r):
                best=4*d+1
                for order in permutations(range(d)):
                    S=[set(order[:j]) for j in J]
                    m=memory(d,S)
                    assert m==4*lcm(*(period(d,s) for s in S))
                    best=min(best,m)
                    count+=1
                assert best==4*d//gcd(d,*J)
        print(d,'cumulative cases',count)
    print("PASS")

if __name__=='__main__':
    verify()
