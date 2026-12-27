"""Enumerate single report subsets, including the two endpoints."""
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")

def memory(d,t):
    n=4*d
    def mid(x):
        return x ^ 1 if x%4<2 and t[x//4] else x
    def end(x):
        return x ^ 1 if x%4<2 else x
    b=[(x%2,mid(x)%2) for x in range(n)]
    while True:
        table={}
        keys=[(b[x],b[(x+1)%n],b[x-1],b[end(x)]) for x in range(n)]
        a=[table.setdefault(k,len(table)) for k in keys]
        if a==b:
            return len(table)
        b=a

def verify():
    count=0
    for d in range(1,13):
        best=[4*d+1]*(d+1)
        for t in product((0,1),repeat=d):
            p=next(k for k in range(1,d+1) if t[k:]+t[:k]==t)
            m=memory(d,t)
            assert m==4*p
            best[sum(t)]=min(best[sum(t)],m)
            count+=1
        assert best==[4*d//gcd(d,j) for j in range(d+1)]
        print(d,best)
    print('checked',count)

if __name__=="__main__":
    verify()
