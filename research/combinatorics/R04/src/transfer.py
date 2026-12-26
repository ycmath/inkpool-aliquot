"""A weighted path and cycle formula for arbitrary pairings of balanced colors."""
from collections import Counter
from itertools import combinations,permutations,product
from functools import cache
from math import comb,perm,prod,factorial
from fractions import Fraction as Q
import json

def matprod(a,b):
    return (a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],
            a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3])

def weighted(cols,pairs):
    s=len(cols); m=len(pairs)
    assert sorted(u for pair in pairs for u in pair)==list(range(2*m))
    assert all(len(x)==m for x in cols)
    P=list(permutations(range(m),s))
    M={(i,u,v):tuple(int((pairs[u][a] in cols[i])!=(pairs[v][1-b] in cols[i]))
                     for a,b in product(range(2),repeat=2))
        for i in range(s) for u,v in product(range(m),repeat=2)}
    hist=Counter()
    for alpha in P:
        out={u:i for i,u in enumerate(alpha)}
        for beta in P:
            seen=0
            top=1
            c=0
            for phase in range(2):
                for u in alpha:
                    if (not phase and u in beta) or seen>>u&1:continue
                    v=u
                    A=(1,0,0,1)
                    while v in out and not (seen>>v&1):
                        seen|=1<<v
                        i=out[v];w=beta[i]
                        A=matprod(A,M[i,v,w]);v=w
                    assert (v==u)==bool(phase)
                    c+=1
                    top*=A[0]+A[3] if phase else sum(A)
            hist[Q(top,2**c)]+=1
    assert sum(hist.values())==perm(m,s)**2
    return sum(x*n for x,n in hist.items()),{str(q):hist[q] for q in sorted(hist)}

def direct(cols,m):
    edges=[[(1<<u)|(1<<v) for u in a for v in set(range(2*m))-a] for a in cols]
    @cache
    def F(i,used):
        if i==len(cols):return 1
        return sum(F(i+1,used|e) for e in edges[i] if not used&e)
    return F(0,0)

def star(m,indices):
    n=Counter(indices);s=len(indices);d=m-s
    e=[1]+[0]*s
    for a in n.values():
        for i in range(s,0,-1):e[i]+=a*e[i-1]
    val=0
    for r in range(s+1):
        c=sum((-1)**(r-t)*comb(r,t)*comb(2*d,d+1-t) for t in range(r+1) if 0<=d+1-t<=2*d)
        val+=factorial(m+1-r)*e[r]*c
    return Q(factorial(m-1)*val,factorial(2*d))

def partitions(n,k):
    if n==0:yield ()
    for j in range(min(n,k),0,-1):
        for rest in partitions(n-j,j):yield (j,)+rest

def main():
    assert __debug__
    summary=[]
    for m in (3,4,5):
        ps=[[(j,j+m) for j in range(m)],[(2*j,2*j+1) for j in range(m)]]
        for s in range(2,m+1):
            for mult in partitions(s,s):
                ids=[v for v,r in enumerate(mult) for _ in range(r)]
                cols=[set(range(m-1))|{m-1+v} for v in ids]
                true=direct(cols,m)
                assert true==star(m,ids)
                h=[]
                for pairs in ps:
                    f,hist=weighted(cols,pairs)
                    assert f==true
                    h.append(hist)
                summary.append(dict(m=m,multiplicities=mult,F=true,weight_histograms=h))
    print(json.dumps(dict(star_profiles=len(summary),pairing_checks=len(summary)*2,records=summary),indent=2))
if __name__=='__main__':main()
