"""Direct slot recursion for the corrected gap and sparse face moves."""
import json
from math import perm
from fractions import Fraction as Q
from itertools import combinations

def F(s,words):
    w=[0]*(1<<(2*s));w[0]=1
    for x in words:
        v=sum(1<<(2*i+((x>>i)&1)) for i in range(s))
        for t in range(len(w)-1,0,-1):
            if t.bit_count()>len(words):continue
            z=v&t
            while z:
                b=z&-z;z-=b;w[t]+=w[t-b]
    return w[-1]

def H(J,P):
    m=len(P)//2
    q=[sum(((x>>i)&1)<<j for j,i in enumerate(J)) for x in P]
    a=0
    for i,j in combinations(range(len(J)),2):
        d=sum((x>>i)&1 and not ((x>>j)&1) for x in q)
        a+=2*d*(m-d)
    return Q(a,m*m*(m-1))-(m-len(J)+1)*(1-Q(F(len(J),q),perm(m,len(J))**2))

def G(s,P):
    assert len(P)%2==0
    assert all(sum((x>>i)&1 for x in P)*2==len(P) for i in range(s))
    return H(tuple(range(s)),P)-sum(H(J,P) for J in combinations(range(s),3))

def step(s,X,U):
    W=[tuple(x for x in range(1<<s) for _ in range(X[x]+d*U[x])) for d in (-1,0,1)]
    a,b,c=(G(s,P) for P in W)
    return dict(central=str(b),left=str(a),right=str(c),matchings=[F(s,v) for v in W]),a+c-2*b

def face(t,m,rows):
    # Every row has m ones, and the leading face of size 2^t is all positive (zero bit).
    n=2*m;r=len(rows);s=t+r
    assert all(len(row)==m and min(row)>=2**t for row in rows)
    W=[(x%(1<<t))+sum((x in row)<<(t+i) for i,row in enumerate(rows)) for x in range(n)]
    # m is a multiple of 2^(t-1) in some cases only. Rebalance the varying rows.
    for i in range(t):
        j=1<<i
        for k in range(1<<t,n): W[k]=(W[k]&~j) | (j if k-(1<<t)<m-(1<<(t-1)) else 0)
    X=[W.count(x) for x in range(1<<s)]
    U=[(-1)**x.bit_count() if x<1<<t else 0 for x in range(1<<s)]
    a,d2=step(s,X,U)
    M=m*m*(m-1)**2*(m-2)
    outside=F(r,[x>>t for x in W[2*t:]])
    ratio=Q(outside,perm(m-t,r)**2)
    if t==2:
        z=4*r-(m-s+1)*(m-2)*(1-ratio)
        assert d2*M==4*z
        if r==2:
            b=m-2;d=len(rows[0]-rows[1])
            assert z==Q(12-2*d*(b-8-d),b*(b-1))
    if t==3:
        z=1-Q(m-s+1,m-2)*ratio
        assert d2*M==32*z and z>=Q(r,m-2)
    return dict(t=t,m=m,rows=[sorted(c) for c in rows],crossing_count=outside,
                curvature=str(d2),**a)

def example(m):
    s=4
    X=[m-4 if i in (0,15) else int(i.bit_count() in (1,3)) for i in range(16)]
    U=[(-1)**i.bit_count()*(2-i.bit_count()) for i in range(16)]
    a,d2=step(s,X,U)
    raw=Q(perm(m,4)**2,m-3)*d2
    assert raw==16*(4*(4*m+3)-(32*(m-4)+32))
    assert (raw<0)==(m>=7)
    return dict(m=m,words=X,move=U,curvature=str(d2),raw=str(raw),**a)

def main():
    reports=[]
    for m,d in [(8,0),(9,1),(15,2),(16,2),(16,5),(16,12),(66,1),(66,31)]:
        reports.append(face(2,m,[set(range(4,m+4)),set(range(4+d,m+4+d))]))
    for m in (8,13,18):
        reports.append(face(3,m,[set(range(8,m+8))]))
    for m in (10,14):
        reports.append(face(3,m,[set(range(8,m+8)),set(range(10,m+10))]))
    for m,d in [(10,2),(17,4),(146,12)]:
        reports.append(face(2,m,[set(range(4+i*d,m+4+i*d)) for i in range(3)]))
    print(json.dumps(dict(faces=reports,joint=[example(m) for m in (6,7,8,12)]),indent=1))
if __name__=='__main__':main()
