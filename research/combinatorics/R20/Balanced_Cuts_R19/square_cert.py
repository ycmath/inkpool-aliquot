"""Exact row certificate for the all-square component. Run with Python 3.9+.
Deterministic enumeration. No random seed or external packages.
All objective constants are rational. All law and tangent checks are integer.
"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from math import prod

signs=(1,-1)
moments=[I for k in range(4) for I in combinations(range(6),k)]
def vals(y):
    return tuple(prod(y[i] for i in I) for I in moments)
inside=[vals((u*v,)*4+(u,v)) for u,v in product(signs, repeat=2)]
v=tuple(sum(t)//4 for t in zip(*inside))
assert all(sum(t)%4==0 for t in zip(*inside))
# Holds the four moments 1, A_0, U, V fixed. Other A_i are tested below.
def tangent(a):
    weights=[sum(x[j]*a[j] for j in (0,1,5,6)) for x in inside]
    return tuple(4*z-sum(p*w for p,w in zip(px,weights)) for z,px in zip(a,zip(*inside)))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
Tanti=[tangent(vals((-u*v,)*4+(u,v))) for u,v in product(signs,repeat=2)]
for e in Tanti:
    assert not any(e[:7]) and tuple(e[22:])==tuple(-8*x for x in v[22:])
    assert dot(e[7:22],e[7:22])==16*36

def determinant(A):
    if len(A)==1:
        return A[0][0]
    return sum((-1)**i*x*determinant([t[:i]+t[i+1:] for t in A[1:]])
               for i,x in enumerate(A[0]))

def kernel(D):
    # D has n=2..4 columns. Any nonzero (n-1)-minor proves rank >= n-1.
    n=len(D[0])
    for E in combinations(D,n-1):
        q=[(-1)**i*determinant([t[:i]+t[i+1:] for t in E]) for i in range(n)]
        if any(q):
            if all(z<0 for z in q): q=[-z for z in q]
            if min(q)>0 and all(dot(t,q)==0 for t in D):
                return q
            break
    return None

def enumerate_rays():
    columns=[]
    for s in product(signs,repeat=4):
        if len(set(s))==1: continue
        for e in signs:
            D=tuple(e*(x-s[0])//2 for x in s[1:])
            A=[tangent(vals(tuple(e*x for x in s)+(u,e*u))) for u in signs]
            columns.append((D,A))
    for n in range(2,5):
        for J in combinations(columns,n):
            D=tuple(zip(*(j[0] for j in J)))
            p=kernel(D)
            if p is None: continue
            for law in product(*(j[1] for j in J)):
                row=tuple(dot(p,t) for t in zip(*law))
                assert not any(row[:7])
                g,m=row[7:22],row[22:]
                R=-dot(g,v[7:22])
                W=-dot(m,v[22:])
                assert 6*4*sum(p)<=R<=8*4*sum(p)
                yield (F(W,R), F(dot(m,m),R**2), F(dot(g,g),R**2),
                       F(max(dot(g,t[7:22]) for t in Tanti),4*R),
                       4*(1-F(24*sum(p),R)))


charge=F(43,500)
penalty=F(4,15)
def score(row,t,k,x,y,L):
    a,b,c,d,D=row
    R=t*x
    H=-2*(a+8*y)+R*(b+4*y*a+16*y*y)
    G=R*(c+2*y*d+36*y*y)
    cap=R*min(1,((1-x)/x)**2)
    Dmin=max(0,4*(2-1/x))
    return H+L*G+(k-L)*cap+penalty*(D-Dmin)+charge*t-k*(2-3/t)

def main():
    rays=Counter(enumerate_rays())
    print("rays", sum(rays.values()), "distinct tuples", len(rays))
    assert sum(rays.values())==6512
    split=F(19,10)
    sections=[(0,F(1,40),F(9,10)),(F(1,40),F(9,200),F(3,4)),
              (F(9,200),F(3,40),F(3,5)),(F(3,40),F(3,40),0)]
    for t,k in [(split,0),(split,F(9,10)),(F(3),F(9,10))]:
        for low,high,u in sections:
            L=min(k,u)
            worst=max((score(row,t,k,x,y,L),row,x,y)
                      for row in rays for x in [F(1,2),F(4,7)] for y in {low,high})
            e,row,x,y=worst
            print('t',t,'k',k,'L',L,'y',low,high,'max',e,'at x',x,'y',y)
            assert e<0
    # Four failed alternatives, included to distinguish proof loss from an actual counterexample.
    t,k=F(3),F(9,10)
    for label,L,y,x in [('charge',k,0,F(1,2)),('penalty',k,0,F(4,7)),
                        ('anti',k,F(3,40),F(1,2)),('mass',0,0,F(1,2))]:
        def test(row):
            e=score(row,t,k,x,y,L)
            if label=='charge': e+=t*(F(35,288)-charge)
            if label=='penalty': e-=penalty*(row[-1]-max(0,4*(2-1/x)))
            return e
        loss=max(test(z) for z in rays)
        print('discarded',label,'max',loss)
        assert loss>0
    print("PASS")

if __name__=='__main__':
    main()

