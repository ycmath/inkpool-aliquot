"""Independent integer checks of the mixed curvature formula."""
from functools import cache
from math import factorial, comb
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import json

def F(r,words):
    f=[0]*(1<<(2*r));f[0]=1
    for w in words:
        slots=sum(1<<(2*j+(w>>j&1)) for j in range(r))
        for x in range(len(f)-1,-1,-1):
            if f[x]:
                rem=slots&~x
                while rem:
                    i=rem&-rem;rem^=i
                    f[x+i]+=f[x]
    return f[-1]

def chi(a,x):
    return (-1)**((a&x).bit_count())

def definite(M):
    # Fraction-free symmetric elimination with exact positive pivots.
    M=[list(row) for row in M]
    prev=1
    piv=[]
    while M:
        a=M[0][0]; assert a>0
        piv.append(a)
        B=[]
        for row in M[1:]:
            r=[]
            for j in range(1,len(M)):
                p=a*row[j]-row[0]*M[0][j]
                assert p%prev==0
                r.append(p//prev)
            B.append(r)
        M=B
        prev=a
    return piv

def test(t,r,extra,modes):
    s=t+r
    table=tuple(range(1<<s))+extra
    words=tuple(range(1<<r))
    assert all(sum(chi(1<<i,x)for x in table)==0 for i in range(s))
    @cache
    def K(y,z):
        p=[w>>t for w in table]
        for v in (y,z):
            for _ in range(t):p.remove(v)
        return F(r,p)
    cuts=[]
    group=range(1<<(r-1))
    comp=(1<<r)-1
    for eps in (1,-1):
        mat=[[eps*sum(e*f*K(min(i,j),max(i,j)) for e,i in ((1,y),(eps,comp^y))
                      for f,j in ((1,z),(eps,comp^z))) for y in group] for z in group]
        piv=definite(mat)
        cuts.append(dict(parity=eps,order=len(piv),first_pivot=piv[0],det=piv[-1]))
    directions=[]
    mid=F(s,table)
    for a in modes:
        alpha=[chi(a,w)for w in words]
        shifts=[]
        for side in (-1,1):
            moved=extra+tuple(x for x in range(1<<s)
                              for _ in range(1+side*alpha[x>>t]*chi((1<<t)-1,x)))
            assert len(moved)==len(table)
            assert all(sum(chi(1<<i,x) for x in moved)==0 for i in range(s))
            shifts.append(F(s,moved))
        b=sum(alpha[y]*alpha[z]*K(min(y,z),max(y,z)) for y in words for z in words)
        pred=(-2)**t*factorial(t-1)**2*b
        assert pred==sum(shifts)-2*mid
        assert pred*(-1)**(t+a.bit_count())>0
        directions.append(dict(mask=a,counts=[shifts[0],mid,shifts[1]],second=pred))
    for y,z in combinations(words,2):
        q=[]
        for j in range(2*t+1):
            p=[w>>t for w in table]
            for i in range(2*t):p.remove(y if i<j else z)
            q.append(F(r,p))
        assert all(b*b>=a*c for a,b,c in zip(q,q[1:],q[2:]))
    return dict(t=t,r=r,n=len(table),extra=extra,forms=cuts,
                pair_logconcavity_tests=comb(1<<r,2)*(2*t-1),directions=directions)
if __name__=='__main__':
    cases=[(2,1,(),[0,1]),(2,2,(),range(4)),(2,3,(0,12,20,24,3,15,23,27),[0,1,3,7]),
           (2,4,(0,12,52,56,3,15,55,59),[1,3,7,15]),(3,2,(0,31)*2,[0,1,3]),
           (3,3,(0,24,40,48,7,31,47,55),[1,3,7]),(4,2,(),[1,2,3]),(5,1,(),[0,1])]
    print(json.dumps([test(*c)for c in cases],indent=1))
