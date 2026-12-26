"""Exact stress tests for Sections 11-19. Standard library only. No RNG."""
from fractions import Fraction as F
from math import comb, perm, sqrt
from itertools import combinations
from collections import Counter
import json

def kernel(b,j):
    if j>b:return F(0)
    return F(perm(b,j),perm(b+j,j))

def stars(m,b,blocks):
    # Each block has n rows with r defect colors per half. Distinct blocks
    # use disjoint colors. Either n=1 or r=1. All other rows equal reference.
    s=m-b
    assert sum(n for n,r in blocks)<=s and sum(r for n,r in blocks)<=m
    rows=[(s-sum(n for n,r in blocks),0)]+blocks
    D=Counter({(0,0,0):1})
    for n,r in blocks:
        assert n==1 or r==1
        U=Counter({(0,0,0):1,(1,0,1):n*r,(0,1,-1):n*r,
                   (1,0,0):-n*r,(0,1,0):-n*r,(2,0,1):-n*r*(r-1),
                   (0,2,-1):-n*r*(r-1),(1,1,0):2*n*r*r+2*n*(n-1),
                   (1,1,1):-n*(n-1),(1,1,-1):-n*(n-1)})
        V=Counter()
        for (x,y,z),h in D.items():
            for (p,q,j),v in U.items():
                if v:V[x+p,y+q,z+j]+=h*v
        D=V
    coeff=Counter()
    for (p,q,j),v in D.items():
        coeff[p+q]+=v*kernel(b,abs(j))/(perm(m,p)*perm(m,q))
    f=sum(coeff.values())
    Q=sum(F(2*(r+t)*(m-r-t)*n*k,m*m*(m-1)) for (n,r),(k,t) in combinations(rows,2))
    T=F(0)
    for (n,r),(k,t),(l,u) in combinations(rows,3):
        x,y,z=(1-F(2*a,m) for a in (r+t,t+u,r+u))
        T+=F(n*k*l*m,2*(m-1)**2*(m-2))*(1+2*x*y*z-x*x-y*y-z*z)
    G=Q+(b+1)*(f-1)-T
    assert 0<f<=1 and G>0
    R=sum(n*r for n,r in blocks)
    tau=F(R,m)
    def M(j):return sum(n*F(r,m)**j+r*F(n,m)**j for n,r in blocks)
    M2,M3,M4=map(M,(2,3,4))
    C=m*m*(tau*tau-M2+F(R,m*m))
    residue=Q+(b+1)*(coeff[1]+coeff[2])-6*C/((b+2)*perm(m,2))
    assert -4*C/(m**2*(m-1))<=residue<=0
    assert 0<=T<=6*s*C/(m*(m-1)**2*(m-2))
    out=dict(m=m,b=b,blocks=blocks,G=str(G),C=int(C),f3=str(coeff[3]),f4=str(coeff[4]),bG6=float(b*G/6))
    if len(blocks)==2 and blocks[-1]==(1,1):
        L=R-1
        out["last_ratio"]=float(G/F(12*L*(m-L),(b+2)*m**3))
    else:
        rhs=(tau-M2)**2-M2+2*M3-M4
        out["moment"]=float(rhs)
        out["moment_ratio"]=float(b*G/(6*rhs))
        out["cubic_error"]=float(b*b*coeff[3]-12*(M3-tau*M2))
        out["quartic_error"]=float(b*b*coeff[4]-6*(M2*M2-M4))
    return out

def two_types(n,b,m):
    # First n copies of a cut of distance r to the reference. The n draws
    # on the two sides have independent hypergeometric counts.
    s=m-b
    r=m//4
    w=[comb(r,j)*comb(m-r,n-j) for j in range(n+1)]
    assert sum(w)==comb(m,n)
    H=m-n
    u=F(1); value=F(0)
    for j in range(min(n,b)+1):
        prob=F((1 if j==0 else 2)*sum(p*q for p,q in zip(w,w[j:])),comb(m,n)**2)
        value+=prob*u
        if j<min(n,b):u*=F((H+j+1)*(b-j),(H-j)*(b+j+1))
    Q=F(2*r*(m-r)*n*(s-n),m*m*(m-1))
    G=Q+(b+1)*(value-1)
    V=2*(F(n*r,m)-n*F(r,m)**2-r*F(n,m)**2)
    assert G>0 and 0<value<=1
    return dict(n=n,m=m,b=b,r=r,V=str(V),f=float(value),G=float(G),bG6=float(b*G/6),
                f_minus_prediction=float(value)-1/sqrt(1+2*float(V/b)),
                f_squared_prediction_error=str(value**2*(1+2*V/b)-1))

def run():
    small=[]
    for k in [8,16,32,64,128,256,512,1024]:
        m=k*k
        for b in [0,k]:
            for first in [(1,m//3),(m//3,1)]:
                small.append(stars(m,b,[first,(1,1)]))
    fixed=[stars(k*k,k,[(k*k//4,1),(1,k*k//6),(k*k//8,1)]) for k in (8,16,32,64,128,256,512,1024)]
    for group in [small[-4:],fixed[-1:]]:
        for a in group:assert abs(a.get("last_ratio",a.get("moment_ratio"))-1)<0.02
    big=[two_types(k,k,k*k) for k in [8,16,32,64,128,256]]
    return dict(config=dict(seed=None,arithmetic="integer and Fraction, floats for display and 2% diagnostics",status="exploratory"),
                bounded_mass=fixed,last_defect=small,comparable_mass=big)
if __name__=="__main__":
    assert __debug__
    print(json.dumps(run(),indent=2))

