"""Path tile certificate. Python standard library, exact rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

def tr(A):
    return list(map(list, zip(*A)))

def dot(u,v):
    assert len(u)==len(v)
    return sum(x*y for x,y in zip(u,v))

def mm(A,B):
    C=tr(B)
    return [[dot(u,v) for v in C] for u in A]

def sub(A,B):
    assert len(A)==len(B) and len(A[0])==len(B[0])
    return [[x-y for x,y in zip(u,v)] for u,v in zip(A,B)]

def sel(A,T):
    return [A[z] for z in T]

def inv(A):
    n=len(A)
    R=[list(map(F,r))+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        k=next(k for k in range(j,n) if R[k][j])
        R[j],R[k]=R[k],R[j]
        R[j]=[a/R[j][j] for a in R[j]]
        for i in range(n):
            if i!=j:
                R[i]=[a-R[i][j]*b for a,b in zip(R[i],R[j])]
    return [r[n:] for r in R]

def plus(A):
    return mm(tr(A),inv(mm(A,tr(A))))

def residual(U,V,T):
    return sub(V,mm(mm(U,plus(sel(U,T))),sel(V,T)))

def mon(k):
    return [[prod(1-2*((z>>i)&1) for i in I)
             for I in combinations(range(6),k)] for z in range(32)]

def main():
    Y,P,Q,R,S=map(mon,range(1,6))
    W=[[1]+row for row in P]
    T=[0,1,3,7]
    G=[2,5]
    H=residual(Y,Q,T)
    E=residual(Y,S,T)
    Z=residual(W,R,T+G)
    U,V=sel(H,G),sel(E,G)
    assert mm(U,tr(U))==[[64,-16],[-16,64]]
    assert mm(V,tr(V))==[[64,-48],[-48,64]]
    assert max(F(64+s*48,64+s*16) for s in [1,-1])==F(7,5)
    D=mm(plus(U),V)
    J=sub(E,mm(H,D))
    a=[11,-2,-1,1,1,1,-2,0,0,0,-1,-1,-1,-2,-2,-2]
    g=[F(sum(x),4) for x in tr(sel(P,T))]
    score=[dot(g,r) for r in P]
    print("z  gap  lambda  H2  Z2  J2  squared_slack")
    for z in range(32):
        gap=min(sel(score,T))-score[z]
        L=dot(W[z],a)
        if z in T:
            assert L==0
        else:
            assert gap>=2 and L<=4+2*gap
        h,r,j=[dot(M[z],M[z]) for M in (H,Z,J)]
        slack=L**2-h-F(3,10)*r-F(7,10)*j
        assert L>=0 and slack>=0
        print(z,gap,L,h,r,j,slack)
    c4=F(5,12)/(8-2/F(3,10))
    c5=F(15,36)/(8-2-2*F(7,5)-2/F(7,10))
    assert (c4,c5)==(F(5,16),F(175,144))
    poly=lambda t:24+2*(2-F(4,3)*t)**2+(F(2,3)+c4+c5)*t*t
    assert poly(0)==32 and poly(1)<32
    print("convex endpoints",poly(0),poly(1))
if __name__=="__main__":
    main()
