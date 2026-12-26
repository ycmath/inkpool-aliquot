"""Integer certificate for the five- and six-cell comparison, Python 3.10+."""
from functools import lru_cache
from itertools import combinations, permutations
from fractions import Fraction
from math import comb
import json

E = [sum(1 << i for i in e) for e in combinations(range(8), 2)]
# Evaluating cost polynomials at base 4096 loses no coefficients.
# The unweighted counts are 28*15*6 = 2520 and at most 6*28*6 = 1008.
# Multiplying by 1+z+...+z^12 yields the CDF in digits 0..12.
z = 4096
def prefix(a):
    return a*((z**13-1)//(z-1))

def cdf(a, t):
    return (a >> (12*t)) & 4095

def five():
    C = sorted({tuple(1+(u[i]^u[j]).bit_length() for i,j in combinations(range(8),2))
                for u in permutations(range(8))})
    assert len(C) == 315
    P = [[z**a for a in row] for row in C]
    v = [0,0,2*z**2+4*z**3,2*z**2+4*z**4,2*z**3+4*z**4]
    # G[i,j] is the part of the ordered (triple at i, pair at j) polynomial
    # left after dropping terms independent of both layouts.
    G = [[prefix(sum(v[a]*w for a,w in zip(i,j))) for j in P] for i in C]
    L = [[sum(a!=b for a,b in zip(i,j)) for j in C] for i in C]
    # Cost polynomial of three mutually disjoint pairs, first cell fixed.
    H = [[sum(w for e,w in zip(E,P[0]) if not (e & (f|g))) if not (f&g) else 0
          for g in E] for f in E]
    J = [[sum(x*y for x,y in zip(row,h)) for h in H] for row in P]
    base = prefix(sum(x*y for x,y in zip(P[0],J[0])))
    beta = {12:0,13:0,14:6,15:-24,16:-14,17:-18}
    witness = {}
    for i,u in enumerate(P):
        for j,w in enumerate(J):
            d = L[0][i]+L[0][j]+L[i][j]
            poly = prefix(sum(x*y for x,y in zip(u,w)))
            mix = G[0][i]+G[i][0]+G[0][j]+G[j][0]+G[i][j]+G[j][i]
            for s,b in beta.items():
                D = 6*cdf(G[0][0],s-9) - cdf(mix,s-9)
                A = cdf(base,s-6)-cdf(poly,s-6)
                assert 6*(A+D)>=b*d
                if d and 6*(A+D)==b*d:
                    witness.setdefault(s,[i,j,d,D,A])
    assert witness.keys()==beta.keys()
    return beta,witness

# The dictionary maps (occupied leaves, cover) to counts, including the
# empty state at zero cost. h=-1 optional, 0 one fixed leaf, >0 fixed pair.
@lru_cache(None)
def F(k,h):
    if k==0:return {(0,0):1,(1,0):1} if h<0 else {(1,0):1}
    a,b = (0,0) if h==k else (h,-1)
    R={}
    B = [[(j,d,w) for (j,d),w in F(k-1,b).items() if i+j<=6] for i in range(7)]
    for (i,c),v in F(k-1,a).items():
        for j,d,w in B[i]:
            m=i+j, c+d+int((i==0)!=(j==0))
            R[m]=R.get(m,0)+v*w
    return R

def verify(beta):
    out=[]
    for k in range(17,33):
        for h in range(1,k+1):
            for m in [5,6]:
                assert sum(v for (i,c),v in F(k,h).items() if i==m)==comb(2**k-2,m-2)
        for t in range(76,91):
            T=t+6*(k-17)
            w=[]
            for h in range(1,k+1):
                row=F(k,h)
                def A(j):
                    return sum(v for (i,c),v in row.items() if i==6 and c+12+j<=T)
                q=min(A(2*a)+A(2*b)-2*A(a+b) for a,b in combinations((2,3,4),2))
                w.append(12*q+sum(v*beta.get(T-c,0) for (i,c),v in row.items() if i==5))
            eig=[2**l*w[l-1]+sum(2**i*w[i] for i in range(l,k)) for l in range(1,k+1)]
            v=min(eig)
            assert v>0
            out.append([k,T,t,eig.index(v)+1,v,str(Fraction(v,2**(46+5*(k-17))))])
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    b,w=five()
    rows=verify(b)
    print(json.dumps(dict(seed=None,beta=b,witness_ij_d_D_A=w,
        columns=['k','T','t','argmin','minimum','minimum_normalized'],rows=rows),indent=2))
