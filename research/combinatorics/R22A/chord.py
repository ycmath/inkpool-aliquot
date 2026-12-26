"""Exact counterexample to uncorrected straight interpolation, R22.
Python 3.10+ standard library. No random choices. Independent point enumeration.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions")

Z = range(32)
AXES = (1,2,4,8,16,31)
D = ((0,1,6,7),(2,3,10,11))
L = ((1,3,6,7),(0,2,10,11))
T = ((1,3,7,11),(0,2,6,10))


def tiles(left):
    if not left:
        yield ()
        return
    z = min(left)
    for i,j in combinations(AXES,2):
        tile = tuple(sorted((z,z^i,z^j,z^i^j)))
        if set(tile) <= left:
            for rest in tiles(left-set(tile)):
                yield (tile,)+rest


def swap(partition,i,j):
    return tuple(tuple(sorted(i if k==j else j if k==i else k for k in tile))
                 for tile in partition)


def dot(v,w):
    return sum(x*y for x,y in zip(v,w,strict=True))


def sub(x,y,k=1):
    return tuple(a-k*b for a,b in zip(x,y,strict=True))


def pairvec(partition):
    return tuple(F(sum(u[z] for z in tile),4) for tile in partition for u in U[2])


def monomial(z,I):
    return prod(1-2*((z>>j)&1) for j in I)


U = {k: [tuple(monomial(z,I) for z in Z) for I in combinations(range(6),k)]
     for k in (1,2,3)}
B = swap(L,6,0)
W = swap(L,6,2)
den = 18726
a,b,t = (F(k,den) for k in (1005,6,7874))


def verify(rest):
    l,v = pairvec(L+rest),sub(pairvec(T+rest),pairvec(L+rest))
    G = sub(l,v,-F(4,9))
    u = sub(sub(pairvec(B+rest),l),v,F(4,9))
    w = sub(sub(pairvec(W+rest),l),v,F(1,3))
    assert dot(v,G)==dot(v,u)==dot(v,w)==0
    assert -dot(G,u)==F(10,9) and -dot(G,w)==F(4,3)
    assert (dot(u,u),dot(w,w),dot(u,w))==(F(28,9),2,F(4,3))
    assert dot(u,u)*dot(w,w)-dot(u,w)**2==F(40,9)>0
    assert 48-dot(G,G)==F(26,9)
    g = sub(sub(G,u,-a),w,-b)
    assert dot(g,v)==0 and 48-dot(g,g)==3
    assert dot(sub(g,G),sub(g,G))<F(1,100)
    # Subtract the same score from all columns of block zero.
    # This does not alter the ordering of partitions as each takes four columns.
    score = [[dot(g[15*i:15*i+15],(p[z] for p in U[2])) for z in Z]
             for i in range(8)]
    gap = score[0][6]-score[1][6]
    score[0] = [q-gap for q in score[0]]
    for z in Z:
        mx = max(row[z] for row in score)
        assert {i for i in range(8) if score[i][z]==mx} == {
            i for i,tile in enumerate(L+rest) if z in tile or z in (T+rest)[i]}
    # Conditional mass of +/- y(z) on row X in block i is
    # (x[i,z] +/- a*X_1*h[i,z])/8. Check the R20 moment conditions.
    raw = ((9841,L+rest),(1005,B+rest),(6,W+rest),(7874,T+rest))
    x = [[F(sum(k for k,P in raw if z in P[i]),den) for z in Z] for i in range(8)]
    assert tuple(dot(row,p)/4 for row in x for p in U[2])==g
    assert all(sum(row)==4 for row in x)
    assert all(sum(col)==1 for col in zip(*x))
    h = [[(1 if z in tile else 0)*(-1)**z.bit_count()*(U[1][1][z]+U[1][2][z])//2
          for z in Z] for tile in D+rest]
    assert x[0][0]==a and h[0][0]==1
    assert all(a*abs(h[i][z])<=x[i][z] for i in range(8) for z in Z)
    assert all(dot(row,p)==0 for row in h for p in U[1])
    assert all(sum(dot(row,p) for row in h)==0 for p in U[3])
    assert sum(dot(row,p)**2 for row in h for p in U[3])==16*18


def main():
    assert 1-a-b-t==F(9841,den) and t==4*(1-a)/9-b/3
    assert (26+20*a+24*b-28*a*a-24*a*b-18*b*b)/9==3
    UPPER = F(541,10000)
    assert 0<5-14*UPPER and (5-14*UPPER)**2<18
    assert (5-14*a)**2>18 and 5-14*a>0
    assert (a/UPPER)**2>F(49,50)
    all_rest = list(tiles(set(Z)-set(L[0]+L[1])))
    selected = [R for R in all_rest if all((q[0]^d) not in q for q in R for d in (2,4))]
    assert len(all_rest)==84 and len(selected)==10
    for r in selected:
        verify(r)
    print("Normalized completions",len(all_rest),"checked tight representatives",len(selected))
    print("Weights L B W T",1-a-b-t,a,b,t)
    print("Cost 3, sigma X1, floor ratio above 49/50, Gram determinant 40/9")
    print("PASS")


if __name__=="__main__":
    main()
