"""R20 finite definitions and interpolation matrices, bundled for standalone use."""
from fractions import Fraction as F
from functools import lru_cache
from math import lcm
from itertools import combinations
from math import prod
Z=range(32)
D=(0,1,6,7)
Q=(2,3,10,11)
P=((1,3,6,7),(0,2,10,11))
S=((1,3,7,11),(0,2,6,10))
AXES=(1,2,4,8,16,31)
def weight(x):
    return min(x.bit_count(),6-x.bit_count())
def ip(x,y):return (15,5,-1,-3)[weight(x^y)]
@lru_cache(None)
def score(T):return tuple(sum(ip(z,x)for x in T)for z in Z)    # 4 <g_T,w_z>
def covers(left):
    if not left:
        yield ()
        return
    z=min(left)
    for a,b in combinations(AXES,2):
        t=tuple(sorted((z,z^a,z^b,z^a^b)))
        if set(t)<=left:
            for R in covers(left-set(t)):yield (t,)+R
def mon(k):
    return [tuple(prod((-1)**(z>>i&1)for i in t)for t in combinations(range(6),k))for z in Z]

if not __debug__:raise RuntimeError("enable assertions")
BASE=[mon(k) for k in range(6)]
Y=BASE[1]
W=[(1,)+row for row in BASE[2]]
K=tuple(sorted(P[0]+P[1]))
T=tuple(tuple(sorted(set(p+s))) for p,s in zip(P,S))
ELL=(26,0,10,-2,6,6,-6,-4,5,5,4,0,0,-5,-5,0)
def flip(z):
    return ((z&19)^1)^((z&4)<<1)^((z&8)>>1)
assert all(flip(flip(z))==z for z in Z)
assert set(T[1])==set(map(flip,T[0]))

def tr(A):return list(zip(*A))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mm(A,B):
    C=tr(B)
    assert len(A[0])==len(B)
    return [[dot(x,y)for y in C]for x in A]
def inv(A):
    n=len(A)
    B=[list(map(F,r))+[F(i==j)for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        k=next(k for k in range(j,n)if B[k][j])
        B[j],B[k]=B[k],B[j]
        B[j]=[v/B[j][j] for v in B[j]]
        for i in range(n):
            if i!=j and B[i][j]:
                B[i]=[a-B[i][j]*b for a,b in zip(B[i],B[j])]
    assert all(B[i][j]==int(i==j)for i in range(n)for j in range(n))
    return [r[n:] for r in B]
def integerize(A):
    d=lcm(*(v.denominator for row in A for v in row))
    return [[int(d*v)for v in row]for row in A],d
def pick(A,t):return [A[z]for z in t]
@lru_cache(None)
def freedom(t):
    triples=tr(pick(BASE[3],t))
    a=next(col for col in triples if all(dot(col,y)==0 for y in tr(pick(Y,t))))
    def moments(k):
        v=tuple(dot(col,a)for col in tr(pick(BASE[k],t)))
        assert all(x%4==0 for x in v)
        return tuple(x//4 for x in v)
    v,f=moments(3),moments(5)
    assert dot(v,v)==dot(f,f)==4
    return a,v,f
@lru_cache(None)
def residual(t,k):
    B=Y if k%2 else W
    X=pick(B,t)
    gram=mm(X,tr(X))
    if k%2 and len(t)==4:
        a=freedom(t)[0]
        gram=[[v+a[i]*a[j]for j,v in enumerate(row)]for i,row in enumerate(gram)]
    A=mm(mm(B,tr(X)),inv(gram))
    pred=mm(A,pick(BASE[k],t))
    R=[[v-w for v,w in zip(z,q)] for z,q in zip(BASE[k],pred)]
    for j,z in enumerate(t):
        if k%2 and len(t)==4:
            a,v,f=freedom(t)
            assert R[z]==[a[j]*x for x in (v if k==3 else f)]
        else:assert not any(R[z])
    return integerize(R)
@lru_cache(None)
def residual4(t):
    R,d=residual(t,4)
    return [F(dot(r,r),8*d*d)for r in R]
@lru_cache(None)
def residual35(t):
    R,d=residual(t,3)
    U,e=residual(t,5)
    n=lcm(d,e)
    return [[a*(n//d)for a in r] for r in R],[[a*(n//e)for a in r]for r in U],n
def weights(R):
    C=[[F(5*a+4*b,36)for a,b in zip(score(p),score(s))]for p,s in zip(P,S)]
    C.extend([[F(v,4)for v in score(t)]for t in R])
    price=[max(col) for col in tr(C)]
    assert sum(price,F(0))/4==48-F(26,9)
    cost=[[price[z]+int(z in K)-int(b<2)-C[b][z]for z in Z]for b in range(8)]
    L=[[F(dot(ELL,W[flip(z)if b else z]),9)for z in Z]for b in range(2)]
    L.extend([[(6-s)/2 for s in row]for row in C[2:]])
    return cost,L

