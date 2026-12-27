"""Representative 27. Pure stdlib, exact scaled cost 4C, local point names."""
from functools import cache
from fractions import Fraction as F
from itertools import product, combinations, permutations
from collections import Counter, defaultdict

if not __debug__:
    raise RuntimeError("enable assertions")

I = bytes(range(16))
R = ((0,1,2,5), (3,7,13,15), (4,6,10,14), (8,9,11,12))
X = ((2,5), (3,13), (4,10), (11,12))
Y = ((0,1), (7,15), (6,14), (8,9))
B = tuple(a+b for a,b in zip(X,Y))
block = tuple(next(i for i,t in enumerate(R) if x in t) for x in I)
D = tuple(p for p in permutations(range(4)) if all(p[3-i]==3-p[i] for i in range(4)))
pairs = tuple(combinations(I,2))
L = tuple(x.bit_count()*(6-x.bit_count()) for x in I)
K = tuple(15-2*g for g in L)
BASE = ((2,4), (3,5), (10,12), (11,13))
face = (0,4,8,12)  # common point pair (3,5), free coordinates 2,3

def comp(p,q):
    return bytes(p[x] for x in q)

def inv(p):
    return bytes(p.index(x) for x in I)

def lift(s):
    p = list(I)
    for i,j in enumerate(s):
        for x,y in zip(B[i],B[j]):
            p[x] = y
    return bytes(p)

def flip(mask):
    p = list(I)
    for i,(x,y) in enumerate(X+Y):
        if mask>>i&1:
            p[x],p[y] = y,x
    return bytes(p)

W = tuple(flip(i) for i in range(256))
G = {comp(lift(s),p):(s,n&15) for s in D for n,p in enumerate(W)}
def models(U):
    return tuple(W[a+16*b] for b in range(16) for a in U)

def image(p,E):
    return tuple(sorted(tuple(sorted(p[z] for z in t)) for t in E))

S = tuple(image(W[i],BASE) for i in I)
Q = tuple(sorted(set().union(*S)))

def key(p):
    return bytes(L[p[x]^p[y]] for x,y in pairs)

@cache
def cost(t):
    a = sum(K[x^y] for x in t for y in t)
    assert a%4==0 and a<=96
    return 24-a//4

@cache
def tile(t,p):
    return cost(tuple(sorted(p[x] for x in t)))

def energy(A,p=I):
    return sum(tile(t,p) for t in A)

def move(A,v):
    # v[i] leaves its group and v[i+1] replaces it
    rep = dict(zip(v,v[1:]+v[:1]))
    return tuple(sorted(tuple(sorted(rep.get(x,x) for x in t)) for t in A))

def cycles(A,k):
    for part in combinations(A,k):
        for tail in permutations(part[1:]):
            yield from product(part[0],*tail)

def reverse(v):
    return v[:1]+v[:0:-1]

def turn(v):
    p = list(I)
    for x,y in zip(v,v[1:]+v[:1]):
        p[x] = y
    return bytes(p)

def curve(v,p,a,b):
    g = sum(L[p[x]^p[y]] for x,y in zip(v,v[1:]+v[:1]))
    return b-a+g,g

def peak(a,d,g):
    if d<=0:
        return F(a)
    if d>=2*g:
        return F(a+d-g)
    return a+F(d*d,4*g)

def response(A,p=I):
    a = energy(A,p)
    values = dict.fromkeys(pairs,0)
    for v in cycles(A,2):
        d,g = curve(v,p,a,energy(move(A,v),p))
        assert d%2==0
        values[tuple(sorted(v))] = 3*(d//2)-g
    return values

def graph(A,p=I):
    return tuple(t for t,z in response(A,p).items() if z<=8)

def act(p,x):
    # slot i is occupied by point p[i]. Read X in slot coordinates.
    return S.index(image(inv(p),S[x]))

def check():
    assert len(D)==8 and len(G)==2048 and len(set(S))==16 and len(Q)==16
    T = graph(R)
    for t,xs,ys in zip(R,X,Y):
        for y in ys:
            assert {y}|{sum(e)-y for e in T if y in e}==set(t)
    assert set(T)==set(Q)|{q for t in R for q in combinations(t,2)}
    assert set(Q)=={tuple(sorted((x,y))) for i,j in combinations(range(4),2)
                    if i+j!=3 for x in X[i] for y in X[j]}
    keys = set(map(key,W))
    assert len(keys)==256 and set(map(key,G))==keys
    for m,p in enumerate(W):
        assert energy(R,p)==16 and graph(R,p)==T
        values = response(R,p)
        assert tuple(t for t in Q if values[t]<=1)==S[m&15]
        safe = []
        for v in cycles(R,2):
            b = energy(move(R,v),p)
            d,g = curve(v,p,16,b)
            if peak(16,d,g)<=17:
                assert (b,d,g)==(8,8,16)
                safe.append(tuple(sorted(v)))
        assert tuple(sorted(safe))==S[m&15]
    for p,(s,h) in G.items():
        # The lift can reverse local bit conventions, giving an extra translation.
        c = act(p,0)
        for x in I:
            assert act(p,x)==c^sum(((x>>s[i])&1)<<i for i in range(4))
    for k in (2,3,4):
        print("first",k, min(peak(16,*curve(v,I,16,energy(move(R,v)))) for v in cycles(R,k)))
    print("models",len(keys),"calibrated frames",len(G),"addresses",len(S))
    print("base",S[0],"face",face,"questions",Q)
    print("PASS")

if __name__=="__main__":
    check()
