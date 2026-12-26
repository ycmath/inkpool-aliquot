"""R22B: cone bounds for all real paths, and exact upper-bound routes.
Python 3.10+, standard library only. Scores and tile costs use scale 4.
The sign table of the untouched half does not enter this verification.
"""
from math import factorial
from functools import cache
from itertools import combinations,permutations,product
from collections import Counter
from fractions import Fraction as F

if not __debug__: raise RuntimeError("enable assertions")

def h(z):
    return min(z.bit_count(), 6 - z.bit_count())

def w(x, y):
    return 15 - 2 * h(x ^ y) * (6 - h(x ^ y))

@cache
def score(t):
    return tuple((sum((w(x, y) for y in t)) for x in range(32)))

@cache
def cost4(t):
    return 24 - sum((score(t)[x] for x in t)) // 4
ALL = tuple(combinations(range(16), 4))
rows = {i: [t for t in ALL if i == min(t) and cost4(t) <= 12] for i in range(16)}

def cuts(Z, d):
    if not Z:
        if not d:
            yield ()
        return
    for t in rows[min(Z)]:
        if cost4(t) <= d and set(t) <= Z:
            for r in cuts(Z - set(t), d - cost4(t)):
                yield ((t,) + r)

def tag(R):
    return tuple(sorted((cost4(t) for t in R)))

@cache
def cycles(u):
    ans = set()
    for p in product(*u):
        D = sum((score(t)[x] - score(t)[y] for t, x, y in zip(u, p, p[1:] + p[:1])))
        assert D % 4 == 0
        d = D // 4
        G = sum((h(x ^ y) * (6 - h(x ^ y)) for x, y in zip(p, p[1:] + p[:1])))
        ans.add((F(d * d, 4 * G), d, G))
    return min(ans)

@cache
def cost(R):
    return F(sum((cost4(t) for t in R)), 4)

def edge(R, k):
    for ids in combinations(range(4), k):
        for p in permutations(ids[1:]):
            i = (ids[0],) + p
            for v in product(*(R[t] for t in i)):
                D = sum((score(R[j])[x] - score(R[j])[y] for j, x, y in zip(i, v, v[1:] + v[:1])))
                G = sum((h(x ^ y) * (6 - h(x ^ y)) for x, y in zip(v, v[1:] + v[:1])))
                assert D % 4 == 0
                d = D // 4
                t = max(F(0), min(F(1), F(d, G)))
                M = list(R)
                for j, x, y in zip(i, v, v[1:] + v[:1]):
                    M[j] = tuple(sorted(set(R[j]) - {x} | {y}))
                yield (cost(R) + F(d * t, 2) - F(G * t * t, 4), tuple(sorted(M)), v)

syms = []
for ax in permutations((1, 2, 4, 8)):
    v = [0]
    for j in ax:
        v.extend((vv ^ j for vv in v[:]))
    for c in range(16):
        syms.append([vv ^ c for vv in v])
cano = {}

def can(R):
    if R not in cano:
        maps = {tuple(sorted((tuple(sorted((g[x] for x in t))) for t in R))) for g in syms}
        Z = min(maps)
        for r in maps:
            cano[r] = Z
    return cano[R]


# Only used to construct upper witnesses, never for unrestricted lower bounds.
def dijk(steps):
    dist = {}
    paths = {}
    for k in [0, 6, 8, 10, 12]:
        for R in cuts(set(range(16)), k):
            dist[can(R)] = F(0) if k == 0 else F(100)
    seen = set()
    while True:
        p, m = min(((d, y) for y, d in dist.items() if y not in seen), default=(100, None))
        if p >= 100:
            break
        seen.add(m)
        for k in steps:
            for v, r, _ in edge(m, k):
                if cost(r) > 3:
                    continue
                c = can(r)
                if c in dist and dist[c] > max(v, p):
                    dist[c] = max(v, p)
                    paths[c] = (m, k, v)
    assert len(seen)==len(dist)==19
    # Always reconstruct on actual labels. A canonical representative
    # serves as a lookup key and never as an extra legal step.
    answers={}
    for start in sorted(q for q in dist if cost(q)==3):
        R = start
        journey = []
        while cost(R):
            prev,k,mx = paths[can(R)]
            Q,v = next((Q,v) for d,Q,v in edge(R,k)
                       if d==mx and can(Q)==prev)
            assert mx<=dist[start] and sorted(x for t in Q for x in t)==list(range(16))
            journey.append((v,str(mx)))
            R=Q
            assert len(journey) < len(dist)
        answers[start]=journey
    return dist,answers


def exterior(tag, k):
    # Include a square for k=2,3. For k>=4 include all remaining cases.
    ns={(3,3,3,3): [3]*4, (0,4,4,4): [2]*3, (0,0,4,8): [0,2]}[tag]
    if k<4:
        D=6+sum(sorted(ns+[6]*6)[:k-1])
    else:
        D=sum(sorted(ns+[6]*(8-len(ns)))[:k])
    return F(D*D,36*k)


def main():
    assert len(set(map(tuple,syms)))==384
    assert all(h(x^y)==h(g[x]^g[y]) for g in syms for x,y in combinations(range(16),2))
    pair,ppaths=dijk((2,))
    unrestricted,paths=dijk((2,3))
    stats=Counter()
    for R in cuts(set(range(16)),12):
        active=tuple(t for t in R if cost4(t))
        swap=min(cycles((t,q)) for t,q in combinations(active,2))
        triple=[cycles(u) for a,b,c in combinations(active,3) for u in ((a,b,c),(a,c,b))]
        e,D,G=min([swap]+triple)
        assert D<G and swap[1]<swap[2]
        assert all(exterior(tag(R),k)>e for k in range(2,9))
        assert exterior(tag(R),2)>swap[0]
        assert 3+e==unrestricted[can(R)] and 3+swap[0]==pair[can(R)]
        if e<swap[0]:
            assert e==F(3,8) and swap[0]==F(2,5)
            assert tag(R)==(0,4,4,4)
            for u in permutations(active):
                for p in product(*u):
                    d=sum(score(t)[x]-score(t)[y] for t,x,y in zip(u,p,p[1:]+p[:1]))//4
                    g=sum(h(x^y)*(6-h(x^y)) for x,y in zip(p,p[1:]+p[:1]))
                    if F(d*d,4*g)==e:
                        assert (d,g)==(6,24)
        stats[tag(R),D,G,3+e,3+swap[0]]+=1
    assert sum(stats.values())==1648 and len(stats)==6
    print('tile costs x4 | D G | unrestricted | swaps | count | labelled')
    for row,n in sorted(stats.items()):
        print(*row,n,n*30*30*factorial(8))
    assert sum(n for (*_,a,b),n in stats.items() if a<b)==576
    print('Labelled cases with a strict gap',576*30*30*factorial(8))
    print('Block of v[i] receives v[i+1] cyclically.')
    print('Half-cube representative, then cycles and exact edge peaks')
    for R in sorted(paths):
        print(R)
        print('  general',paths[R])
        print('  swaps  ',ppaths[R])
    print('PASS')


if __name__=='__main__':
    main()
