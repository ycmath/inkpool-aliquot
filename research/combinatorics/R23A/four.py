"""Exact check for C<=4 with at least four positive rows and nonzero H.
Usage: python3 -B four.py.  CPython 3.10+ standard library, no random seed.
The opposite side is an arbitrary square tiling. Only the upper witnesses
keep it fixed. The lower bound tests movements on all eight rows.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product, combinations_with_replacement
from math import factorial

if not __debug__:
    raise RuntimeError('enable assertions')

Z = tuple(range(32))
H = tuple(range(16))
DIST = [min(i.bit_count(), 6-i.bit_count()) for i in Z]
L = [d*(6-d) for d in DIST]
GRAM = [15-2*l for l in L]
AXES = (1, 2, 4, 8, 16, 31)
A = ((0,1,3,4), (2,6,7,10), (5,8,9,13), (11,12,14,15))
B = ((0,1,3,4), (2,6,7,10), (5,9,11,13), (8,12,14,15))

def rank_y(t):
    basis = {}
    for z in t:
        row = [1-2*(z>>j & 1) for j in range(6)]
        for i, b in sorted(basis.items()):
            row = [b[i]*x-row[i]*y for x,y in zip(row,b)]
        if any(row):
            basis[next(i for i,a in enumerate(row) if a)] = row
    return len(basis)

def full_cube():
    # Four or more non-squares with C<=4 allow at most 7/4 in any one tile.
    squares = {tuple(sorted((z, z^p, z^q, z^p^q)))
               for z in Z for p,q in combinations(AXES,2)}
    signs = defaultdict(set)
    for t in combinations(Z,4):
        s = sum((-1)**x.bit_count() for x in t)
        d = sum(DIST[x^y]==3 for x,y in combinations(t,2))
        c = 3*(s//2)**2+4*d
        assert 4*c == 96-sum(GRAM[x^y] for x in t for y in t)
        assert (c==0) == (t in squares)
        if 0<c<=7:
            signs[c].add(s)
            assert rank_y(t)==4
    assert sorted(signs)==[3,4,7]
    profiles = [p for n in (4,5) for p in combinations_with_replacement(sorted(signs),n)
                if sum(p)<=16 and any(sum(s)==0 for s in product(*(signs[c] for c in p)))]
    assert set(profiles)=={(3,3,3,3),(3,3,3,7),(3,3,4,4),(4,4,4,4),(3,3,3,3,4)}
    print("At least 4 non-squares, possible cost profiles x4 before zero-set test", profiles)

@cache
def score(t):
    # Four times the score of a representative in a row.
    return tuple(sum(GRAM[x^y] for y in t) for x in Z)

@cache
def c4(t):
    q = 96-sum(score(t)[x] for x in t)
    assert q%4==0
    return q//4

def tag(R):
    return tuple(sorted(c4(t) for t in R))

def cost(R):
    return F(sum(c4(t) for t in R),4)

@cache
def gap(t):
    a = min(score(t)[x] for x in t) - max(score(t)[y] for y in Z if y not in t)
    return F(a,4)

def cycles(R,k):
    # Rotate the cycle so its least-index row is first. Keep both orientations.
    for rows in combinations(R,k):
        for tail in permutations(rows[1:]):
            q = (rows[0],)+tail
            for v in product(*q):
                d4 = g = 0
                for t,x,y in zip(q,v,v[1:]+v[:1]):
                    d4 += score(t)[x]-score(t)[y]
                    g += L[x^y]
                assert d4%4==0
                yield d4//4, g, v

def turn(R,v):
    # Reconstruct the rows from point owners, with no relabelling step.
    owners = [next(i for i,t in enumerate(R) if x in t) for x in v]
    assert len(set(owners))==len(v)>=2
    out = list(R)
    for j,x,y in zip(owners,v,v[1:]+v[:1]):
        out[j] = tuple(sorted((set(R[j])-{x})|{y}))
    return tuple(out)

def peak(d,g):
    # Increment along the completed straight segment, including both ends.
    if d<=0:
        return F(0)
    return F(d*d,4*g) if d<=g else F(2*d-g,4)

def levels(R):
    # Lower bounds on the three completed widths and on all real paths.
    result = []
    assert min(gap(a)+gap(b) for a,b in combinations(R,2))>=4 and all(gap(t)>0 for t in R)
    for k in (2,3,4):
        row = list(cycles(R,k))
        assert len(row)=={2:96,3:512,4:1536}[k]
        assert min(d for d,g,v in row)>0
        e = min(F(d*d,4*g) for d,g,v in row)
        assert e==min(peak(d,g) for d,g,v in row)
        opts = [(d,g,v) for d,g,v in row if F(d*d,4*g)==e]
        result.append((e,opts))
    return result

OUT = [t for t in combinations(range(16,32),4) if c4(t)==0]
assert len(OUT)==24 and all(gap(t)==6 for t in OUT)

def exterior(R,limits):
    # If the row-gap estimate is inconclusive, enumerate every possible
    # exterior square, not just the four from a particular opposite tiling.
    for k in range(2,9):
        bound = limits[min(k,4)-2]
        for nq in range(1,min(k,4)+1):
            if k-nq>4:
                continue
            d0 = 6*nq+sum(sorted(map(gap,R))[:k-nq])
            assert d0>0
            if d0*d0>36*k*bound:
                continue
            assert nq==1 and k<=3
            for q in OUT:
                for ts in combinations(R,k-1):
                    for d,g,v in cycles(ts+(q,),k):
                        assert d>0 and F(d*d,4*g)>=bound
                        if R in (A,B):
                            assert F(d*d,4*g)>bound

def orbits():
    syms = []
    for p in permutations((1,2,4,8)):
        vals = [0]
        for j in p:
            vals.extend(x^j for x in vals[:])
        for c in H:
            syms.append(tuple(x^c for x in vals))
    assert len(set(syms))==384
    assert all(DIST[x^y]==DIST[f[x]^f[y]] for f in syms for x,y in combinations(H,2))
    choices = defaultdict(list)
    for t in combinations(H,4):
        if c4(t)<=16:
            choices[t[0]].append((sum(1<<x for x in t),t,c4(t)))
    def cuts(mask,budget):
        if not mask:
            yield ()
            return
        for bits,t,c in choices[(mask & -mask).bit_length()-1]:
            if c<=budget and bits&mask==bits:
                for r in cuts(mask^bits,budget-c):
                    yield (t,)+r
    assert len(list(cuts(65535,0)))==30
    cases = {r for r in cuts(65535,16) if all(map(c4,r))}
    assert len(cases)==4528
    seen = set()
    for R in [A,B]+sorted(cases):
        if R in seen:
            continue
        orbit = {tuple(sorted(tuple(sorted(f[x] for x in t)) for t in R)) for f in syms}
        assert orbit<=cases and not (orbit & seen)
        seen |= orbit
        yield R,len(orbit)
    assert seen==cases

def path(R,k,cap):
    # Search only for upper witnesses. Keep the original row order.
    seen = set()
    def search(S):
        if not cost(S):
            return []
        key = tuple(sorted(S))
        if key in seen:
            return None
        seen.add(key)
        edges = []
        for width in range(2,k+1):
            for d,g,v in cycles(S,width):
                height = cost(S)+peak(d,g)
                if height<=cap:
                    T = turn(S,v)
                    edges.append((cost(T),height,v,T))
        for c,height,v,T in sorted(edges):
            ans = search(T)
            if ans is not None:
                return [(v,height,c)]+ans
        return None
    return search(R)

def main():
    full_cube()
    counts = Counter()
    wins = {}
    n = 0
    for R,m in orbits():
        n += 1
        levels0 = levels(R)
        increments = [min(e for e,_ in levels0[:j]) for j in (1,2,3)]
        assert max(increments)<1
        exterior(R,increments)
        counts[(tag(R),*increments)] += m
        if increments[2]<increments[1]:
            wins[R] = m
            assert len(levels0[-1][1])==1
            assert levels0[-1][1][0][:2]==(8,32)
            print("Four required",R,"orbit",m)
            for j,(e,opts) in enumerate(levels0,2):
                print(" exact length",j,e,len(opts),opts[0])
        for k,inc in enumerate(increments,2):
            cap = cost(R)+inc
            p = path(R,k,cap)
            assert p is not None
            S = R
            for v,h,c in p:
                T = turn(S,v)
                g = sum(L[x^y] for x,y in zip(v,v[1:]+v[:1]))
                d = 2*(cost(T)-cost(S))+F(g,2)
                assert len(v)<=k and sorted(x for t in T for x in t)==list(H)
                assert cost(T)==c and cost(S)+peak(d,g)==h
                S = T
            assert max(h for v,h,c in p)==cap and p[-1][-1]==0
            if R in (A,B):
                print(' width',k,'peak',cap,*(f'{v} -> {c} via {h}' for v,h,c in p))
    assert wins=={A:96,B:192}
    assert sum(counts.values())==4528
    print('orbit count',n, 'half partitions',sum(counts.values()))
    print('labelled total',sum(counts.values())*30*30*factorial(8))
    print('labelled with width four necessary',sum(wins.values())*30*30*factorial(8))
    print('row costs x4 | width 2,3,4 increments | count')
    for key,m in sorted(counts.items()):
        print(*key,m)
    print("PASS")

if __name__=='__main__':
    main()
