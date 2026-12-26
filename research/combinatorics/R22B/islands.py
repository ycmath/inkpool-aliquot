"""Integral C=3 islands of four-wise uniform sign laws, gamma=0.

Deterministic exact checks, no random seed. CPython 3.10+ standard library.
Run python3 -B islands.py. The 128 original words below are from R20 page 2.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, gcd, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

WORDS = """
25600 14449 22698 1243 4380 19821 11702 29127 25151 15950 24213 740 5923 19282 11145 30712
7231 16462 8341 31972 26915 13650 21897 2552 6656 18033 9898 31451 28444 13165 21430 4039
12299 13876 27205 27770 2718 3233 20688 22255 17687 17192 8025 6502 32642 31165 9676 9203
1549 50 23619 23164 15512 15015 26326 24809 29457 29998 10591 12128 18820 20411 5066 5621
11795 10284 29789 29282 5254 4793 20168 18679 23311 23856 321 1918 24986 26533 15316 15851
30742 32297 8792 9319 17027 17596 6349 7922 3338 2869 22340 20859 14239 12704 28113 27630
18457 20006 4695 5224 29324 29875 10434 12029 15621 15162 26443 24948 1936 431 24030 23521
22042 20517 3156 2667 27791 27312 14017 12542 8966 9529 31048 32631 6547 8108 17373 17890
"""
Z = range(32)
AXES = (1, 2, 4, 8, 16, 31)
Y = [tuple(1 - 2 * (z >> j & 1) for j in range(6)) for z in Z]
W = [(1,) + tuple(a*b for a, b in combinations(y, 2)) for y in Y]


def rank(rows):
    basis = {}
    for x in rows:
        x = list(x)
        for k in sorted(basis):
            if x[k]:
                b = basis[k]
                x = [a*b[k] - c*x[k] for a, c in zip(x, b)]
                d = gcd(*x)
                if d:
                    x = [a//d for a in x]
        if any(x):
            basis[next(i for i, a in enumerate(x) if a)] = x
    return len(basis)


def distance(z):
    return min(z.bit_count(), 6 - z.bit_count())


def tile_data(t):
    a, b, c, d = t
    sig = sum((-1)**z.bit_count() for z in t)
    far = sum(distance(x ^ y) == 3 for x, y in combinations(t, 2))
    return 3*(sig//2)**2 + 4*far, sig, a ^ b ^ c ^ d


def all_shapes():
    # Integer costs in this function are four times their value in the paper.
    all_squares = {tuple(sorted((z, z^a, z^b, z^a^b)))
                   for z in Z for a, b in combinations(AXES, 2)}
    types = defaultdict(set)
    for t in combinations(Z, 4):
        c, s, x = tile_data(t)
        assert (c == 0) == (t in all_squares)
        if 0 < c <= 12:
            types[c].add((s, x))
    assert sorted(types) == [3, 4, 7, 8, 11, 12]
    allowed = []
    for n in range(1, 5):
        for a in combinations_with_replacement(sorted(types), n):
            if sum(a) != 12:
                continue
            for row in product(*(types[c] for c in a)):
                z = 0
                for _, x in row:
                    z ^= x
                if z == 0 and sum(s for s, _ in row) == 0:
                    allowed.append(a)
                    break
    assert sorted(allowed) == [(3, 3, 3, 3), (4, 4, 4), (4, 8)]
    assert {distance(x) for _, x in types[4]} == {2}
    hist = Counter()
    for t in combinations(Z, 4):
        c, s, x = tile_data(t)
        if c not in (0, 3, 4, 8) or (c == 8 and distance(x) != 2):
            continue
        score4 = [sum((15, 5, -1, -3)[distance(a^z)] for a in t) for z in Z]
        assert 96-sum(score4[z] for z in t) == 4*c
        gap4 = min(score4[z] for z in t) - max(score4[z] for z in Z if z not in t)
        assert gap4 % 4 == 0
        hist[c, gap4//4] += 1
        assert rank(W[z] for z in t) == 4
        assert rank(Y[z] for z in t) == (3 if c == 0 else 4)
        if c in (3, 4):
            dirs = {a^b for a, b in combinations(t, 2) if a^b in AXES}
            assert len(dirs) == 3
    assert hist == {(0, 6): 120, (3, 3): 640, (4, 2): 1920,
                    (8, 0): 2880, (8, 2): 1440}
    print("positive tile costs allowed (x4)", sorted(allowed))
    print("4*cost, gap and count", sorted(hist.items()))


def half_counts():
    # The half y5=y6 is [0,16). Count unordered partitions by peeling
    # the tile containing the least unused point.
    choices = [[] for _ in range(16)]
    for t in combinations(range(16), 4):
        c, _, _ = tile_data(t)
        if c <= 12:
            choices[t[0]].append((sum(1 << i for i in t), c))

    @lru_cache(None)
    def solve(mask, total):
        if not mask:
            return {(): 1} if total == 0 else {}
        ans = Counter()
        j = (mask & -mask).bit_length()-1
        for bits, c in choices[j]:
            if c > total or mask & bits != bits:
                continue
            for row, n in solve(mask ^ bits, total-c).items():
                ans[tuple(sorted((c,) + row))] += n
        return ans

    zero = solve(65535, 0)
    three = solve(65535, 12)
    assert zero == {(0, 0, 0, 0): 30}
    assert three == {(3, 3, 3, 3): 112, (0, 4, 4, 4): 768, (0, 0, 4, 8): 768}
    sets = 30*sum(zero.values())*sum(three.values())
    labelled = sets * factorial(8)
    assert (sets, labelled) == (1483200, 59802624000)
    print("half tilings C=0", sorted(zero.items()))
    print("half tilings C=3", sorted(three.items()))
    print("islands without block labels", sets, "with block labels", labelled)


def example():
    rows = [(0, 1, 2, 4), (3, 5, 6, 7), (8, 9, 10, 12), (11, 13, 14, 15)]
    rows += [tuple(range(i, i+4)) for i in range(16, 32, 4)]
    assert sorted(z for t in rows for z in t) == list(Z)
    assert [tile_data(t)[0] for t in rows] == [3]*4+[0]*4
    def raw(t, k):
        return [sum(prod(Y[z][:4])*prod(Y[z][i] for i in seq) for z in t)
                for seq in combinations(range(6), k)]
    for t in rows[4:]:
        assert not any(raw(t, 1))
        assert sum(a*a for a in raw(t, 3)) == 64
    assert all(sum(a) == 0 for a in zip(*(raw(t, 3) for t in rows[4:])))
    assert sum(sum(a)**2 for a in zip(*(raw(t, 5) for t in rows[4:]))) == 512
    print("example H weights", Q(4*64, 16*8), Q(512, 16*64))


def caps():
    table = [list(map(int, s.split())) for s in WORDS.strip().splitlines()]
    assert len(table) == 8 and all(len(t) == 16 for t in table)
    assert all((x^y).bit_count() == 8 for t in table for x, y in combinations(t, 2))
    for p, q in combinations(table, 2):
        assert Counter((x^y).bit_count() for x in p for y in q) == {6:160, 10:96}
        for a, b in ((p, q), (q, p)):
            assert all(sum((x^y).bit_count() == 6 for y in b) == 10 for x in a)
    n = Q(19, 2)
    rho = max(abs(n-i) for i in (6, 8, 10))
    assert rho == Q(7, 2) and max(abs(n-i) for i in (8, 10)) == Q(3, 2)
    onset = (1/n, 2/(n+rho), 3/(n+2*rho))
    assert onset == (Q(2, 19), Q(2, 13), Q(2, 11))
    assert 2/(n+Q(3, 2)) == onset[-1]
    v, e, c = 128, 2*6*160, 2
    assert e-v+c == 1794
    print("cap thresholds", *(str(t) for t in onset))
    print("first graph vertices, edges, components, cycle rank", v, e, c, e-v+c)


if __name__ == "__main__":
    all_shapes()
    half_counts()
    example()
    caps()
    print("PASS")
