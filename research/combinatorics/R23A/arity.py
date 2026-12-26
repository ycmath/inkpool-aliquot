"""Deterministic 32-point checks for the sharp arity hierarchy.

Python 3.10+ standard library. A listed directed cycle sends each outgoing
label to the NEXT block. All D and G in this file are unscaled integers.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial


if not __debug__:
    raise RuntimeError("Enable assertions")

BLOCKS = tuple(range(8))
POINTS = tuple(range(32))
CLEAN = tuple(tuple(range(4*b, 4*b+4)) for b in BLOCKS)
EVEN, ODD = (0, 3, 5, 6), (1, 2, 4, 7)
Y = tuple(4*b + b.bit_count() % 2 for b in BLOCKS)


def nxt(seq):
    return seq[1:] + seq[:1]


def weight(x, y):
    h = (x ^ y).bit_count()
    return h * (6 - h)


def score(M):
    assert sorted(x for tile in M for x in tile) == list(POINTS)
    val = tuple(tuple(sum(15 - 2*weight(x, y) for y in tile) for x in POINTS)
                for tile in M)
    assert all(v % 8 == 0 for row in val for v in row)
    return tuple(tuple(v//4 for v in row) for row in val)


def cost(M):
    S = score(M)
    return 48 - F(sum(S[b][x] for b in BLOCKS for x in M[b]), 4)


def start(seq):
    tiles = [set(t) for t in CLEAN]
    for b, c in zip(seq, nxt(seq)):
        tiles[b].remove(Y[b])
        tiles[b].add(Y[c])
    return tuple(tuple(sorted(t)) for t in tiles)


def block_cycles(length):
    for group in combinations(BLOCKS, length):
        for tail in permutations(group[1:]):
            yield group[:1] + tail


def curvature(labels):
    return sum(weight(x, y) for x, y in zip(labels, nxt(labels)))


def step(M, cycle, labels):
    S = score(M)
    D = sum(S[b][x] - S[c][x] for b, c, x in zip(cycle, nxt(cycle), labels))
    G = curvature(labels)
    tiles = [set(t) for t in M]
    for b, x in zip(cycle, labels):
        tiles[b].remove(x)
    for c, x in zip(nxt(cycle), labels):
        tiles[c].add(x)
    N = tuple(tuple(sorted(t)) for t in tiles)
    assert cost(N) == cost(M) + F(2*D - G, 4)
    t = min(F(1), max(F(0), F(D, G)))
    return N, D, G, D*t/2 - G*t*t/4


def verify_lower(M, seq):
    """Visit all block cycles. Expand every label choice with D=4.

    Higher D needs only G <= 9*length. The completed-edge test uses an
    interior sample, without assuming the stationary point is in [0,1].
    """
    k = len(seq)
    S = score(M)
    delta, labels = {}, {}
    for b in BLOCKS:
        for c in BLOCKS:
            if b == c:
                continue
            d = {x: S[b][x] - S[c][x] for x in M[b]}
            delta[b, c] = min(d.values())
            labels[b, c] = tuple(x for x in M[b] if d[x] == delta[b, c])
    stats = []
    for length in range(2, 9):
        n = n4 = wins = 0
        least, largest = 10**6, 0
        cap = min(length, k)
        t = F(1, 2*cap)
        for cycle in block_cycles(length):
            n += 1
            edges = tuple(zip(cycle, nxt(cycle)))
            d = sum(delta[e] for e in edges)
            least = min(least, d)
            assert d >= 4 + 2*max(0, length-k)
            if d != 4:
                continue
            assert length <= k
            for p in product(*(labels[e] for e in edges)):
                n4 += 1
                g = curvature(p)
                largest = max(largest, g)
                assert g <= 8*length
                if g == 8*length:
                    wins += 1
                    if length == k:
                        assert cycle == seq and p == tuple(Y[c] for c in nxt(seq))
        assert n == factorial(8) // (length*factorial(8-length))
        if length <= k:
            assert least == 4 and largest == 8*length and wins > 0
            if length == k:
                assert wins == 1
        # For all omitted labels, D is even and >= max(6,least).
        low = max(6, least)
        assert F(low*low, 36*length) > t
        assert low*t/2 - 9*length*t*t/4 > t
        stats.append((n, least, n4, largest, wins))
    assert sum(row[0] for row in stats) == 16064
    return stats


def verify_route(M, seq, cut, length):
    """Complete a prefix cycle and repair the remaining permutation."""
    k = len(seq)
    a = cut if length >= k-1 else min(cut-1, length-1)
    b = length-a
    assert 1 <= a <= cut and 1 <= b <= k-cut
    cycle = seq[:a] + seq[cut:cut+b]
    labels = tuple(Y[nxt(seq)[seq.index(j)]] for j in cycle)
    N, d, g, peak = step(M, cycle, labels)
    assert (d, g, peak) == (4, 8*length, F(1, 2*length))
    assert cost(N) == cost(M)-2*(length-1)
    swaps = []
    while N != CLEAN:
        i = next(j for j in BLOCKS if N[j] != CLEAN[j])
        x, = set(N[i])-set(CLEAN[i])
        j = x//4
        y, = set(N[j])-set(CLEAN[j])
        assert x == Y[j] and y in Y
        N, ds, gs, rise = step(N, (i, j), (x, y))
        assert ds <= 8 and gs == 16 and rise <= 1
        swaps.append((x, y))
        assert len(swaps) < k
    assert cost(N) == 0
    return cycle, labels, peak, tuple(swaps)


def main():
    print("Direction: each label goes to the next listed block")
    for k in range(4, 9):
        cut = k//2
        seq = EVEN[:cut] + ODD[:k-cut]
        M = start(seq)
        assert cost(M) == 2*k-2
        print(f"k={k} blocks={seq} C={cost(M)} M={M}")
        stats = verify_lower(M, seq)
        print("length,block_cycles,min_D,D4_labelings,max_G_at_D4,D4_G8length")
        for length, row in enumerate(stats, 2):
            print(length, *row, sep=",")
        for length in range(2, k+1):
            cycle, labels, peak, swaps = verify_route(M, seq, cut, length)
            print(f"cap={length} rise={peak} blocks={cycle} out={labels} swaps={swaps}")
    print("5 starts, 80320 block cycles, 25 completed routes")
    print("PASS")


if __name__ == "__main__":
    main()
