"""Crossed-star extensions by any number of new tiles, m=3. Uses crossed.py."""
from collections import Counter
from itertools import product
from crossed import COLS, FULL, ROWS, TILES, bits, cover, point


def verify():
    omitted = tuple(point(i, j) for i, j in ((0, 0), (0, 3), (3, 6), (6, 6)))
    star = tuple(next(t for t in TILES if p & t) ^ p for p in omitted)
    t = FULL ^ sum(star)
    free = [f for f in TILES if f & t == f]
    assert len(free) == 5 and TILES[2] in free
    good = set()
    counts = Counter()
    by_cost = Counter()
    for choices in product(*[(0, *bits(f)) for f in free]):
        additions = [(f, p) for f, p in zip(free, choices) if p]
        residual = t ^ sum(f ^ p for f, p in additions)
        q = cover(residual)
        k = len(additions)
        counts[k] += 1
        by_cost[k, q] += 1
        outside_corner = sum(f != TILES[2] for f, _ in additions)
        avoids = all(not (line & p and line & sum(omitted))
                     for _, p in additions for line in ROWS + COLS)
        assert (q == 8) == (avoids and outside_corner <= 1)
        if q == 8:
            # The omitted point determines both the tile and the selected block.
            good.add(frozenset(p for _, p in additions))
    assert sum(counts.values()) == 100000
    deg = Counter((len(a), sum(len(b) == len(a) + 1 and a < b for b in good)) for a in good)
    assert deg == {(0, 20): 1, (1, 4): 16, (1, 16): 4, (2, 0): 64}
    print("tested by additional block count", sorted(counts.items()))
    print("q=8 by additional block count", [(k, by_cost[k, 8]) for k in sorted(counts)])
    print("q=8 by (added blocks, further choices)", sorted(deg.items()))
    print("PASS")


if __name__ == "__main__":
    verify()
