"""Independent exact check on a 9 by 9 board. Python 3.10+, standard library."""
from collections import Counter
from functools import cache

M = 3
N = M * M
FULL = (1 << (N * N)) - 1


def point(i, j):
    return 1 << (N * i + j)


def bits(x):
    while x:
        p = x & -x
        yield p
        x ^= p


ROWS = tuple(sum(point(i, j) for j in range(N)) for i in range(N))
COLS = tuple(sum(point(i, j) for i in range(N)) for j in range(N))
TILES = tuple(sum(point(i, j) for i in range(N) for j in range(N)
                  if i // M == a and j // M == b)
              for a in range(M) for b in range(M))
CUTS = tuple((tile ^ p, p) for tile in TILES for p in bits(tile))
FACETS = ROWS + COLS + tuple(f for f, _ in CUTS)
CONTAINING = {p: tuple(f for f in FACETS if p & f) for p in bits(FULL)}
CONFLICT = {p: 0 for p in bits(FULL)}
for p in bits(FULL):
    for f in CONTAINING[p]:
        CONFLICT[p] |= f


@cache
def packing(x):
    """Include or exclude the least point. No two selected points share a facet."""
    if not x:
        return 0
    p = x & -x
    return max(packing(x ^ p), 1 + packing(x & ~CONFLICT[p]))


@cache
def cover(x):
    """Cover the least point by one facet, recurse on the remainder."""
    if not x:
        return 0
    remainders = {x & ~f for f in CONTAINING[x & -x]}
    # Rows always give an upper bound. Every facet has at most N points.
    best = N
    low = (x.bit_count() + N - 1) // N
    for y in sorted(remainders, key=lambda z: (z.bit_count(), z)):
        if 1 + (y.bit_count() + N - 1) // N >= best:
            continue
        if any(z != y and z & y == z for z in remainders):
            continue
        best = min(best, 1 + cover(y))
        if best == low:
            break
    return best


def inspect(group):
    union = 0
    for f in group:
        assert not union & f
        union |= f
    t = FULL ^ union
    q = cover(t)
    k = len(group)
    full_cost = k + q
    after = [k - 1 + cover(t | f) for f in group]
    # Only when deleting each block gives a strict reduction is there
    # an integral cap at which this is an inclusion-minimal failure.
    caps = tuple(range(max(after), full_cost))
    return q, packing(t), caps


def verify():
    omissions = tuple(point(i, j) for i, j in ((0, 0), (0, 3), (3, 6), (6, 6)))
    group = tuple(next(t for t in TILES if t & p) ^ p for p in omissions)
    assert len(CUTS) == 81 and len(FACETS) == 99
    t = FULL ^ sum(group)
    assert inspect(group) == (8, 7, (11,))
    print("base residual points, q, nu, caps", t.bit_count(), *inspect(group))
    for f in group:
        assert (cover(t | f), packing(t | f)) == (8, 8)
    print("four deletions each q=8 nu=8")
    count = Counter()
    for f, p in CUTS:
        if f in group:
            count["repeat"] += 1
        elif f & ~t:
            count["overlap"] += 1
        else:
            q, nu, caps = inspect(group + (f,))
            collision = any(line & p and line & sum(omissions) for line in ROWS + COLS)
            assert (q == 8) == (not collision)
            assert caps == (() if collision else (12,))
            count[(q, nu)] += 1
    assert count == {"repeat": 4, "overlap": 32, (8, 7): 20, (7, 7): 20, (7, 6): 5}
    print("tile additions repeat", count["repeat"], "overlap", count["overlap"])
    print("disjoint additions by (q,nu)", sorted((k, count[k]) for k in count if isinstance(k, tuple)))
    assert all(f & ~t for f in ROWS + COLS)
    print("disjoint additions by rows or columns", 0)
    print("PASS")


if __name__ == "__main__":
    verify()
