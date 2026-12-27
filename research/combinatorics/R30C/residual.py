"""Exact U=10 final-regime cover and point-packing certificates.

Rows and columns are 0..3, grouped in consecutive pairs. Position j=4*r+c.
No solver or third-party dependencies. Run with Python 3.10+ and assertions.
"""
from collections import Counter
from itertools import combinations, permutations, product


def mask(points):
    return sum(1 << x for x in set(points))


def points(s):
    while s:
        x = s & -s
        yield x.bit_length() - 1
        s ^= x


ROWS = tuple(mask(range(r, r + 4)) for r in range(0, 16, 4))
COLS = tuple(mask(range(c, 16, 4)) for c in range(4))
TILES = tuple(mask(i + d for d in (0, 1, 4, 5)) for i in (0, 2, 8, 10))
FACETS = ROWS + COLS + tuple(t ^ (1 << i) for t in TILES for i in points(t))
ALL = (1 << 16) - 1
SINGLE = (0,)
HARD = (0, 2, 3, 6, 7, 9, 10, 12)
OPPOSITE = (2, 3, 6, 7, 8, 9, 12, 13)

# Threshold, support, integer mass at capacity 4, orbit size.
# For opposite tiles use two separate rounded certificates.
WITNESSES = (
    (1, SINGLE, (4,), 16),
    (2, (2, 4), (4, 4), 32),
    (2, (2, 8), (4, 4), 32),
    (2, (0, 1, 4, 5), (2, 1, 1, 1), 4),
    (3, (2, 5, 8), (4, 4, 4), 64),
    (3, (2, 3, 6, 7, 8), (2, 1, 1, 1, 4), 16),
    (3, (1, 2, 4, 8, 10), (2,) * 5, 64),
    (4, (3, 5, 10, 12), (4,) * 4, 16),
    (4, (1, 3, 4, 6, 9, 10, 12), (2,) * 7, 64),
    (4, HARD, (2, 1, 1, 1, 2, 2, 2, 2), 64),
    (4, OPPOSITE, None, 2),
)


def symmetries():
    perms = [p for p in permutations(range(4)) if p[0] // 2 == p[1] // 2]
    for rp, cp in product(perms, repeat=2):
        yield tuple(4 * rp[i // 4] + cp[i % 4] for i in range(16))
        yield tuple(4 * rp[i % 4] + cp[i // 4] for i in range(16))


def mass_bound(support, weights):
    assert len(support) == len(set(support)) == len(weights)
    assert all(0 < v <= 4 for v in weights)
    for f in FACETS:
        assert sum(v for i, v in zip(support, weights) if f >> i & 1) <= 4
    return (sum(weights) + 3) // 4


def witness_table():
    group = set(symmetries())
    assert len(group) == 128
    for g in group:
        assert {mask(g[i] for i in points(f)) for f in FACETS} == set(FACETS)
    table = {k: set() for k in range(1, 5)}
    for k, support, weight, n in WITNESSES:
        if weight is None:
            left, right = support[:4], support[4:]
            assert all(not (f & mask(left) and f & mask(right)) for f in FACETS)
            assert sum(mass_bound(t, (2, 1, 1, 1)) for t in (left, right)) == k
        else:
            assert mass_bound(support, weight) == k
        orbit = {mask(g[i] for i in support) for g in group}
        assert len(orbit) == n and not (table[k] & orbit)
        table[k].update(orbit)
        print("q >=", k, "support", support, "copies", n)
    return table


def check_fractional_bounds():
    # Sum indicated facet inequalities. Every support point appears four
    # times, and the sum of the right sides at capacity 1 is 13.
    upper = (
        ((0, 2, 3), 1), ((9, 10), 3), ((0, 12), 3), ((2, 6, 10), 1),
        ((3, 6, 7), 2), ((2, 6, 7), 1), ((2, 3, 7), 1), ((9, 12), 1),
    )
    assert all(any(mask(block) & f == mask(block) for f in FACETS)
               for block, _ in upper)
    assert all(sum(v for block, v in upper if i in block) == 4 for i in HARD)
    assert sum(v for _, v in upper) == 13
    # Equality and the denominator lower bound follow by integer arithmetic.
    w = next(w for _, s, w, _ in WITNESSES if s == HARD)
    assert sum(w) == 13
    assert all(13 * d // 4 == 3 * d for d in (1, 2, 3))
    # Even ceilings on separate incompatible subregions cannot avoid a
    # four-unit capacity for HARD. A split certificate would remain valid
    # on the union of its positive supports, hence all of this minimal
    # witness. Its point-compatibility graph is connected.
    reached = 1 << HARD[0]
    while True:
        nxt = reached
        for f in FACETS:
            if f & reached:
                nxt |= f & mask(HARD)
        if nxt == reached:
            break
        reached = nxt
    assert reached == mask(HARD)
    # Every opposite tile point lies in three of its four triples.
    # Thus for two opposite tiles total mass at capacity 1 is at most
    # 8/3 (equal weights 1/3 attain this). A single ceiling gives only 3.
    triples = [f for f in FACETS if f & mask(OPPOSITE) == f]
    assert len(triples) == 8
    assert all(sum((f >> i) & 1 for f in triples) == 3 for i in OPPOSITE)
    assert all((f & mask(OPPOSITE)).bit_count() <= 3 for f in FACETS)
    print("fractional mass on hard support 13/4, on opposite tiles 8/3")


def exact_tables():
    # Any cover uses a block through the first point; remove all that
    # block covers. Packing either omits that point or skips its neighbors.
    through = [[f for f in FACETS if f >> i & 1] for i in range(16)]
    neighbors = [mask(j for f in group for j in points(f)) for group in through]
    q = [0] * (ALL + 1)
    nu = [0] * (ALL + 1)
    for s in range(1, ALL + 1):
        x = s & -s
        i = x.bit_length() - 1
        q[s] = 1 + min(q[s & ~f] for f in through[i])
        nu[s] = max(nu[s ^ x], 1 + nu[s & ~neighbors[i]])
    return q, nu


def check_all():
    assert __debug__
    table = witness_table()
    q, nu = exact_tables()
    minimal = {k: set() for k in range(1, 5)}
    lower = [0] * (ALL + 1)
    for s in range(1, ALL + 1):
        assert nu[s] <= q[s] <= 4
        if all(q[s ^ (1 << i)] < q[s] for i in points(s)):
            minimal[q[s]].add(s)
    assert minimal == table
    for k, supports in table.items():
        for s in supports:
            lower[s] = k
    # Exact propagation of monotone lower certificates to all supersets.
    for s in range(1, ALL + 1):
        lower[s] = max(lower[s], max(lower[s ^ (1 << i)] for i in points(s)))
    assert lower == q
    check_fractional_bounds()
    print("minimal support counts", [len(table[k]) for k in range(1, 5)])
    stats = Counter(zip(nu, q))
    gaps = Counter(b - a for a, b in zip(nu, q))
    print("(nu, q) frequencies", sorted(stats.items()))
    print("gap frequencies", sorted(gaps.items()))
    assert gaps == {0: 64334, 1: 1200, 2: 2}
    print("PASS")


if __name__ == "__main__":
    check_all()
