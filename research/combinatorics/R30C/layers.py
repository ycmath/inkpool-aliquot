"""U=10 recursive certificates, using the adjacent residual.py (stdlib).

Cap b means all coefficients are nonnegative integer multiples of 1/b.
At level one, a test on a nonempty subset has value one. Replacing it
by a singleton it contains can only reduce loads, so the unrestricted
level-one value equals the ceiling of fractional point packing.
"""
from collections import Counter
from itertools import combinations
from residual import (FACETS, HARD, OPPOSITE, WITNESSES, exact_tables,
                      mask, points, symmetries, witness_table)


# At capacity 3 all minimal supports except HARD and the two opposite
# tiles have the threshold indicated in residual.WITNESSES.
THIRDS = {
    (0,): (3,),
    (2, 4): (3, 3),
    (2, 8): (3, 3),
    (0, 1, 4, 5): (1, 1, 1, 1),
    (2, 5, 8): (3, 3, 3),
    (2, 3, 6, 7, 8): (1, 1, 1, 1, 3),
    (1, 2, 4, 8, 10): (2, 1, 1, 2, 1),
    (3, 5, 10, 12): (3, 3, 3, 3),
    (1, 3, 4, 6, 9, 10, 12): (2, 1, 1, 2, 1, 1, 2),
}

BRIDGE = (0,) + OPPOSITE
ALIGNED = (0, 1) + OPPOSITE
DIAGONAL = (1, 2, 3, 4, 6, 7, 8, 9, 12, 13)


def lower(cap, tests):
    # List of triples (support, integer charge, certified value).
    for f in FACETS:
        assert sum(w for s, w, _ in tests if mask(s) & f) <= cap
    return (sum(w * v for _, w, v in tests) + cap - 1) // cap


def point_bound(s, cap, weights):
    assert len(s) == len(weights) and all(w > 0 for w in weights)
    return lower(cap, [((i,), w, 1) for i, w in zip(s, weights)])


def upper(s, scale, cover):
    # Repeated allowed blocks give a scaled upper bound on point mass.
    assert all(any(mask(b) & f == mask(b) for f in FACETS) for b, _ in cover)
    assert all(sum(w for b, w in cover if i in b) == scale for i in s)
    return sum(w for _, w in cover)


def orbit(s):
    return {mask(g[i] for i in s) for g in symmetries()}


def propagate(n, certificates):
    values = [0] * n
    for s, k in certificates.items():
        values[s] = k
    for s in range(1, n):
        values[s] = max(values[s], max(values[s ^ (1 << i)] for i in points(s)))
    return values


def check():
    assert __debug__
    q, _ = exact_tables()
    table = witness_table()
    for k in table:
        assert all(q[s] == k for s in table[k])
    assert set(THIRDS) == {s for _, s, _, _ in WITNESSES} - {HARD, OPPOSITE}
    first = {}
    for s, weights in THIRDS.items():
        k = point_bound(s, 3, weights)
        assert k == q[mask(s)]
        first.update(dict.fromkeys(orbit(s), k))

    # Two explicit fractional point-packing upper bounds. Exact checking
    # for the opposite tiles alone is also included here.
    assert upper(OPPOSITE, 3, [(b, 1) for side in (OPPOSITE[:4], OPPOSITE[4:])
                               for b in combinations(side, 3)]) == 8
    assert point_bound(OPPOSITE, 3, (1,) * 8) == 3
    bounds = [((0, 2, 3), 1), ((0, 8, 12), 1), ((3, 6, 7), 1),
              ((2, 6, 7), 1), ((9, 12, 13), 1), ((8, 9, 13), 1)]
    assert upper(BRIDGE, 2, bounds) == 6
    assert point_bound((0, 7, 13), 1, (1, 1, 1)) == 3
    exceptional = orbit(OPPOSITE) | orbit(BRIDGE)
    assert len(exceptional) == 18
    assert all(q[s] == 4 for s in exceptional)

    # All level-one lower bounds can use a common denominator of 6.
    # 19/6 is the exact fractional optimum in the aligned case, so no
    # smaller common denominator can attain its level-one ceiling.
    assert upper(ALIGNED, 6, [
        ((0, 1, 2, 3), 3), ((0, 8, 12), 3), ((1, 9, 13), 3),
        ((3, 6, 7), 3), ((2, 6, 7), 3), ((9, 12, 13), 1),
        ((8, 12, 13), 1), ((8, 9, 13), 1), ((8, 9, 12), 1),
    ]) == 19
    assert all((19*d)//6 == 3*d for d in range(1, 6))
    unrestricted = dict(first)
    for s, w in [(HARD, (4, 1, 1, 3, 2, 4, 2, 2)),
                 (ALIGNED, (2, 2, 1, 1, 4, 1, 2, 2, 2, 2)),
                 (DIAGONAL, (2,) * 10)]:
        assert point_bound(s, 6, w) == 4
        unrestricted.update(dict.fromkeys(orbit(s), 4))
    unrestricted.update(dict.fromkeys(exceptional, 3))
    level1 = propagate(len(q), unrestricted)
    assert {s for s, v in enumerate(level1) if v < q[s]} == exceptional
    assert all(v == q[s] - int(s in exceptional) for s, v in enumerate(level1))

    # Two-stage certificates. A tile can be certified at level one
    # by charging each of its four points one unit at capacity 3.
    tile = (2, 3, 6, 7)
    for t in (tile, OPPOSITE[4:]):
        assert point_bound(t, 3, (1, 1, 1, 1)) == 2
    for b in (2, 3):
        assert lower(b, [(tile, b, 2), (OPPOSITE[4:], b, 2)]) == 4
        tests = [(tile, b-1, 2)] + [((i,), 1, 1) for i in (0, 7, 9, 10)]
        tests.append(((12,), b-1, 1))
        assert all(mask(s) & mask(HARD) == mask(s) for s, _, _ in tests)
        assert lower(b, tests) == 4
    two_stage = dict(first)
    two_stage.update(dict.fromkeys(orbit(HARD) | orbit(OPPOSITE), 4))
    assert propagate(len(q), two_stage) == q

    # A uniform capacity <=2 never proves even the full tile costs two.
    # Any three unit subtests in a tile can be met by one allowed triple,
    # taking one point from each and extending if necessary. Inductively
    # at most two units of tests, each worth one, give a bound of one.
    assert all(any(mask(v) & f == mask(v) for f in FACETS)
               for v in combinations(tile, 3))
    print("one-step exceptions, by size",
          sorted(Counter(s.bit_count() for s in exceptional).items()))
    print("one-step exact", len(q)-len(exceptional), "of", len(q))
    print("least common capacity matching unrestricted level one", 6)
    print("depth two, capacities (3,2) and (3,3), exact", len(q))
    print("least uniform capacity allowing eventual exactness", 3)
    print("PASS")


if __name__ == "__main__":
    check()
