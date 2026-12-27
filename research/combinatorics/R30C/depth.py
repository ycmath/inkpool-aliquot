"""Finite checks for recursive overlapping lower certificates. Python 3.10+.

Models in the extremal family are all k-subsets of m labels. Each facet is
a star. At fixed k the table is built for all m at once using the exact
integer recurrence; threshold predictions are computed separately.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


LIMIT = 128
SMALL = 5


def ceil_ratio(a, b):
    return (a + b - 1) // b


def predicted_depth(m, r):
    if r == 1:
        return 0
    k = m - r + 1
    if k == 1:
        return 1
    p, d = k, 0
    while p < m:
        p = ceil_ratio(k * p, k - 1) - 1
        d += 1
    return d


def graph_value(m, d):
    if d == 0:
        return 1
    s = 2**(d-1) + 1
    return m - max(1, m // s)


def stars(k, limit):
    # Before each ceiling, sum_i load(i)<=m. A test involving t labels
    # can return at most old[t]/t per unit of total load. Uniformly using
    # all copies of a maximizing t-label test attains that ratio.
    old = [0] * k + [1] * (limit-k+1)
    first = {k: 0}
    examples = {(k, 0): 1}
    d = 0
    while len(first) < limit-k+1:
        d += 1
        assert d <= limit
        new = [0] * (limit+1)
        best = k
        for m in range(k, limit+1):
            if old[m] * best > old[best] * m:
                best = m
            new[m] = ceil_ratio(m * old[best], best)
            assert old[m] <= new[m] <= m-k+1
            if new[m] == m-k+1:
                first.setdefault(m, d)
            if k == 2:
                assert new[m] == graph_value(m, d)
            if m in (5, 8, 12, 16):
                examples[m, d] = new[m]
        old = new
    return first, examples


def count_stars():
    cases = 0
    for k in range(1, LIMIT+1):
        first, examples = stars(k, LIMIT)
        for m, d in first.items():
            r = m-k+1
            assert d == predicted_depth(m, r)
            assert d <= r-1
            if r >= 2:
                assert (d == r-1) == (m >= 2*r-2)
            if k == 2:
                assert d == (m-2).bit_length()
                # Pairwise incompatible supports on graph edges use
                # disjoint label sets. A t-label complete graph has optimal
                # unrounded mass t/2, so this DP maximizes local ceilings.
                assert local_graph(m) == 2*m // 3
            cases += 1
        for m in (5, 8, 12, 16):
            if k == 2 or k == m//2:
                values = [1] + [examples[m, d] for d in range(1, first[m]+1)]
                print("m k", m, k, "models", comb(m, k), "stages", values)
    print("uniform star parameter cases", cases, "m <=", LIMIT)


def local_graph(m):
    score = [0] * (m+1)
    for t in range(2, m+1):
        score[t] = max((b+1)//2 + score[t-b] for b in range(2, t+1))
    return score[m]


def symmetric_plans():
    counts = 0
    # Check the balanced coefficient 1/C(m-1,t-1) using explicit label
    # incidences of subtests, not just the aggregate capacity identity.
    for m in range(2, 13):
        for t in range(1, m+1):
            load = [Fraction(0)] * m
            a = Fraction(1, comb(m-1, t-1))
            total = Fraction(0)
            for labels in combinations(range(m), t):
                total += a
                for i in labels:
                    load[i] += a
            assert load == [1] * m and total == Fraction(m, t)
            counts += 1
    print("explicit symmetric plans", counts)


def antichains(tail, seen=0, chosen=()):
    if seen == (1 << SMALL)-1:
        yield chosen
    for j, a in enumerate(tail):
        rest = [b for b in tail[j+1:] if (a & b) not in (a, b)]
        yield from antichains(rest, seen | a, chosen + (a,))


def check_transfer():
    # Enumerate all covering antichains on five named
    # models. Test every uniform witness, including collisions of images.
    full = (1 << SMALL)-1
    histogram = Counter()
    folds = 0
    for fs in antichains(list(range(1, full+1))):
        m = len(fs)
        covered = [0] * (1 << m)
        r = m
        for s in range(1, 1 << m):
            b = s & -s
            covered[s] = covered[s ^ b] | fs[b.bit_length()-1]
            if covered[s] == full:
                r = min(r, s.bit_count())
        k = m-r+1
        histogram[m, r] += 1
        images = set()
        for a in combinations(range(m), k):
            mask = sum(1 << i for i in a)
            rem = full ^ covered[((1 << m)-1) ^ mask]
            assert rem
            x = rem & -rem
            images.add(x)
            assert all(i in a for i, f in enumerate(fs) if x & f)
        if len(images) < comb(m, k):
            folds += 1
    print("five-model antichains", sum(histogram.values()), "folded maps", folds)
    assert sum(histogram.values()) == 6894 and folds > 0


if __name__ == "__main__":
    assert __debug__
    count_stars()
    symmetric_plans()
    check_transfer()
    print("PASS")
