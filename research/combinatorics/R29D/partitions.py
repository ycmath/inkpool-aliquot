"""Partition witnesses and exact bounds. Siblings R29B and R28A on PYTHONPATH."""
from collections import Counter
from functools import cache
from itertools import combinations
from atlas import EASY, MID, HARD, orbit


def sub(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0


def pts(x):
    return [j for j in range(x.bit_length()) if x >> j & 1]


def mask(xs):
    return sum(1 << j for j in set(xs))


def shift(a, d):
    return mask(j ^ d for j in pts(a))


def disjoint(items):
    union = 0
    for a in items:
        if a & union:
            return False
        union |= a
    return True


def costs(fs):
    @cache
    def q(x):
        if not x:
            return 0
        return 1 + min(q(x & ~a) for a in fs if a & (x & -x))
    return q


def check(full, fs, parts, limit):
    got = set()
    for part in parts:
        assert 1 <= len(part) <= limit and disjoint(part) and sum(part) == full
        for cell in part:
            assert cell and any(cell & f == cell for f in fs)
            got.add(cell)
    assert set(fs) <= got


def profile(fs, full):
    good = set().union(*(set(sub(f)) for f in fs))
    fail = Counter(u.bit_count() for u in range(1, full + 1)
                   if u not in good and all(u ^ (1 << i) in good for i in pts(u)))
    return len(good), max(fail, default=0)


M = 65535
ROWS, COLS = [tuple(mask(j for j in range(16) if j & axes == v)
                    for v in sorted(sub(axes))) for axes in (9, 6)]
BITS = [tuple(mask(j for j in range(16) if (j >> i) & 1 == v)
              for v in (0, 1)) for i in range(4)]
HALVES = set().union(*BITS)
LINES = set(ROWS + COLS)


def middle(extra, size):
    assert all(f & a for f in extra for a in HALVES)
    assert all(a & b or a ^ b == M for a, b in combinations(HALVES, 2))
    parts = list(BITS)
    if size == 7:
        assert all(a & b for a, b in combinations(extra, 2))
        for a in sorted(extra):
            parts.append((a,) + tuple(c & ~a for c in BITS[0]))
        lower = 4 + len(extra)
    else:
        assert not any(disjoint(group) for group in combinations(extra, 3))
        lower = 4 + len(extra) // 2
        options = [(0x117, 7)] if size == 5 else [(0x157, 11), (0x317, 7)]
        for base, delta in options:
            for i in range(16):
                if i < (i ^ delta):
                    a, b = shift(base, i), shift(base, i ^ delta)
                    parts.append((a, b, M ^ (a | b)))
    assert len(parts) == lower
    return parts


def triples(fs, q):
    extra = sorted(fs - LINES)
    squares = sorted({shift(mask((0, 6, 9, 15)), i) for i in range(16)}, key=lambda s: min(pts(s)))
    assert len(squares) == 4 and disjoint(squares)
    assert set(extra) == {s ^ (1 << j) for s in squares for j in pts(s)}
    hist = [Counter(k + q(M ^ sum(g)) for g in combinations(extra, k) if disjoint(g))
            for k in (2, 3, 4)]
    assert min(hist[1]) == 6 and len(extra) == 16
    five = []
    for axis, lines in [(0, ROWS), (1, COLS)]:
        for bit in (0, 1):
            band = [s for s in squares if (min(pts(s)) >> axis) & 1 == bit]
            assert len(band) == 2
            for offset in ((0, 15) if axis == 0 else (6, 9)):
                missing = mask(min(pts(s)) ^ offset for s in band)
                five.append(tuple(s & ~missing for s in band) + (missing,) +
                            tuple(f for f in lines if not f & sum(band)))
    assert len(five) == 8
    check(M, fs, five, 5)
    clique = [a for a in extra if a & squares[0]] + [ROWS[0], COLS[0]]
    assert len(clique) == 6 and all(a & b for a, b in combinations(clique, 2))
    six = [ROWS, COLS]
    for i in range(4):
        missing = mask(pts(s)[i] for s in squares)
        six.append(tuple(s & ~missing for s in squares) +
                   tuple(f & missing for f in ROWS if f & missing))
    check(M, fs, six, 6)
    assert len(six) == len(clique)
    print("  disjoint triples grouped by outputs", [sorted(c.items()) for c in hist])
    return len(five), len(six)

def calibrations():
    for name, regime in [("easy", EASY), ("mid", MID), ("hard", HARD)]:
        seen = set()
        for height, rep, _ in regime:
            seen.update(orbit(rep))
            fs = {a for a in seen if not any(a != b and a & b == a for b in seen)}
            q = costs(fs)
            r = max(1 + q(M ^ f) for f in fs)
            n, h = profile(fs, M)
            if fs == {M}:
                parts = [(M,)]
            elif fs == LINES:
                assert all(a & b for a in ROWS for b in COLS)
                parts = [ROWS, COLS]
            elif fs == HALVES:
                assert all(a & b for a, b in combinations([p[0] for p in BITS], 2))
                parts = BITS
            elif HALVES < fs:
                parts = middle(fs - HALVES, rep.bit_count())
            else:
                assert LINES < fs and r == 5
                m_r, m = triples(fs, q)
                parts = None
            if parts:
                check(M, fs, parts, r)
                m = m_r = len(parts)
            print(name, height, "feasible", n, "q h r_min m_at_min m_free",
                  q(M), h, r, m_r, m)


def all_partitions(x, good):
    if not x:
        yield ()
        return
    first = x & -x
    for a in sub(x ^ first):
        if a | first in good:
            for p in all_partitions(x ^ a ^ first, good):
                yield (a | first,) + p


def example(k, t):
    # k vertical pairs, two full rows, t-2 isolated points.
    rows = ((1 << (k + 1)) - 1, ((1 << (k + 1)) - 1) << (k + 1))
    cols = tuple((1 << i) + (1 << (i + k + 1)) for i in range(k))
    isolated = tuple(1 << (2*k + 2 + i) for i in range(t - 2))
    fs = rows + cols + isolated
    full = (1 << (2*k + t)) - 1
    good = set().union(*(set(sub(a)) for a in fs))
    q = costs(fs)
    assert q(full) == t and profile(fs, full)[1] == 2
    count, best = 0, {}
    for p in all_partitions(full, good):
        count += 1
        use = tuple(a for a in cols if a in p)
        best[use] = min(best.get(use, 100), len(p))
    for j in range(k+1):
        for group in combinations(cols, j):
            assert best[group] == j + t == j + q(full ^ sum(group))
    assert len(best) == 2**k
    values = []
    for r in range(t+1, t+k+1):
        parts = [rows + isolated]
        for i in range(0, k, r-t):
            group = cols[i:i+r-t]
            parts.append(group + tuple(a & ~sum(group) for a in rows) + isolated)
        check(full, fs, parts, r)
        assert len(parts) == 1 + (k + r-t - 1) // (r-t)
        values.append(len(parts))
    print("k t", k, t, "n", 2*k+t, "valid partitions", count,
          "m from r=t+1", values, "first cap for all columns", best[cols])


def rigidity(k):
    rows = ((1 << (k+1)) - 1, ((1 << (k+1)) - 1) << (k+1))
    pairs = tuple((1 << i) + (1 << (i+k+1)) for i in range(k+1))
    cols = pairs[:-1]
    full = sum(rows)
    small = rows + cols
    good = set().union(*(set(sub(a)) for a in small))
    # Every optional cross edge by itself forces a triangle containing a maximal pair.
    count = 0
    for a in pts(rows[0]):
        for b in pts(rows[1]):
            e = mask((a, b))
            if e in pairs:
                continue
            choices = [f for f in cols if f & e]
            assert choices
            w = e | choices[0]
            assert w.bit_count() == 3 and w not in good
            assert all(mask(p) in good | {e} for p in combinations(pts(w), 2))
            count += 1
    assert count == k*(k+1)
    # The entire upper family of transversals and pairs.
    trans = {v | ((rows[0] ^ v) << (k+1)) for v in sub(rows[0])}
    fs = trans | set(cols)
    assert all(f & a for f in cols for a in trans)
    assert all(a & b or a ^ b == full for a, b in combinations(trans, 2))
    q = costs(fs)
    assert q(full) == 2 and profile(fs, full)[1] == 3
    for j in range(k+1):
        for group in combinations(cols, j):
            assert q(full ^ sum(group)) == 2
    for r in range(3, k+3):
        parts = [(a, full ^ a) for a in trans if a < (full ^ a)]
        for i in range(0, k, r-2):
            group = cols[i:i+r-2]
            parts.append(group + tuple(a & ~sum(group) for a in rows))
        check(full, fs, parts, r)
        assert len(parts) == 2**k + (k + r-3) // (r-2)
    print("rigidity k", k, "cross edges", count, "small vs large free", 2, len(parts))


if __name__ == "__main__":
    calibrations()
    for k, t in [(3, 2), (4, 2), (4, 3), (5, 2), (6, 2)]:
        example(k, t)
    for k in range(3, 7):
        rigidity(k)
    print("PASS")
