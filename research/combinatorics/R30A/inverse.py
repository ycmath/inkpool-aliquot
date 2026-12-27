"""Map anonymous block IDs to case 27. Derive the tests from R29B."""
from itertools import combinations, product
from collections import Counter
from partitions import HARD, M, LINES, mask, orbit, disjoint, costs
from erasure import H, QUADS


def model(i, u, v):
    band, stack = ((0, 0), (0, 1), (1, 1), (1, 0))[i]
    row, column = (u, v) if i % 2 else (v, u)
    x, y = row ^ stack, column ^ band
    return x + 2*y + 4*(y ^ stack) + 8*(x ^ band)


X = [model(i, u, v) for i, u, v in product(range(4), range(2), range(2))]
assert sorted(X) == list(range(16))
TILES = [mask(X[i:i+4]) for i in range(0, 16, 4)]
BLOCK = [TILES[i//4] ^ (1 << x) for i, x in enumerate(X)]
F = set(LINES) | set(BLOCK)
assert F == set().union(*(orbit(rep) for _, rep, _ in HARD))


def residuals(k):
    return {g: M ^ sum(BLOCK[i] for i in g) for g in combinations(range(16), k)
            if disjoint(BLOCK[i] for i in g)}


def pairs(g):
    return {mask((X[a], X[b])) for a, b in combinations(g, 2)}


def main():
    q = costs(F)
    A, B = residuals(3), residuals(4)
    assert {g for g, t in A.items() if q(t) == 4} == H
    assert {g for g, t in B.items() if q(t) == 4} == QUADS
    assert all(B[g] == mask(X[a] for a in g) for g in QUADS)
    bad = {mask(p) for p in combinations(range(16), 2)
           if not any(mask(p) & f == mask(p) for f in F)}
    assert bad == set().union(*(pairs(g) for g in QUADS))
    tests = {t: set() for t in H}
    for e in bad:
        q1 = costs(F | {e})
        assert q1(M) == 4
        for t in H:
            if q1(A[t]) < 4:
                tests[t].add(e)
        assert {g for g in QUADS if q1(B[g]) < 4} == {g for g in QUADS if e in pairs(g)}
    diag = {mask((X[i], X[j])) for i in range(8) for j in range(8, 16)
            if j//4 == i//4 + 2}
    assert len(diag) == len(bad - diag) == 32
    assert Counter(sum(e in s for s in tests.values()) for e in bad) == {2:32, 4:32}
    assert all(sum(e in s for s in tests.values()) == 2 for e in diag)
    chosen = set()
    for g in QUADS:
        targets = pairs(g)
        parity = sum((v >> 1) & 1 for v in g) % 2
        for i in range(4):
            t = tuple(v for j, v in enumerate(g) if j != i)
            center = X[g[(i+2) % 4]]
            star = {e for e in targets if e >> center & 1}
            assert tests[t] == star and len(star & diag) == 1
            if (i+2) % 4 in (2*parity, 2*parity+1):
                chosen.add(t)
        assert all(not targets <= tests[a] | tests[b] for a,b in combinations(H, 2))
        assert all(targets <= set().union(*(tests[t] for t in ts))
                   for ts in combinations(list(combinations(g, 3)), 3))
    assert len(chosen) == 32 and set().union(*(tests[t] for t in chosen)) == bad
    print("missing point by anonymous block ID", X)
    print("triples", len(H), "quadruples", len(QUADS), "forbidden pairs", len(bad))
    print("one-pair witnesses per record", sorted(Counter(map(len, tests.values())).items()))
    print("queries for one positive quadruple 3, for all 32")
    print("chosen positive triple IDs", sorted(chosen))
    print("PASS")


if __name__ == "__main__":
    main()
