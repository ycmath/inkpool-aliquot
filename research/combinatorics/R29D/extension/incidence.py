"""Direct check of every disjoint family at each point-detector threshold."""
from collections import Counter
from itertools import combinations
from partitions import (EASY, MID, HARD, M, ROWS, COLS, orbit, pts, mask,
                        shift, costs, disjoint)


def families(fs, chosen=()):
    yield chosen
    for i, a in enumerate(fs):
        yield from families([b for b in fs[i+1:] if not b & a], chosen + (a,))


def record(fs):
    q = costs(fs)
    counts = Counter()
    hits = {}
    for g in families(fs):
        k = len(g)
        if k < 3:
            continue
        t = M ^ sum(g)
        cost = k + q(t)
        drop = max(k-1 + q(t | a) for a in g)
        # Test every possible cap, independently of the one-cap formula.
        caps = [r for r in range(1, 17) if drop <= r < cost]
        assert caps == ([cost-1] if all(q(t | a) == q(t) for a in g) else [])
        counts[k] += 1
        if caps:
            hits[g] = caps[0]
    return counts, hits


def transversal_test(fs, hits):
    squares = {shift(mask((0, 6, 9, 15)), i) for i in range(16)}
    trans = []
    quads = set()
    for choices in combinations(range(16), 4):
        v = mask(choices)
        if all((a & v).bit_count() == 1 for a in (*ROWS, *COLS, *squares)):
            trans.append(v)
            quad = tuple(sorted(s & ~v for s in squares))
            assert all(a in fs for a in quad) and disjoint(quad)
            quads.add(quad)
    triples = Counter(g for quad in quads for g in combinations(quad, 3))
    assert len(quads) == len(trans) == 16
    assert len(triples) == 64 and set(triples.values()) == {1}
    assert hits == ({g: 7 for g in quads} | {g: 6 for g in triples})
    q = costs(fs)
    witness = tuple(sorted(mask(g) for g in [(3, 10, 12), (2, 4, 13),
                                              (1, 7, 14), (0, 9, 15)]))
    assert witness in quads and pts(M ^ sum(witness)) == [5, 6, 8, 11]
    for j in range(5):
        assert all(q(M ^ sum(g)) == 4 for g in combinations(witness, j))
    print("  one completion per triple, four triples per quadruple")
    print("  witness", [pts(a) for a in witness], "residual", pts(M ^ sum(witness)))
    print("  costs by number of prescribed blocks", list(range(4, 9)))


for name, rg in [("easy", EASY), ("mid", MID), ("hard", HARD)]:
    seen = set()
    for h, m, _ in rg:
        seen.update(orbit(m))
        fs = sorted(a for a in seen if not any(a != b and a & b == a for b in seen))
        counts, hits = record(fs)
        print(name, h, "disjoint by size", sorted(counts.items()), "minimal by size and cap",
              sorted(Counter((len(g), r) for g, r in hits.items()).items()))
        if name == "hard" and h == 45:
            assert counts == {3: 424, 4: 322}
            transversal_test(fs, hits)
        else:
            assert not hits
print("PASS")
