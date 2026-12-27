"""Exact stability for R29's positive incidence records, standard Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

# Tile i carries the values on cyclic coordinates i, i+1.
QUADS = {tuple(4*i + 2*b[i] + b[(i+1) % 4] for i in range(4))
         for b in product((0, 1), repeat=4)}
H = {t for q in QUADS for t in combinations(q, 3)}
CODEG = Counter(e for t in H for e in combinations(t, 2))
MASKS = tuple(sum(1 << x for x in t) for t in H)
ORDER = (0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15)


def relabel(records, f):
    return frozenset(tuple(sorted(f[x] for x in e)) for e in records)


def complete(records):
    edges = set(e for t in records for e in combinations(t, 2))
    adj = {x: {y for y in range(16) if (min(x, y), max(x, y)) in edges}
           for x in range(16)}
    triangles = {t for t in combinations(range(16), 3)
                 if all(p in edges for p in combinations(t, 2))}
    out = {}
    for x, y, z in sorted(triangles):
        common = adj[x] & adj[y] & adj[z]
        assert len(common) == 1
        out[x, y, z] = next(iter(common))
    return out


@lru_cache(None)
def hist(mask):
    # Incidences grouped by exact intersection with assigned vertex labels.
    return Counter(t & mask for t in MASKS)


def bounded_search(limit):
    src = []
    used = 0
    for v in ORDER:
        used |= 1 << v
        src.append([(tuple(i for i in ORDER if a >> i & 1), count)
                    for a, count in sorted(hist(used).items())])
    nodes, final, copies = Counter(), Counter(), set()
    f = [0]*16
    bits = [1]*16

    def visit(n, image):
        nodes[n] += 1
        target = hist(image)
        lost = 0
        for indices, count in src[n-1]:
            key = 0
            for i in indices:
                key |= bits[i]
            deficit = count - target.get(key, 0)
            if deficit > 0:
                lost += deficit
                if lost > limit:
                    return
        if n == 16:
            other = relabel(H, f)
            assert len(H - other) == lost
            final[lost] += 1
            if lost:
                copies.add(other)
            return
        remaining = 65535 ^ image
        v = ORDER[n]
        while remaining:
            b = remaining & -remaining
            remaining ^= b
            f[v], bits[v] = b.bit_length() - 1, b
            visit(n + 1, image | b)
    # Transitivity on the source labels permits f(0)=0 without losing copies.
    visit(1, 1)
    return nodes, final, copies


def main():
    assert len(H) == 64 and len(QUADS) == 16
    W = complete(H)
    assert W.keys() == H
    assert {tuple(sorted(t+(x,))) for t, x in W.items()} == QUADS
    assert Counter(CODEG.values()) == {2: 32, 4: 32}
    nodes, final, copies = bounded_search(12)
    expected = set()
    for (x, y), c in CODEG.items():
        if c != 4:
            continue
        f = list(range(16))
        f[x], f[y] = y, x
        expected.add(relabel(H, f))
    assert final == {0: 8, 12: 256} and len(copies) == 32 and copies == expected
    assert len({frozenset(H & other) for other in copies}) == 32
    for other in copies:
        D = complete(other)
        assert sum(W[t] != D[t] for t in H & other) == 4
    f = list(range(16))
    f[0], f[4] = 4, 0
    other = relabel(H, f)
    D = complete(other)
    diff = sorted((t, W[t], D[t]) for t in H & other if W[t] != D[t])
    assert diff[0] == ((2, 8, 13), 4, 0)
    print('levels 1..16 visited', [nodes[i] for i in range(1, 17)])
    print('normalized maps by loss', sorted(final.items()))
    print('nearest relabelings as distinct systems', len(copies))
    print('common records under swap 0,4', len(H & other))
    print('ambiguous fourth blocks', diff)
    print('PASS')


if __name__ == '__main__':
    main()
