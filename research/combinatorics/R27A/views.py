"""Enumerate all unordered nontrivial lossless product views of row supports.
Input: the R25A cases.json file. Column names and point labels are never used.
Usage: python3 -B views.py /path/to/cases.json
Python >=3.10, exact integer arithmetic, no sampling.
"""
import json
import sys
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def kernel(values):
    return sum((values[i] == values[j]) << k
               for k, (i, j) in enumerate(combinations(range(len(values)), 2)))


def classes(n, mask):
    """Canonical row labels for the equivalence closure of a set of pairs."""
    parent = list(range(n))

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    for k, (i, j) in enumerate(combinations(range(n), 2)):
        if (mask >> k) & 1:
            parent[root(i)] = root(j)
    keys = {}
    return tuple(keys.setdefault(root(i), len(keys)) for i in range(n))


def all_views(rows):
    """Return every cut up to side exchange and equality of projection kernels."""
    n = len(rows)
    assert n > 0 and len(set(rows)) == n and len({len(r) for r in rows}) == 1
    universal = (1 << comb(n, 2)) - 1
    columns = [kernel(col) for col in zip(*rows)]
    assert universal not in columns, "remove constant columns first"

    counts = {universal: 1}
    for col in columns:
        nxt = counts.copy()
        for mask, multiplicity in counts.items():
            nxt[mask & col] = nxt.get(mask & col, 0) + multiplicity
        counts = nxt
    assert sum(counts.values()) == 2**len(columns)

    # A factor has r equal fibers of size n/r, hence r*binom(n/r,2) pairs.
    admissible = {r * comb(n // r, 2): r for r in range(2, n) if n % r == 0}
    balanced = defaultdict(list)
    for mask in sorted(counts):
        r = admissible.get(mask.bit_count())
        if r is not None and set(Counter(classes(n, mask)).values()) == {n // r}:
            balanced[r].append(mask)

    def saturation(mask):
        return tuple(j for j, c in enumerate(columns) if c & mask == mask)

    cuts = []
    for r, left in sorted(balanced.items()):
        for a in left:
            for b in balanced.get(n // r, ()):
                if a < b and not (a & b):
                    A, B = saturation(a), saturation(b)
                    assert A and B and not (set(A) & set(B))
                    assert kernel([tuple(x[j] for j in A) for x in rows]) == a
                    assert kernel([tuple(x[j] for j in B) for x in rows]) == b
                    cuts.append((a, b, A, B, counts[a] * counts[b]))
    return len(counts), {k: len(v) for k, v in sorted(balanced.items())}, cuts


def common_coordinates(n, cuts):
    """Keep the nonconstant quotient for each side pattern, pruning constants."""
    labels = [tuple(range(n))]
    for a, b, *_ in cuts:
        levels = [classes(n, kernel(c) | side) for c in labels for side in (a, b)]
        labels = [v for v in levels if len(set(v)) > 1]
    labels = sorted(c for c in labels if len(set(c)) > 1)
    tuples = [tuple(c[i] for c in labels) for i in range(n)]
    assert len(set(tuples)) == prod(len(set(c)) for c in labels) <= n
    return labels


def projectors(n, cuts):
    for a, b, *_ in cuts:
        s, t = classes(n, a), classes(n, b)
        lookup = dict(zip(zip(s, t), range(n)))
        assert len(lookup) == n
        yield tuple(tuple(lookup[s[x], t[z]] for x in range(n)) for z in range(n)), \
              tuple(tuple(lookup[s[z], t[x]] for x in range(n)) for z in range(n))


def commute(n, cuts):
    for P, Q in combinations(projectors(n, cuts), 2):
        for p in P:
            for q in Q:
                for pi, qi in zip(p, q):
                    for i in range(n):
                        if pi[qi[i]] != qi[pi[i]]:
                            return False
    return True


def dimensions(factors):
    return sorted(len(set(c)) for c in factors)


def inspect(rows):
    n = len(rows)
    k, balanced, cuts = all_views(rows)
    full = [cut for cut in cuts if len(cut[2]) + len(cut[3]) == len(rows[0])]
    raw = dimensions(common_coordinates(n, full))
    assert prod(raw) == n
    factors = common_coordinates(n, cuts)
    dims = dimensions(factors)
    assert (prod(dims) == n) == commute(n, cuts)
    info = dict(n=n, columns=len(rows[0]), kernels=k, balanced=balanced,
                all_column_factors=raw, subset_pairs=sum(c[-1] for c in cuts),
                kernel_pairs=len(cuts), full_pairs=len(full), common_factors=dims,
                quotient_size=prod(dims))
    return info, cuts, factors


def main(path):
    cases = json.loads(Path(path).read_text())
    assert sorted(c["id"] for c in cases) == list(range(28))
    total_pairs = total_views = constants = 0
    for c in cases:
        rows = c["replies"]
        rec, cuts, factors = inspect(rows)
        total_pairs += rec["subset_pairs"]
        total_views += len(cuts)
        if len(rows) == 1:
            constants += 1
            continue
        assert rec["quotient_size"] == len(rows)
        print("case", c["id"], json.dumps(rec, separators=(",", ":")))
        if c["id"] == 27:
            assert rec["subset_pairs"] == 50 and dimensions(factors) == [2] * 4
            for _, _, A, B, count in cuts:
                print("  saturated columns (zero based)", A, B, "multiplicity", count)
            scopes = Counter()
            for j in range(len(rows[0])):
                true = {i for i, r in enumerate(rows) if r[j] == "1"}
                scope = tuple(k for k, f in enumerate(factors)
                              if len({f[i] for i in true}) == 1)
                assert len(scope) == 2
                assert {i for i in range(len(rows))
                        if all(factors[k][i] == factors[k][min(true)] for k in scope)} == true
                scopes[scope] += 1
            assert len(scopes) == 4 and set(scopes.values()) == {4}
            assert all(sum(i in s for s in scopes) == 2 for i in range(4))
            print("  scopes and multiplicities", sorted(scopes.items()))
    print("all subset pairs", total_pairs, "kernel pairs", total_views, "constant tables", constants)
    # Three pairwise independent bit columns. Every pair gives a product view
    # but no simultaneous product addresses realize the three views.
    xor = ["000", "011", "101", "110"]
    rec, cuts, _ = inspect(xor)
    assert rec["kernel_pairs"] == 3 and rec["quotient_size"] == 1
    assert all(dimensions(common_coordinates(4, pair)) == [2] for pair in combinations(cuts, 2))
    print("xor", json.dumps(rec, separators=(",", ":")))
    print("PASS")


if __name__ == "__main__":
    main(sys.argv[1])
