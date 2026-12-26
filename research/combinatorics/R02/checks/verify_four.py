"""Exact exploratory check for four ordered balanced cuts on eight colors."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json

from verify_triples import cuts, sign, edges, rho


def run():
    m = 4
    n = len(cuts(m))
    vectors = [sign(cut, m) for cut in cuts(m)]
    edge_sets = list(map(edges, vectors))
    full = (1 << (2 * m)) - 1
    distances = [[(m * m - rho(a, b) ** 2) // 2
                  for b in vectors] for a in vectors]

    def pair_counts(i, j):
        return Counter(e | f for e in edge_sets[i]
                       for f in edge_sets[j] if not e & f)

    pairs = {(i, j): pair_counts(i, j)
             for i, j in combinations_with_replacement(range(n), 2)}
    ratios = {}
    for i, j, k in combinations_with_replacement(range(n), 3):
        idx = (0, i, j, k)
        total = sum(distances[x][y] for x, y in combinations(idx, 2))
        # Two disjoint pairs must use complementary four-color subsets.
        actual = sum(w * pairs[j, k][full ^ u] for u, w in pairs[0, i].items())
        deficit = 576 - actual
        assert 0 <= deficit <= 12 * total
        profile = ''.join(map(str, sorted(Counter(idx).values(), reverse=True)))
        if not total:
            assert deficit == 0 and profile == '4'
        else:
            ratios.setdefault(profile, []).append(Fraction(deficit, total))
    out = {'m': m, 's': 4, 'seed': None,
           'method': 'Fix A, enumerate all unordered triples with replacement for B,C,D.',
           'cases': 1 + sum(map(len, ratios.values())), 'aligned': 1,
           'profiles': {p: {'cases': len(r), 'min': str(min(r)),
                            'max': str(max(r)), 'ratio_12': r.count(12)}
                        for p, r in sorted(ratios.items())}}
    assert out['cases'] == 7770
    return out


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
