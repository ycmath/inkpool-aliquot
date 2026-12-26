"""Exhaustive cubic check for eight colors. Python 3.10+ standard library.

Run without -O. No sampling, no external data.
    python3 verify_triples.py > triples.json
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
import json


def cuts(m):
    return [(0, *s) for s in combinations(range(1, 2*m), m-1)]


def sign(a, m):
    return tuple(1 if i in a else -1 for i in range(2*m))


def edges(a):
    return tuple((1 << i) | (1 << j) for i, j in combinations(range(len(a)), 2)
                 if a[i] != a[j])


def rho(*vectors):
    total = sum(prod(column) for column in zip(*vectors))
    assert total % 2 == 0
    return total // 2


def test(a, b, c):
    m = len(a)//2
    ab, bc, ac, abc = rho(a, b), rho(b, c), rho(a, c), rho(a, b, c)
    s = sum((m*m - v*v)//2 for v in (ab, bc, ac))
    # Direct independent enumeration. Cell labels fix the order of the edges.
    ea, eb, ec = edges(a), edges(b), edges(c)
    count = sum(1 for e in ea for f in eb if not (e & f)
                for g in ec if not ((e | f) & g))
    deficit = (m*(m-1)*(m-2))**2 - count
    assert deficit == (m*m-4*m+2)*s + m**3 - ab*bc*ac + abc**2
    # G is m^3 times the determinant of the normalized three-vector Gram matrix.
    G = m**3 - m*(ab*ab+bc*bc+ac*ac) + 2*ab*bc*ac
    corr = (m-1)*(m-2)*s - deficit
    assert 2*corr == G - 2*abc**2
    assert m*G >= (m*m-ab*ab)*abc**2
    assert corr >= 0 and 3*deficit >= (3*m*m-10*m+6)*s
    assert (corr == 0) == (len({a, b, c}) < 3)
    return (s, ab*bc*ac, abc**2, deficit, count, corr)


def main():
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    m = 4
    labels = cuts(m)
    anchor = labels[0]
    assert anchor == (0, 1, 2, 3) and len(labels) == 35
    a = sign(anchor, m)
    groups = Counter()
    examples = []
    for b, c in product(labels, repeat=2):
        row = test(a, sign(b, m), sign(c, m))
        groups[row] += 1
        if b == (0, 1, 4, 5) and c in ((0, 2, 4, 6), (0, 1, 6, 7)):
            examples.append(dict(A=anchor, B=b, C=c, count=row[4], correction=row[5]))
            assert all(rho(sign(x, m), sign(y, m)) == 0
                       for x, y in combinations((anchor,b,c), 2))
    assert sum(groups.values()) == 35**2
    assert sorted(d['count'] for d in examples) == [448, 464]
    rows = [dict(S=s, rho_product=p, rho_ABC_squared=t, deficit=d,
                 crossing_matchings=count, correction=corr,
                 deficit_over_S=str(Fraction(d,s)) if s else None,
                 ordered_pairs=n)
            for (s,p,t,d,count,corr), n in sorted(groups.items())]
    return dict(colors=2*m, seed=None, fixed_cut=anchor, cases=sum(groups.values()),
                same_pairwise_data=examples, summary=rows)


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
