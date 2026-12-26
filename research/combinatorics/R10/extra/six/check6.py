"""Exact check for six distinct balanced cuts of twelve points."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, prod

N = 12
FULL = (1 << N) - 1
A = (1 << 6) - 1
PAIRS = list(combinations(range(6), 2))
TRIPLES = list(combinations(range(6), 3))
THRESHOLD = Fraction(factorial(12), 2**12 * 144) - 360


def relabel(t):
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in t)


def roots():
    """A center A and four distinct neighbors, modulo S_6 x S_6 and S_4."""
    words = [w for w in product(range(4), repeat=4) if relabel(w) == w]
    for x,y in product(words, repeat=2):
        edges = tuple(zip(x,y))
        if len(set(edges)) < 4:
            continue
        if any((relabel(u), relabel(v)) < (x,y)
               for perm in permutations(edges) for u,v in (zip(*perm),)):
            continue
        yield (A,) + tuple(A ^ (1 << i) ^ (1 << (6+j)) for i,j in edges)


def sixth(root):
    used = set(root) | {FULL ^ x for x in root}
    for comb in combinations(range(1, N), 5):
        row = 1 + sum(1 << i for i in comb)
        if row not in used:
            yield row


def moments(rows):
    p = {(i,j): 6 - (rows[i] ^ rows[j]).bit_count() for i,j in PAIRS}
    n = sum(abs(t) == 4 for t in p.values())
    e = sum(p[i,j] * p[i,k] * p[j,k] for i,j,k in TRIPLES)
    e -= 2 * sum(t*t for t in p.values())
    z2 = sum((6 - (rows[i] ^ rows[j] ^ rows[k]).bit_count())**2
             for i,j,k in TRIPLES)
    return n, e, z2


def permanent(rows):
    # dp[S] counts choices in the first |S| slots with image S.
    slots = [slot for row in rows for slot in (row,FULL ^ row)]
    dp = [0] * (1 << N)
    dp[0] = 1
    for S in range(FULL):
        chosen = dp[S]
        if chosen == 0:
            continue
        bits = slots[S.bit_count()] & ~S
        while bits:
            bit = bits & -bits
            bits -= bit
            dp[S | bit] += chosen
    return dp[FULL]


def main():
    print("m=s=6, distinct cuts, exact threshold", THRESHOLD)
    counts = Counter()
    residual = Counter()
    num_roots = 0
    for root in roots():
        num_roots += 1
        extensions = list(sixth(root))
        if len(extensions) != 457:
            raise ArithmeticError(root)
        for row in extensions:
            rows = root + (row,)
            n, e, z2 = moments(rows)
            counts[n] += 1
            if e-z2 < THRESHOLD:
                continue
            F = permanent(rows)
            numerator = F - 144 * (360+e-z2)
            residual[n, e, z2, F, numerator] += 1
            if numerator <= 0:
                raise ArithmeticError((rows,n,e,z2,F,numerator))

    print("root representatives",num_roots,"extensions",sum(counts.values()))
    print("n  extensions")
    for n,c in sorted(counts.items()):
        print(n,c)
    print("permanents evaluated", sum(residual.values()))
    print("n  E  sum_z^2  F  518400G  count")
    for k,c in sorted(residual.items()):
        print(*k,c)
    print("PASS")


if __name__ == "__main__":
    main()
