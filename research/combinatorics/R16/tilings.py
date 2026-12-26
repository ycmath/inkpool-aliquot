"""Run python3 tilings.py > checks/tilings.out with Python 3.10+.
No randomness. Use folded representatives with positive sixth coordinate.
A set bit indicates a negative coordinate.
"""
from itertools import combinations
from collections import Counter
from math import prod
if not __debug__:
    raise RuntimeError('Assertions required')

axes = frozenset(range(6))
direction = [1, 2, 4, 8, 16, 31]
edges = [frozenset(e) for e in combinations(axes, 2)]
triples = list(map(frozenset, combinations(axes, 3)))
counts = Counter()
matches = {0: set(), 1: set()}
active = {0: set(), 1: set()}

def chi(word, indices):
    return (-1)**sum((word >> j) & 1 for j in indices)

def vertices(p, e):
    i, j = (direction[k] for k in e)
    return (p, p^i, p^j, p^i^j)

def projection(p, e, parity):
    a, b = sorted(x for x in vertices(p, e) if x.bit_count()%2 == parity)
    # The unordered endpoints recover the two free directions.
    assert reconstruct[a^b] == e
    return a, b

def visit(tiling):
    usage = Counter(j for edge, _ in tiling for j in edge)
    pattern = tuple(sorted(usage[j] for j in axes))
    counts[pattern] += 1
    for parity in (0, 1):
        pairs = tuple(sorted(projection(p, e, parity) for e, p in tiling))
        assert len({k for pair in pairs for k in pair})==16
        assert pairs not in matches[parity]
        matches[parity].add(pairs)
        if pattern[0]==0:
            active[parity].add(pairs)
    M = {T: [chi(p, T-e) if e < T else 0 for e, p in tiling] for T in triples}
    F = [[0 if l in e else chi(p, axes-e-{l}) for l in axes] for e,p in tiling]
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v))
    FT = list(zip(*F))
    assert all(dot(FT[j], FT[k]) == (8-usage[j] if j==k else 0)
               for j in axes for k in range(j+1))
    A = list(zip(*M.values(), *FT))
    assert all(dot(A[j], A[k]) == 8*(j==k) for j in range(8) for k in range(j+1))

reconstruct = {direction[i]^direction[j]:frozenset([i,j]) for i,j in combinations(axes,2)}
assert len(reconstruct)==15
options = [[(e,sum(1<<q for q in vertices(p,e))) for e in edges] for p in range(32)]
def search(left, tiling):
    if not left:
        visit(tiling)
        return
    p = (left & -left).bit_length()-1
    for e, mask in options[p]:
        if left & mask == mask:
            search(left ^ mask, tiling+[(e,p)])

if __name__=='__main__':
    search((1<<32)-1, [])
    print('Sorted coordinate usage, count of unordered tilings')
    for t in sorted(counts):
        print(t, counts[t])
    n = sum(counts.values())
    m = sum(v for t,v in counts.items() if t[0]==0)
    print('total, maximizing, zero', n, m, n-m)
    assert (n,m)==(16065,14385)
    total = prod(range(1,16,2))
    assert total==2027025
    for parity in (0,1):
        assert len(matches[parity])==n and len(active[parity])==m
        print('parity sign, all matchings, projected, active, never projected',
              (-1)**parity,total,len(matches[parity]),len(active[parity]),total-n)
