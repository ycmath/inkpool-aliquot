"""One-command memory versus full response memory on a union of cycles.

Models the R23B Gram family. The block names and two local pairs of labels
per block are actuator addresses. The hidden information is which pairs
at distinct addresses share a color. No random input or external files.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("enable assertions")


def actual_rays(g):
    """Scan all first rotations for every orientation of a named g-cycle."""
    s, t = 1 << (g-1).bit_length(), 8*g
    B, delta = (s*t)**2, 4*s*s*(t-2)
    K = {}
    for i, j in product(range(4*g), repeat=2):
        K[i,j] = B//2 if i == j else B//2-delta if i//4 == j//4 else 0
    H = F(g*delta*delta,B)
    seen = {}
    for bits in product((0,1),repeat=g):
        # The two pairs are local banks 0 and 1. Bank bits[i] at block i
        # matches its successor. Route to the NEXT block in the order I.
        rows = []
        for i,e in enumerate(bits):
            a,b = 4*i, 4*((i-1)%g)+2
            row = (a,a+1,b,b+1)
            rows.append(row if not e else row[2:]+row[:2])
        hits = set()
        checked = 0
        W = [{y:sum(K[x,y] for x in row) for y in range(4*g)} for row in rows]
        for j in range(2,g+1):
            for group in combinations(range(g),j):
                for tail in permutations(group[1:]):
                    I = group[:1]+tail
                    for slots in product(range(4), repeat=j):
                        z = tuple(rows[i][p] for i,p in zip(I,slots))
                        D,Q = 0,0
                        for i,x,y in zip(I,z,z[-1:]+z[:-1]):
                            D += W[i][x]-W[i][y]
                            Q += K[x,x]+K[y,y]-2*K[x,y]
                        h = F(D*D,Q) if D<=Q else 2*D-Q
                        assert D>0 and h>=H
                        if h==H:
                            hits.add((I,slots))
                        checked += 1
        expected = set()
        for direction in [1,-1]:
            I = tuple(i*direction%g for i in range(g))
            for extra in product((0,1),repeat=g):
                slots = tuple(2*(bits[i]^(direction==-1))+x for i,x in zip(I,extra))
                expected.add((I,slots))
        assert hits==expected and len(hits)==2**(g+1)
        assert all(not(hits & old) for old in seen.values())
        seen[bits] = hits
    print('ray check g, orientations, rays per world, optima per world',
          g,len(seen),checked,len(hits))


def packings(ground,g,m):
    """All possible m shortest supports. Ignore unused longer cycles."""
    if not m:
        yield ()
        return
    for S in combinations(ground,g):
        rest = tuple(i for i in ground if i not in S)
        for others in packings(rest,g,m-1):
            if not others or S<others[0]:
                yield (S,)+others


def code_check(n,g,m):
    assert n==m*g or n>=m*g+g+1
    assert m in (1,2) or n==m*g
    supports = list(combinations(range(n),g))
    covers = list(packings(tuple(range(n)),g,m))
    multiplicity = Counter(S for C in covers for S in C)
    assert len(set(multiplicity.values()))==1
    if n==m*g:
        hit = {S for S in supports if 0 in S}
        assert len(hit)*m==len(supports)
    elif m==1:
        hit = set(supports)
    else:
        hit = {S for S in supports if 0 not in S}
        assert len(hit)==comb(n-1,g)
    assert all(hit.intersection(C) for C in covers)
    orders = factorial(g-1)//2
    D = orders*2**g
    # At a fixed support, local action classes are in bijection with
    # (undirected order, bank vector in the canonical direction).
    assert len(covers)*D**m == factorial(n)//(
        factorial(n-m*g)*(2*g)**m*factorial(m))*2**(g*m)
    observed = Counter()
    if len(covers)*D**m <= 700000:
        for C in covers:
            for records in product(range(D),repeat=m):
                available = tuple(zip(C,records))
                assert any(S in hit for S,_ in available)
                observed.update(available)
        assert len(observed)==len(supports)*D
        assert len(set(observed.values()))==1
        assert sum(observed.values())==m*len(covers)*D**m
    sizes = [1,len(hit),len(hit)*orders,len(hit)*D//2,len(hit)*D,len(covers)*D**m]
    print('n,g,m',n,g,m,'messages',*sizes,'bits',*((x-1).bit_length() for x in sizes),
          'full enumeration',bool(observed))


def defects():
    # With two known shortest rings, a world is (required bit vector
    # in the first ring, required bit vector in the second ring).
    A,B,C = (set(enumerate(w)) for w in [(0,0),(0,1),(1,1)])
    assert A&B and B&C and not A&C
    A,B,C = (set(enumerate(w)) for w in [(0,0,1),(0,1,0),(1,0,0)])
    assert A&B and A&C and B&C and not (A&B&C)
    print('nontransitive compatibility and triple obstruction verified')


if __name__ == '__main__':
    actual_rays(3)
    actual_rays(4)
    print('decision / support / cyclic order / prepared / directed / all')
    for case in [(6,3,2),(7,3,1),(8,4,2),(8,8,1),(9,3,3),(10,3,2),(12,4,3)]:
        code_check(*case)
    defects()
    print('PASS')
