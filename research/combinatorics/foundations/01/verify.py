"""Finite classroom checks. Run under Python 3.10+, with assertions enabled."""
from collections import Counter, deque
from itertools import product, combinations, permutations
from math import factorial

if not __debug__:
    raise RuntimeError("Do not use -O")


def canonical(values):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in values)


def refine(labels, moves):
    """State labels determine a partition. Refine until transitions respect it."""
    now = canonical(labels)
    while True:
        new = canonical((now[x], *(now[g[x]] for g in moves)) for x in range(len(now)))
        if new == now:
            return now
        now = new


def cycle(n):
    return [tuple((x+d) % n for x in range(n)) for d in (1, -1)]


def periods():
    tested = 0
    for n in range(1, 13):
        for bits in product((0, 1), repeat=n):
            p = next(i for i in range(1, n+1) if bits == bits[i:] + bits[:i])
            assert n % p == 0
            assert refine(bits, cycle(n)) == tuple(i % p for i in range(n))
            tested += 1
    print("binary circular words, length 1..12", tested)
    for n in (4, 5, 6, 12):
        print("parity", n, refine([x % 2 for x in range(n)], cycle(n)))
    assert refine([0, 1, 0], [(1, 2, 1)]) == (0, 1, 0)  # no inverse
    assert refine([0, 0, 1, 1, 2, 2], cycle(6)) == tuple(range(6))


def partitions(n, row=(0,)):
    if len(row) == n:
        yield row
    else:
        for y in range(max(row)+2):
            yield from partitions(n, row+(y,))


def swap_blocks(P, E):
    a = [i for i, c in enumerate(P) if c == P[0]]
    b0 = next(i for i, c in enumerate(E) if c != E[0])
    b = [i for i, c in enumerate(P) if c == P[b0]]
    assert len(a) == len(b)
    g = list(range(len(P)))
    for i, j in zip(a, b):
        g[i], g[j] = j, i
    return tuple(g)


def support(g):
    return sum(i != j for i, j in enumerate(g))


def stable(P, moves):
    return all(canonical(P[g[x]] for x in range(len(P))) == P for g in moves)


def all_tests(name, moves):
    n = len(moves[0])
    full = tuple(range(n))
    E = tuple(x % 2 for x in full)
    assert refine(E, moves) == E
    feasible = set()
    tested = marked = 0
    for P in partitions(n):
        tested += 1
        if not stable(P, moves):
            continue
        for mark in sorted(set(P)):
            labels = [int(c == mark) for c in P]
            assert refine(labels, moves) == P
            marked += 1
        if canonical(zip(E, P)) == P:
            feasible.add(P)
            if P != E:
                g = swap_blocks(P, E)
                assert refine(E, moves+[g]) == P
                assert support(g) == 2*P.count(0)
    prices = {}
    frequencies = Counter()
    for g in permutations(full):
        # Forward powers of one finite permutation already include its inverse.
        F = refine(E, moves+[g])
        prices[F] = min(prices.get(F, n+1), support(g))
        frequencies[len(set(F))] += 1
    assert sum(frequencies.values()) == factorial(n)
    assert set(prices) == feasible
    assert all(cost == (0 if P == E else 2*P.count(0)) for P, cost in prices.items())
    print(name, "partitions", tested, "single-mark tests", marked,
          "permutations", sum(frequencies.values()))
    print("output class counts", sorted(frequencies.items()))
    print("minimum support by exact partition", sorted(prices.items()))


def twelve():
    n = 12
    E = tuple(x % 2 for x in range(n))
    for k in (4, 6, 12):
        P = tuple(x % k for x in range(n))
        g = swap_blocks(P, E)
        assert support(g) == 2*(n//k)
        assert refine(E, cycle(n)+[g]) == P
        print("twelve: target, support, permutation", k, support(g), g)
    # Exhaust all permutations moving at most six positions, not all of S12.
    counts = Counter()
    involutions = 0
    for s in range(7):
        for A in combinations(range(n), s):
            for B in permutations(A):
                if any(x == y for x, y in zip(A, B)):
                    continue
                g = list(range(n))
                for a, b in zip(A, B):
                    g[a] = b
                F = refine(E, cycle(n)+[g])
                k = len(set(F))
                assert F == tuple(x % k for x in range(n)) and k in (2,4,6,12)
                counts[s, k] += 1
                if (s,k) == (6,4) and all(g[g[i]] == i for i in range(n)):
                    involutions += 1
    assert involutions == 24 and sum(counts.values()) == 284670
    print("four classes with minimum support, involutions", involutions)
    assert [min(s for s, q in counts if q == k) for k in (2,4,6,12)] == [0,6,4,2]
    assert [counts[6,4], counts[4,6], counts[2,12]] == [144,36,36]
    print("twelve: tested", sum(counts.values()), "counts by (support, classes)", sorted(counts.items()))



def walks():
    def neighbours(i):
        return {(i-1) % 4, (i+1) % 4}

    def shortest(mask):
        bfs = deque((i, mask & ~(1 << i), 0) for i in range(4))
        seen = set()
        while bfs:
            i, left, length = bfs.popleft()
            if not left:
                return length
            if (i, left) in seen:
                continue
            seen.add((i, left))
            for j in neighbours(i):
                bfs.append((j, left & ~(1 << j), length+1))

    stops = {}
    for subset in range(1, 16):
        k = bin(subset).count("1")
        cost = shortest(subset)+2
        assert cost == k+1+int(subset in (5,10))
        stops[subset] = cost
    print("square: cost histogram", sorted(Counter(stops.values()).items()))

    # 0,1,2 denote A,L,R. 3,4,5 denote the AL,LR,AR centre copies.
    physical = [{3,5}, {3,4}, {4,5}, {0,1}, {1,2}, {0,2}]
    pi = (0,1,2,3,3,3)
    base = [{3},{3},{3},{0,1,2}]
    assert all(physical[i] & physical[j] for i, j in product(range(3), repeat=2))

    def alive(neigh, proj, graph):
        states = set(range(len(neigh)))
        while True:
            nxt = {i for i in states if graph[proj[i]] <= {proj[j] for j in neigh[i] & states}}
            if states == nxt:
                return sorted(states)
            states = nxt

    assert alive(physical, pi, base) == []
    physical[3].add(2)
    physical[2].add(3)
    assert alive(physical, pi, base) == [0,1,2,3]
    print("star: surviving states before / after repair", [], [0,1,2,3])
    # Exercise: actual path B',C,A,B,C' over the triangle.
    line = [{1},{0,2},{1,3},{2,4},{3}]
    assert alive(line, "BCABC", {"A":set("BC"), "B":set("AC"), "C":set("AB")}) == []
    for t in range(1, 11):
        words = {()}
        for _ in range(t):
            words = {w+(j,) for w in words for j in range(3) if j != (w[-1] if w else 0)}
        assert len(words) == 2**t
        assert len({tuple(frozenset(e) for e in zip((0,)+w,w)) for w in words}) == 2**t
    print("advice: distinct required centre itineraries for t=10", len(words))

    sets = [set("ab"),set("bc"),set("ca")]
    assert all(a & b for a,b in combinations(sets,2)) and not set.intersection(*sets)
    assert min(len(set(r)) for r in product(*sets)) == 2
    print("three-way conflict: minimum messages", 2)


if __name__ == "__main__":
    periods()
    all_tests("C8", cycle(8))
    all_tests("V8", [tuple(x ^ d for x in range(8)) for d in (1,2,4)])
    twelve()
    walks()
    print("PASS")
