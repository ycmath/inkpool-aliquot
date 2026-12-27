"""Reconstruct a simple bipartite incidence pattern from unlabelled positive triples."""
from itertools import combinations, permutations, product
from math import factorial, prod
from collections import defaultdict, Counter


def maximal(pool, adj, seen=None, base=frozenset()):
    seen = set() if seen is None else seen
    if not pool and not seen:
        yield base
    while pool:
        p = pool.pop()
        yield from maximal(pool & adj[p], adj, seen & adj[p], base | {p})
        seen.add(p)


def decode(tokens, triples):
    """Only token names and complete positive triple list are inputs."""
    adj = {x: set(tokens) - {x} for x in tokens}
    for t in triples:
        for x in t:
            adj[x].difference_update(t)
    cells = list(maximal(set(tokens), adj))
    tiles = [s for s in cells if all(len(s & t) != 1 for t in cells)]
    lines = [s for s in cells if s not in tiles]
    assert sum(map(len, tiles)) == len(tokens) == len(set().union(*tiles))
    ends = defaultdict(list)
    for line in lines:
        ends[frozenset(t for t in tiles if t & line)].append(line)
    assert all(len(e) == len(v) >= 2 for e, v in ends.items())
    sides, edges = {}, {}
    for t in tiles:
        a, b = [e for e in ends if t in e]
        assert a & b == {t}
        edges[t] = a, b
        assert all(len(t & p & q) == 1 for p in ends[a] for q in ends[b])
        assert len(t) == len(a)*len(b)
    for v in ends:
        if v in sides:
            continue
        sides[v] = 0
        todo = [v]
        while todo:
            e = todo.pop()
            for t in e:
                f = next(x for x in edges[t] if x != e)
                if f not in sides:
                    sides[f] = 1-sides[e]
                    todo.append(f)
                assert sides[f] != sides[e]
    for e, ls in ends.items():
        assert sum(map(len, ls)) == len(set().union(*ls)) == sum(map(len, e))
    assert all(adj[x] == set().union(*(s for s in cells if x in s)) - {x} for x in tokens)
    assert {tuple(t) for t in combinations(sorted(tokens), 3)
            if all(b not in adj[a] for a, b in combinations(t, 2))} == triples
    return set(tiles), set(lines), ends


def test(left, right, omit=()):
    edges = [(i, j+left) for i in range(left) for j in range(right) if (i, j) not in omit]
    joins = [tuple(e for e in edges if v in e) for v in range(left+right)]
    names = [(e, x, y) for e in edges for x in range(len(joins[e[0]]))
             for y in range(len(joins[e[1]]))]
    # Reverse and rotate the point list. decode has no access to this map.
    idx = {a: (7-i) % len(names) for i, a in enumerate(names)}
    actual_tiles = {frozenset(idx[t] for t in names if t[0] == e) for e in edges}
    actual_lines = {frozenset(idx[t] for t in names if t[0] in joins[v] and
                              t[1 + (v >= left)] == i)
                    for v in range(left+right) for i in range(len(joins[v]))}
    perms = [[dict(zip(J, p)) for p in permutations(range(len(J)))] for J in joins]
    worlds = set()
    for w in product(*perms):
        worlds.add(tuple(sorted(idx[e,w[e[0]][e],w[e[1]][e]] for e in edges)))
    obs = {t for g in worlds for t in combinations(g, 3)}
    a, b, ends = decode(set(idx.values()), obs)
    assert (a, b) == (actual_tiles, actual_lines)
    assert len(worlds) == prod(factorial(len(e)) for e in ends)
    # Count completions of all observed triples by free degrees.
    predicted = Counter(t for g in worlds for t in combinations(g, 3))
    for t, n in predicted.items():
        used = {s for s in a if s.intersection(t)}
        assert n == prod(factorial(len(e - used)) for e in ends)
    print("edges tokens triples complete", len(a), len(names), len(obs), len(worlds),
          "completion multiplicities", sorted(Counter(predicted.values()).items()))


if __name__ == "__main__":
    for args in [(2,2), (2,3), (3,3,((0,0),)), (3,3)]:
        test(*args)
    print("PASS")
