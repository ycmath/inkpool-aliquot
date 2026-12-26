"""Deterministic verification of the girth construction. Python >= 3.10.
Run python3 girth.py > girth.out. Seed: none. Every objective uses raw 16*Delta C.
"""
from collections import Counter, deque
from fractions import Fraction as Fr
from itertools import combinations, permutations, product


def ring(k, offset=0):
    return [(offset+i, offset+(i+1) % k) for i in range(k)]


def example(edges):
    """Return only sign words (ones indicate minus signs), dimension and allocation."""
    n = max(max(edge) for edge in edges) + 1
    s, t = 1 << (n-1).bit_length(), 8*n
    labels, mass, rows = [], Counter(), []
    for edge in edges:
        block = []
        for u in edge:
            for _ in range(2):
                minus = 1 << mass[u]
                mass[u] += 1
                word = sum((minus ^ (((u & i).bit_count() % 2) * ((1 << t)-1)))
                           << (i*t) for i in range(s))
                block.append(len(labels))
                labels.append(word)
        rows.append(tuple(block))
    return s*t, labels, rows


def detect(m, words, rows):
    """Reconstruct all endpoint labels from the shifted pair-feature Gram matrix."""
    B = m*m
    K = [[(m-2*(x^y).bit_count())**2 // 2 for x in words] for y in words]
    assert m % 2 == 0 and sorted(sum(rows, ())) == list(range(len(words)))
    parts, tags = {}, []
    for i, vec in enumerate(K):
        key = tuple(j for j, z in enumerate(vec) if z > 0)
        tags.append(parts.setdefault(key, len(parts)))
    delta, = {B//2-K[i][j] for i, j in combinations(range(len(words)), 2) if K[i][j]}
    n = len(parts)
    assert 0 < 2*n*delta < B
    assert all(K[i][j] == (B//2 if i == j else B//2-delta if u == v else 0)
               for i, u in enumerate(tags) for j, v in enumerate(tags))
    edges, degrees = [], Counter()
    for row in rows:
        cnt = Counter(tags[i] for i in row)
        assert sorted(cnt.values()) == [2,2]
        edges.append(tuple(sorted(cnt)))
        degrees.update(cnt.keys())
    assert len(set(edges)) == len(edges) and all(d % 2 == 0 for d in degrees.values())
    return K, tags, edges, B, delta


def shortest(edges, remaining):
    """Shortest simple cycle as a list of (block index, sending vertex)."""
    adj = {}
    for e in sorted(remaining):
        a,b = edges[e]
        adj.setdefault(a, []).append((b,e))
        adj.setdefault(b, []).append((a,e))
    options = []
    for skip in sorted(remaining):
        a,b = edges[skip]
        todo, seen = deque([(a, [])]), {a}
        while todo:
            u, path = todo.popleft()
            if u == b:
                options.append(path + [(skip, b)])
                break
            for v,e in adj[u]:
                if e != skip and v not in seen:
                    seen.add(v)
                    todo.append((v,path+[(e,u)]))
    return min(options, key=lambda path: (len(path), path))


def verify_path(K, tags, rows, cycles, B, delta, H):
    """Replay every actual straight segment. No graph-case cost formula used."""
    current = list(rows)
    def dot(a,b):
        return sum(K[i][j] for i in a for j in b)
    def total():
        return sum(dot(row,row) for row in current)
    start = total()
    width = peak = segments = 0
    def segment(moves):
        nonlocal width, peak, segments
        old_cost, loss, square = start-total(), 0, 0
        for e,z,w in moves:
            r = current[e]
            assert z in r and w not in r
            loss += dot(r,(z,))-dot(r,(w,))
            square += K[z][z]+K[w][w]-2*K[z][w]
            current[e] = tuple(w if i == z else i for i in r)
        assert len({e for e,z,w in moves}) == len(moves)
        assert sorted(sum(current, ())) == sorted(sum(rows, ()))
        assert start-total() == old_cost+2*loss-square
        t = min(1, max(0,Fr(loss,square)))
        top = old_cost+2*t*loss-square*t*t
        if segments == 0:
            assert t == Fr(delta,B) and top == H
        else:
            assert top < 0
        peak, width, segments = max(peak,top), max(width,len(moves)), segments+1
    for i, cycle in enumerate(cycles):
        for layer in range(2):
            e = [a for a,u in cycle]
            z = [min(j for j in current[a] if tags[j] == u) for a,u in cycle]
            if i == 0:
                segment(list(zip(e, z, z[1:]+z[:1])))
            else:
                for j in range(1,len(e)):
                    segment([(e[j-1],z[0],z[j]), (e[j],z[j],z[0])])
        if i == 0:
            assert total()-start > 8*B
    assert all(len({tags[i] for i in r}) == 1 for r in current)
    assert peak == H and width == len(cycles[0])
    assert total()-start == 4*len(rows)*(B-2*delta)
    return segments, width, peak


def exhaustive(K, rows, H, g, delta):
    """All one-unit simple directed cycles, including across unrelated blocks."""
    def loss(e,z,w):
        return sum(K[i][z]-K[i][w] for i in rows[e])
    count = hits = 0
    for k in range(2,len(rows)+1):
        for a in combinations(range(len(rows)), k):
            for p in permutations(a[1:]):
                es = (a[0],)+p
                for zs in product(*(rows[e] for e in es)):
                    D = Q = 0
                    for e,z,w in zip(es, zs, zs[1:]+zs[:1]):
                        D += loss(e,z,w)
                        Q += K[z][z]+K[w][w]-2*K[z][w]
                    ratio = Fr(D*D,Q)
                    assert D > 0 and ratio >= H
                    if k < g:
                        assert ratio >= delta
                    if ratio == H:
                        assert k == g
                        hits += 1
                    count += 1
    assert hits > 0
    return f"{hits}/{count}"


def check(name, edge_list, expected):
    m, words, rows = example(edge_list)
    K, tags, edges, B, delta = detect(m, words, rows)
    remaining, cycles = set(range(len(rows))), []
    while remaining:
        cycle = shortest(edges,remaining)
        remaining.difference_update(e for e,u in cycle)
        cycles.append(cycle)
    g = len(cycles[0])
    assert g == expected
    H = Fr(g*delta*delta,B)
    assert 2*H < delta
    for k in range(2,len(rows)+1):
        assert (B+(k-2)*delta)**2 > delta*k*B
        assert (k*delta)**2 >= delta*2*k*delta
        for h in range(g,k+1):
            ratio = Fr((k*delta)**2, h*B+2*(k-h)*delta)
            assert ratio >= H and ((ratio == H) == (k == g))
    segments, width, peak = verify_path(K,tags,rows,cycles,B,delta,H)
    brute = exhaustive(K,rows,H,g,delta) if len(rows) <= 5 else "-"
    print(name,len(words),m,"+".join(str(len(c)) for c in cycles),
          width,segments,peak,delta,brute,sep="\t")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("# python3 girth.py > girth.out | seed=none | F=16*(C-C_start)")
    print("graph\tlabels\tm\tcycle_lengths\twidth\tsegments\tpeak_F\tlower_F_if_narrow\thits/all_rays")
    for k in [3,4,5,6,7,8,11,16]:
        check(f"C{k}",ring(k),k)
    check("fused_C4_C6",ring(4)+ring(6,3),4)
    check("separate_C5_C9",ring(5)+ring(9,5),5)
    check("K5",list(combinations(range(5),2)),3)
    check("K4_4",list(product(range(4),range(4,8))),4)
    print('PASS')
