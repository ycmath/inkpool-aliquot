"""Sharp barrier profile. Run python3 -B spectrum.py > spectrum.out with girth.py nearby.
Standard library, Python >= 3.10, deterministic, no random seed.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from girth import detect, example, ring, shortest


def optimum(B, delta, g, k):
    if k < g:
        return Fr((B+(k-2)*delta)**2, k*B)
    return Fr(g*delta**2, B)


def replay(K, tags, rows, B, delta, cycle, budget):
    """Synthesize a prefix operation and repeatedly contract incident edge pairs."""
    g = len(cycle)
    k = min(g, budget)
    current = list(rows)

    def dot(a,b):
        return sum(K[i][j] for i in a for j in b)

    def total():
        return sum(dot(row,row) for row in current)

    def cluster(e):
        return Counter(tags[i] for i in current[e])

    start = total()
    height = width = segments = 0

    def rotation(ordered, closed):
        nonlocal height, width, segments
        blocks = [e for e,u in ordered]
        length = len(blocks)
        assert len(set(blocks)) == length and 2 <= length <= budget
        before = start - total()
        for layer in range(2):
            send = [min(i for i in current[e] if tags[i] == u) for e,u in ordered]
            receive = send[1:]+send[:1]
            d = q = 0
            baseline = start-total()
            for e,z,w in zip(blocks, send, receive):
                row = current[e]
                assert z in row and w not in row
                d += dot(row,(z,)) - dot(row,(w,))
                q += K[z][z] + K[w][w] - 2*K[z][w]
                current[e] = tuple(w if i == z else i for i in row)
            assert sorted(sum(current, ())) == sorted(sum(rows, ()))
            assert q == length*B and baseline+2*d-q == start-total()
            t = min(1, max(0, Fr(d,q)))
            top = baseline + 2*t*d - q*t*t
            if layer == 0:
                assert d == (length*delta if closed else B+(length-2)*delta)
                assert top == before + Fr(d*d,q)
                assert top-before <= Fr(B,2)
            else:
                assert d == (length*(-B+3*delta) if closed else
                             (length-1)*(-B+3*delta)+delta)
                assert d < 0 and top == baseline
            if segments == 0:
                assert top == optimum(B,delta,g,budget)
            elif segments >= 2:
                assert top < 0
            height = max(height,top)
            width = max(width,length)
            segments += 1
        assert before - (start-total()) == 4*(length-(not closed))*(B-2*delta)

    rotation(cycle[:k], k == g)
    open_pairs = parallel_pairs = 0
    while True:
        at = defaultdict(list)
        for e in range(len(current)):
            counts = cluster(e)
            if len(counts) == 1:
                continue
            assert sorted(counts.values()) == [2,2]
            u,v = sorted(counts)
            at[u].append((e,v))
            at[v].append((e,u))
        if not at:
            break
        assert all(len(items) % 2 == 0 for items in at.values())
        shared = min(at)
        (e,u),(f,w) = at[shared][:2]
        # (u,v) sends v to (v,w), which sends w back. If u=w both end pure.
        rotation([(e,shared),(f,w)], u == w)
        if u == w:
            parallel_pairs += 1
        else:
            open_pairs += 1
    assert total()-start == 4*len(rows)*(B-2*delta)
    assert width == k and height == optimum(B,delta,g,budget)
    return height, width, segments, open_pairs, parallel_pairs


def brute(K, tags, rows, B, delta, g):
    """Enumerate simple rotations out of the unchanged cluster-count class."""
    best = {}
    for k in range(2,len(rows)+1):
        for a in combinations(range(len(rows)),k):
            for p in permutations(a[1:]):
                es = (a[0],)+p
                for zs in product(*(rows[e] for e in es)):
                    if len({tags[i] for i in zs}) == 1:
                        continue
                    D = Q = 0
                    for e,z,w in zip(es,zs,zs[1:]+zs[:1]):
                        D += sum(K[i][z]-K[i][w] for i in rows[e])
                        Q += K[z][z]+K[w][w]-2*K[z][w]
                    t = min(1,Fr(D,Q))
                    level = 2*t*D-t*t*Q
                    if k not in best or level < best[k]:
                        best[k] = level
        assert min(best.values()) == optimum(B,delta,g,k)
    return True


def check(name, pairs, expected_girth):
    m,words,rows = example(pairs)
    K,tags,edges,B,delta = detect(m,words,rows)
    cycle = shortest(edges,set(range(len(rows))))
    g = len(cycle)
    assert g == expected_girth
    exhaustive = len(rows) <= 5 and brute(K,tags,rows,B,delta,g)
    for budget in range(2,len(rows)+1):
        h,w,num,a,b = replay(K,tags,rows,B,delta,cycle,budget)
        if budget > 2:
            assert (h < prev if budget <= g else h == prev)
        prev = h
        print(name,g,budget,w,num,a,b,h,h/16,"yes" if exhaustive else "-",sep="\t")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("# python3 -B spectrum.py > spectrum.out | seed=none | F=16*(C-C_start)")
    print("graph\tg\tbudget\twidth\tsegments\topen_pairs\tparallel_pairs\tpeak_F\tpeak_delta_C\tbrute")
    for k in [3,4,5,6,7,8,11,16]:
        check(f"C{k}",ring(k),k)
    check("fused_C4_C6",ring(4)+ring(6,3),4)
    check("separate_C5_C9",ring(5)+ring(9,5),5)
    check("K5",list(combinations(range(5),2)),3)
    check("K4_4",list(product(range(4),range(4,8))),4)
    print('PASS')
