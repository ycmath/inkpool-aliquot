"""Dual orbits of binary linear splices. Each tuple p stores v -> vP."""
from itertools import combinations, product
from math import comb
from collections import Counter

if not __debug__:
    raise RuntimeError("enable assertions")


def projections(n):
    for rows in product(range(1 << n), repeat=n):
        p = [0]
        for row in rows:
            p += [x ^ row for x in p]
        if any(p[row] != row for row in rows):
            continue
        if any(p) and tuple(p) < tuple(i ^ j for i,j in enumerate(p)):
            yield tuple(p)


def good(ops, task):
    todo = [task]
    seen = {task}
    while todo:
        v = todo.pop()
        for p, q in combinations(ops, 2):
            if p[q[v]] != q[p[v]]:
                return False
        for p in ops:
            u = p[v]
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return True


def small(n):
    ps = list(projections(n))
    # Changes of basis act transitively on nonzero linear tasks.
    edges = [set() for p in ps]
    bad2 = 0
    for j,q in enumerate(ps):
        for i in range(j):
            if good((ps[i],q),1):
                edges[i].add(j)
            else:
                bad2 += 1
    tested = bad3 = 0
    last_types = Counter()
    for i,p in enumerate(ps):
        for j in sorted(edges[i]):
            q = ps[j]
            for k in sorted(edges[i] & edges[j]):
                r = ps[k]
                tested += 1
                if not good((p,q,r),1):
                    last = (p[q[r[1]]],q[r[p[1]]],r[p[q[1]]])
                    assert len(set(last)) >= 2
                    last_types[len(set(last))] += 1
                    bad3 += 1
    assert (bad3 > 0) == (n >= 4)
    print("dimension",n,"views",len(ps),"pairs",comb(len(ps),2),
          "bad pairs",bad2,"triples",comb(len(ps),3),
          "pair-admissible triples",tested,"minimal bad triples",bad3,
          "last-value counts",sorted(last_types.items()))


def construction(k):
    m = k-1
    n = 1 << m
    f = (1 << n)-1
    masks = [sum(1 << x for x in range(n) if (x >> t) & 1) for t in range(m)]

    def step(v, t):
        return (v & masks[t]) if t < m else (v.bit_count() & 1)

    def audit(letters):
        orbit = {f}
        todo = [f]
        while todo:
            v = todo.pop()
            for i,j in combinations(letters, 2):
                if step(step(v,i),j) != step(step(v,j),i):
                    return False
            for i in letters:
                z = step(v,i)
                if z not in orbit:
                    orbit.add(z)
                    todo.append(z)
        return True
    assert all(audit([j for j in range(k) if i!=j]) for i in range(k))
    assert not audit(list(range(k)))
    v = f
    for t in range(m-1):
        v = step(v,t)
    assert step(step(v,m-1),m) != step(step(v,m),m-1)
    codes = [sum(((mask>>i)&1)<<j for j,mask in enumerate(masks)) for i in range(n)]
    assert len(set(codes)) == n
    print("construction k",k,"bits",n,"all deletions pass, full fails, prefix",k-2)


def normal_form():
    # k=4, fixed diagonal basis, all odd rows and both orientations.
    m=3
    n=1<<m
    size=1<<n
    masks = [sum(1 << x for x in range(n) if (x >> t) & 1) for t in range(m)]
    ordinary = [tuple(w&mask for w in range(size)) for mask in masks]
    count=0
    for d in range(1,size):
        if d.bit_count()%2==0:
            continue
        for lam in (0,1):
            extra = tuple((w*lam) ^ (d if w.bit_count()%2 else 0) for w in range(size))
            assert all(extra[extra[x]]==extra[x] for x in range(size))
            ops = ordinary+[extra]
            found = {f for f in range(1,size) if not good(ops,f) and
                     all(good(ops[:j]+ops[j+1:],f) for j in range(m+1))}
            expected = {size-1}
            if d.bit_count()==1:
                expected.add((size-1)^d)
            assert found == expected
            count+=len(found)
    print("k=4 canonical family, 256 exceptional maps, 255 nonzero tasks each",
          "minimal bad combinations",count)


if __name__ == "__main__":
    for n in (2,3,4):
        small(n)
    for k in range(2,11):
        construction(k)
    normal_form()
    print("PASS")
