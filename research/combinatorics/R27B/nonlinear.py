"""Full finite grids with arbitrary labels. No linearity assumption."""
from itertools import combinations, permutations
from math import prod

if not __debug__:
    raise RuntimeError("use python without -O")


def norm(labels):
    names = {}
    return tuple(names.setdefault(x,len(names)) for x in labels)


def join(*labels):
    n = len(labels[0])
    parents = list(range(n))

    def root(i):
        while i != parents[i]:
            parents[i] = parents[parents[i]]
            i = parents[i]
        return i
    for row in labels:
        first = {}
        for j,v in enumerate(row):
            parents[root(j)] = root(first.setdefault(v,j))
    return norm(root(i) for i in range(n))


def universal(n, splits):
    cells = [tuple(range(n))]
    for l,r in splits:
        assert len(set(l))*len(set(r)) == len(set(zip(l,r))) == n
        cells = [child for a in cells for b in (l,r)
                 if max(child:=join(a,b)) > 0]
    size = prod(len(set(c)) for c in cells)
    q = norm(tuple(c[i] for c in cells) for i in range(n))
    assert len(set(q)) == size
    return q


def refines(a,b):
    return len(set(zip(a,b))) == len(set(a))


def conditional(k):
    m = k-1
    n = 1 << (m+2)
    states = [(x>>2,(x>>1)&1,x&1) for x in range(n)]
    task = tuple(int(L==(1<<m)-1 and c) for L,c,z in states)
    views = [(tuple(x&~(1<<i) for x in range(n)),
              tuple((x>>i)&1 for x in range(n))) for i in range(2,m+2)]
    views.append((tuple((L,c if L else z) for L,c,z in states),
                  tuple(z if L else c for L,c,z in states)))
    full = universal(n,views)
    partial = [universal(n,views[:i]+views[i+1:]) for i in range(k)]
    assert not refines(full,task)
    assert all(refines(q,task) for q in partial)
    assert full[4]==full[6] and task[-4] != task[-2]

    def mv(index, x, y):
        a,b = views[index]
        return next(u for u in range(n) if a[u]==a[x] and b[u]==b[y])
    left = mv(m,mv(0,0,4),2)
    right = mv(0,mv(m,0,2),mv(m,4,2))
    assert (left,right)==(5,6) and full[left]==full[right]
    for i in range(1,m):
        assert task[left]==task[right]
        left,right = (mv(i,left,n-1),mv(i,right,n-1))
    assert task[left]!=task[right]
    print("conditional k",k,"states",n,"retained",len(set(full)),
          "delete one",[len(set(q)) for q in partial],"terminal pair",left,right)

def all_grids(n):
    m = n//2
    found = set()
    for perm in permutations(range(n)):
        l = norm(i//m for i in perm)
        r = norm(i%m for i in perm)
        found.add(tuple(sorted((l,r))))
    return sorted(found)


def triples(n):
    # At n=4,6,8 every nontrivial grid is (2,n/2), up to orientation.
    # Relabel rows to normalize the first grid.
    grids = all_grids(n)
    one = grids[0]
    per_pair = {g:universal(n,[one,g]) for g in grids}
    tested = extra = 0
    for a,b in combinations(grids[1:],2):
        tested += 1
        u = join(per_pair[a],per_pair[b])
        if max(u)==0:
            continue
        v = join(u,universal(n,[a,b]))
        if max(v)==0:
            continue
        q = universal(n,[one,a,b])
        assert refines(v,q)
        # Every task passing the pairs is constant on v.
        extra += int(v!=q)
    print("arbitrary grids",n,len(grids),"fixed-first triples",tested,
          "three-way obstructions for some task",extra)
    assert extra == 0


if __name__=="__main__":
    for n in [4,6,8]:
        triples(n)
    for k in range(3,10):
        conditional(k)
    print("PASS")
