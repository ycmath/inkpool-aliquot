"""Compare exact anonymous restriction multisets. No graph labels are exported."""
from itertools import combinations
from collections import Counter
from math import comb
from girth import example, detect, ring, shortest
from spectrum import optimum

if not __debug__:
    raise RuntimeError("enable assertions")


def instance(n,q):
    edges = sum((ring(q,i) for i in range(0,n,q)),[])
    m,words,rows = example(edges)
    K,types,E,B,d = detect(m,words,rows)
    # Recover the line graph from pairwise block observations.
    adj = [sum(1<<j for j,T in enumerate(rows) if i!=j and
               any(K[x][y]>0 for x in S for y in T)) for i,S in enumerate(rows)]
    assert all(v.bit_count()==2 for v in adj)
    assert len(shortest(E,set(range(n))))==q
    return adj,B,d


def signature(adj,subset):
    # Induced fragments of a 2-regular graph are isolated vertices, paths,
    # or cycles. A component is determined by its size and closed/open flag.
    result = []
    waiting = sum(1<<i for i in subset)
    while waiting:
        component = 0
        frontier = waiting & -waiting
        closed = True
        while frontier:
            v = frontier & -frontier
            j = v.bit_length()-1
            component |= v
            if (adj[j] & waiting).bit_count()!=2:
                closed = False
            frontier = (frontier | (adj[j] & waiting)) & ~component
        waiting ^= component
        result.append((component.bit_count(),closed))
    return tuple(sorted(result))


def deck(adj,r):
    return Counter(signature(adj,S) for S in combinations(range(len(adj)),r))


def main():
    for q,copies in [(3,2),(4,2),(5,2),(6,2),(7,2),(8,2),(4,4),(5,4)]:
        n = q*copies
        a,B,d = instance(n,q)
        b,B1,d1 = instance(n,n)
        assert (B,d)==(B1,d1)
        total = 0
        for r in range(1,q):
            x,y = deck(a,r),deck(b,r)
            assert x==y and x.total()==comb(n,r)
            if r>=2:
                assert optimum(B,d,q,r)==optimum(B,d,n,r)
            total += x.total()
        x,y = deck(a,q),deck(b,q)
        assert x[((q,True),)]==copies and y[((q,True),)]==0
        assert optimum(B,d,q,q)<optimum(B,d,n,q)
        print('widths',q,n,'matched subsets per input',total,'first difference',q,
              'cycles',copies,0,'height at q',optimum(B,d,q,q),optimum(B,d,n,q))
    print('PASS')


if __name__=='__main__':
    main()
