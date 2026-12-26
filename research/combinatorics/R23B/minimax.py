"""Exact continuous minimax via vertex cuts for Gram costs.
Capacities are integral, each column has mass 1. No forbidden cells.
Only small inputs. The search does not use a graph-girth formula.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product, count
from heapq import heappop, heappush
from girth import example, ring, detect

if not __debug__:
    raise RuntimeError("enable assertions")


def neighbors(M,r):
    """Enumerate the simple cycles of the balance equations in sending order."""
    for k in range(2,min(len(M),r)+1):
        for group in combinations(range(len(M)),k):
            for tail in permutations(group[1:]):
                I = group[:1]+tail
                for z in product(*(M[i] for i in I)):
                    yield I,z


def solve(K,M,goal,r,types=None):
    """K is a rational positive semidefinite Gram matrix. Input M is integral.
    goal is invariant under row and within-type permutations. Every permutation
    within a type must preserve K. Distinct label types by default.
    Cost = initial sum of squared norms minus current sum of squared norms.
    Returns exact height, labelled path, and a strict lower cut on orbit keys.
    """
    n = len(K)
    if types is None:
        types = list(range(n))
    assert sorted(sum(M,())) == list(range(n)) and len(types)==n
    entries = {}
    for i in range(n):
        for j in range(n):
            v = K[i][j]
            assert K[j][i]==v==entries.setdefault((types[i],types[j],i==j),v)
    def key(A):
        return tuple(sorted(tuple(sorted(types[i] for i in t)) for t in A))
    def value(A):
        return sum(K[i][j] for t in A for i in t for j in t)
    initial = value(M)
    def advance(A,c,I,z):
        B,d,q = list(A),0,0
        for i,x,y in zip(I,z,z[-1:]+z[:-1]):
            assert x in A[i] and y not in A[i]
            d += sum(K[j][x]-K[j][y] for j in A[i])
            q += K[x][x]+K[y][y]-2*K[x][y]
            B[i] = tuple(sorted((set(A[i])-{x})|{y}))
        assert q>=0
        t = max(0,min(1,F(d,q))) if q else int(d>0)
        return tuple(B),c+2*d-q,c+2*t*d-t*t*q,t
    if goal(M):
        return 0,[],set()
    # Store predecessor and the actual representative together. Replace only
    # before the state is settled, so all descendants retain a valid lift.
    serial = count()
    queue = [(0,0,next(serial),M,[])]
    dist = {key(M):0}
    reached = {}
    while queue:
        top,c,_,A,path = heappop(queue)
        a = key(A)
        if a in reached:
            continue
        assert dist[a]==top and c==initial-value(A)
        reached[a] = A
        if goal(A):
            break
        for I,z in neighbors(A,r):
            B,b,h,t = advance(A,c,I,z)
            height = max(top,h)
            k = key(B)
            if k in dist and dist[k]<=height:
                continue
            dist[k] = height
            heappush(queue,(height,b,next(serial),B,path+[(I,z,h,t)]))
    else:
        raise ValueError('goal unreachable')
    # Independent lower test. No path from M can leave this set below top.
    cut = {a for a in reached if dist[a]<top} | {key(M)}
    for a in cut:
        A = reached[a]
        assert not goal(A)
        c = initial-value(A)
        for I,z in neighbors(A,r):
            B,b,h,t = advance(A,c,I,z)
            assert h>=top or key(B) in cut
    A = M
    for I,z,h,t in path:
        A,c,h1,t1 = advance(A,initial-value(A),I,z)
        assert h1==h<=top and t1==t and initial-value(A)==c
    assert goal(A) and max(a[2] for a in path)==top
    return top,path,cut


if __name__=='__main__':
    # An exact Gram quotient reduces the number of settled states.
    for g in (3,4):
        m,words,M = example(ring(g))
        K,types,_,B,d = detect(m,words,M)
        def pure(A):
            return all(len({types[z] for z in t})==1 for t in A)
        print('C',g,'number of unit rotations',len(list(neighbors(M,g))))
        for r in range(2,g+1):
            h,route,cut = solve(K,M,pure,r,types)
            expected = F(g*d*d,B) if r==g else F((B+(r-2)*d)**2,r*B)
            assert h==expected
            print('width',r,'height',h,'strict cut size',len(cut))
            for I,z,mx,t in route:
                print(' send',z,'in rows',I,'to next, peak',mx,'at',t)
    print('PASS')
