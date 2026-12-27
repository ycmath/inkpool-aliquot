"""Minimal incompatible signature sets, joint routes and latent factors.
Requires R24C adaptive, blind, policy and refine from commit 5f12a506.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product, permutations
from math import comb, factorial
from adaptive import templates, table, addtarget, answer, energy, check, universal_swaps

if not __debug__:
    raise RuntimeError('enable assertions')


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def maximal(C):
    out=[]
    for c in sorted(set(C)-{0},key=lambda p:(-p.bit_count(),p)):
        if all(c & a != c for a in out):
            out.append(c)
    return tuple(out)


def supports(F):
    return maximal(sum(1<<i for i,s in enumerate(F) if x in s)
                   for x in set.union(set(),*F))


def blockers(facets,n):
    """Every minimal failure is a successful set plus its largest element."""
    ok={0}
    for c in facets:
        a=c
        while a:
            ok.add(a)
            a=(a-1)&c
    bad=[]
    for a in ok:
        x=1<<a.bit_length()
        while x<1<<n:
            if (a|x) not in ok and all(((a^p)|x) in ok for p in bits(a)):
                bad.append(a|x)
            x<<=1
    return sorted(bad)


def histogram(items):
    return dict(sorted(Counter(x.bit_count() for x in items).items()))


def partitions(facets,n):
    """In each instance the volume bound is attained. Count unlabeled covers."""
    sizes={x.bit_count() for x in facets}
    k,=sizes
    assert n%k==0
    @cache
    def tile(left):
        if not left:
            return 1,()
        first=left & -left
        count=0
        witness=()
        for c in facets:
            if first & c and left & c == c:
                ways,example=tile(left^c)
                count+=ways
                if ways and not witness:
                    witness=(c,)+example
        return count,witness
    count,example=tile((1<<n)-1)
    assert count and len(example)==n//k
    return n//k,count,example


def components(G):
    unseen=set(G)
    out=[]
    while unseen:
        root=min(unseen)
        part={root}
        queue=[root]
        unseen.remove(root)
        while queue:
            x=queue.pop()
            for y in G[x]:
                if y not in part:
                    part.add(y)
                    unseen.remove(y)
                    queue.append(y)
        out.append(tuple(sorted(part)))
    return out


def hidden(closed):
    """Recover factors from a reflexive relation only. World names are arbitrary."""
    V=range(len(closed))
    overlaps={(i,j):len(closed[i]&closed[j])
              for i,j in combinations(V,2) if i in closed[j]}
    maxval=max(overlaps.values())
    edges={e for e,v in overlaps.items() if v==maxval}
    adj={x:set() for x in V}
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)
    same={e:set() for e in edges}
    def identity(e,f):
        a,b=tuple(sorted(e)),tuple(sorted(f))
        same[a].add(b)
        same[b].add(a)
    for x in V:
        for y,z in combinations(sorted(adj[x]),2):
            opposite=adj[y]&adj[z]-{x}
            assert len(opposite) in (1,2)
            if len(opposite)==2:
                identity((x,y),(x,z))
            for t in opposite:
                identity((x,y),(z,t))
    factors=[]
    for direction in components(same):
        inside={x:set(adj[x]) for x in V}
        for x,y in direction:
            inside[x].remove(y)
            inside[y].remove(x)
        classes=components(inside)
        image={x:j for j,a in enumerate(classes) for x in a}
        connections={tuple(sorted((image[x],image[y]))) for x,y in direction}
        assert len(classes)==6 and len(connections)==9
        odd={b for a,b in connections if a==0}
        assert len(odd)==3
        assert all((a in odd)!=(b in odd) for a,b in connections)
        factors.append((image,connections))
    names={tuple(image[x] for image,_ in factors) for x in V}
    assert len(names)==len(closed)==6**len(factors)
    pieces=[]
    for image,links in factors:
        pieces.append([sum(1<<x for x in V if image[x] in e) for e in sorted(links)])
    first=maximal(p for c in pieces for p in c)
    full=maximal(intersect(selected) for selected in product(*pieces))
    assert graph(full,len(closed))==closed
    return len(factors),first,full


def intersect(masks):
    a,*others=masks
    for b in others:
        a&=b
    return a


def graph(facets,n):
    rows=[0]*n
    for c in facets:
        for b in bits(c):
            rows[b.bit_length()-1]|=c
    return tuple({b.bit_length()-1 for b in bits(row)} for row in rows)


def formula(d):
    counts={}
    for k in range(2,2*d+1):
        p2=36 if k>2 else 12
        p1=12*(3*2**(k-1)-3*k-2) if k>2 else 0
        p0=6**k-9*2**k+12-k*p1-comb(k,2)*p2
        u=sum((-1)**(k-s)*comb(k,s)*(p0+s*p1+comb(s,2)*p2)**d for s in range(k+1))
        assert u%factorial(k)==0
        counts[k]=u//factorial(k)
    assert counts[2]==12**d//2
    if d>=2:
        assert counts[2*d]==18**d
    return counts


def run(i):
    R,Q,W=table(*templates(),i)
    A=sorted(set(w[0] for w in W))
    n=len(A)
    groups=[[w for w in W if w[0]==a] for a in A]
    F=[frozenset.intersection(*(w[1] for w in group)) for group in groups]
    T=[set.intersection(*(addtarget(w) for w in group)) for group in groups]
    assert all(w[1]==s for cells,s in zip(groups,F) for w in cells)
    f,t=supports(F),supports(T)
    j=maximal(a&b for a in f for b in t)
    width,e,_=answer(R)
    cap=energy(R)+e
    routes={}
    for g in j:
        models=[w[2] for h,b in enumerate(groups) if g>>h&1 for w in b]
        path=universal_swaps(R,models,cap) if width==2 else (min(F[0]),)
        assert path
        for p in models:
            check(tuple(tuple(sorted(p[x] for x in r)) for r in R),width,cap,
                  [tuple(p[z] for z in v) for v in path])
        routes[g]=path
    Fbad,Jbad=blockers(f,n),blockers(j,n)
    assert all(s.bit_count()==2 for s in Jbad)
    assert i==0 or all(s.bit_count()==2 for s in Fbad)
    first,ways1,cover1=partitions(f,n)
    route,ways2,cover2=partitions(j,n)
    print(i,len(W),n,histogram(f),histogram(j),histogram(Fbad),histogram(Jbad),
          (first,ways1),(route,ways2),dict(sorted(Counter(map(len,routes.values())).items())))
    if i==0:
        # Check the concrete matching representation independently of hidden().
        left=(1,2,4)
        right=(3,5,6)
        P=[frozenset(tuple(sorted(t)) for t in zip(left,p))
           for p in permutations(right)]
        assert set(F)=={s|frozenset((a+8,b+8) for a,b in t) for s,t in product(P,repeat=2)}
        assert all(s==frozenset(q for q,hit in zip(Q,a) if hit) for s,a in zip(F,A))
        d,u,v=hidden(graph(j,n))
        assert d==2 and u==f and v==j
        left_support=supports([{v for v in s if v[0]<8} for s in F])
        right_support=supports([{v for v in s if v[0]>=8} for s in F])
        assert maximal(x&y for x,y in product(left_support,right_support))==j
        # A fixed common swap on each side, one after the other in either order.
        for z in j:
            joint=frozenset.intersection(*(s for h,s in enumerate(F) if z>>h&1))
            assert len(joint)==2 and {v[0]//8 for v in joint}=={0,1}
            for h,group in enumerate(groups):
                if z>>h&1:
                    for _,_,p in group:
                        M=tuple(tuple(sorted(p[x] for x in r)) for r in R)
                        for order in permutations(sorted(joint)):
                            check(M,width,cap,[tuple(p[x] for x in v) for v in order])
        assert (first,ways1,route,ways2)==(3,12,9,8784)
        assert histogram(Fbad)==formula(d)
        assert all(len(g)==12 for g in groups)
        assert all(len(path)==2 for path in routes.values())
        print('maximum failure example (zero-based sorted signatures)')
        mask=next(x for x in Fbad if x.bit_count()==4)
        print('worlds', [z for z in range(n) if mask>>z&1])
        for z in range(n):
            if mask>>z&1:
                print(z,sorted(F[z]))
        print('first partition masks',cover1)
        print('route partition masks and commands',[(x,routes[x]) for x in cover2])
    return first,route,n,len(j)


if __name__=='__main__':
    print('id models signatures facets(first,route) blockers(first,route)',
          '(minimum messages, optimal partitions) for first then route, route length histogram')
    totals=[run(i) for i in range(28)]
    print('worst messages (first, route, signature)',tuple(map(max,zip(*totals)))[:3])
    print('number of replayed route facets',sum(z[3] for z in totals))
    for d in (1,2,3):
        names=sorted(product(range(6),repeat=d),reverse=True)
        G=tuple({i for i,x in enumerate(names)
                 if all(a==b or a//3!=b//3 for a,b in zip(x,y))}
                for y in names)
        assert hidden(G)[0]==d
        print('d',d,'first failure counts by size',formula(d))
    print('PASS')
