"""Find a coarser set of objects from reply patterns, then check the graph theorem.
Python >=3.10, no random choices. All 105 pairings are tried.
"""
from collections import Counter
from itertools import combinations,product
from functools import cache
from adaptive import templates,table,addtarget,tree

if not __debug__:
    raise RuntimeError('enable assertions')


def pairings(U):
    if not U:
        yield ()
        return
    x=min(U)
    for y in sorted(U-{x}):
        for rest in pairings(U-{x,y}):
            yield ((x,y),)+rest


def infer(Q,A):
    V=set().union(*map(set,Q))
    for B in pairings(V):
        row={x:i for i,b in enumerate(B) for x in b}
        def edge(q):
            return tuple(sorted(map(row.get,q)))
        edges=Counter(map(edge,Q))
        if not all(i!=j and k==4 for (i,j),k in edges.items()):
            continue
        if not all(len({edge(q) for q,v in zip(Q,a) if v})==len(edges)==sum(a) for a in A):
            continue
        yield B,tuple(sorted(edges))


def reduce27():
    R,Q,W=table(*templates(),27)
    A=sorted(set(w[0] for w in W))
    assert len(A)==16 and len(W)==256 and len(Q)==16
    assert all(set(w[1])=={q for q,v in zip(Q,w[0]) if v} for w in W)
    B,E=tuple(infer(Q,A))[0]
    assert len(list(infer(Q,A)))==1
    assert sum(1 for _ in pairings(set().union(*map(set,Q))))==105
    assert E==((0,1),(0,2),(1,3),(2,3))
    print('unique pairs on eight probe endpoints',B,'links',E)
    predicted=set()
    for bits in product((0,1),repeat=4):
        hits=set()
        for i,j in E:
            def point(u,v):
                # Choose the bit-indexed point for the lower-numbered neighbor.
                N=sorted(x+y-u for x,y in E if u in (x,y))
                return B[u][bits[u]^N.index(v)]
            hits.add(tuple(sorted((point(i,j),point(j,i)))))
        predicted.add(tuple(p in hits for p in Q))
    assert predicted==set(A)
    targets=[set.intersection(*(addtarget(w) for w in W if w[0]==a)) for a in A]
    assert all(len(t)==7 for t in targets)
    counts=Counter((any(x and y for x,y in zip(A[i],A[j])),bool(targets[i]&targets[j]))
                   for i,j in combinations(range(16),2))
    assert counts=={(True,False):64,(False,True):8,(False,False):48}
    print('two signatures, (common first, common terminal)',sorted(counts.items()))
    print('depths',tuple(tree(R,Q,W,g)[0]for g in ('first','route','signature')))


def graph(n,E,exhaust):
    # Find a maximum matching and a nonadaptive distinguishing family.
    best=()
    for size in range(n//2,0,-1):
        best=next((a for a in combinations(E,size) if len(set().union(*map(set,a)))==2*size),None)
        if best:
            break
    seen=set().union(*map(set,best))
    stream=[(x,y,a,b) for x,y in best for a,b in ((0,0),(0,1),(1,0))]
    for x in sorted(set(range(n))-seen):
        y=next(i+j-x for i,j in E if x in (i,j))
        assert y in seen
        stream.extend([(x,y,0,0),(x,y,0,1)])
    k=2*n-len(best)
    assert len(stream)==k
    assert len({tuple((w[x],w[y])==(a,b) for x,y,a,b in stream)
                for w in product((0,1),repeat=n)})==2**n
    if not exhaust:
        return
    # Independent finite check of the lower bounds.
    cols=[sum(1<<s for s in range(1<<n) if ((s>>i)&1,(s>>j)&1)==(a,b))
          for i,j in E for a,b in product((0,1),repeat=2)]
    all_states=(1<<(1<<n))-1
    @cache
    def depth(cell):
        if cell.bit_count()<=1:
            return 0
        return 1+min(max(depth(cell&p),depth(cell&~p)) for p in cols if cell&p and cell&~p)
    parts=[{x} for x in range(n)]
    for i,j in E:
        a,b=parts[i],parts[j]
        for x in a|b:
            parts[x]=a|b
    c=len(set(map(frozenset,parts)))
    assert depth(all_states)==n+c
    pairs=list(combinations(range(1<<n),2))
    full=(1<<len(pairs))-1
    separated=[sum(1<<j for j,(a,b) in enumerate(pairs) if ((p>>a)^(p>>b))&1) for p in cols]
    for family in combinations(separated,k-1):
        obs=0
        for p in family:
            obs|=p
        assert obs!=full


if __name__=='__main__':
    reduce27()
    for n in range(2,7):
        possible=list(combinations(range(n),2))
        count=0
        for m in range((n+1)//2,len(possible)+1):
            for E in combinations(possible,m):
                if len(set().union(*map(set,E)))<n:
                    continue
                graph(n,E,n<=4)
                count+=1
        print('vertices',n,'labelled graphs without isolates',count,'direct lower check',n<=4)
    print('PASS')
