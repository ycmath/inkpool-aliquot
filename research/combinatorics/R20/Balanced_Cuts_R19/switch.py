"""Verify accessibility of all labeled square tilings through two-star swaps.
Run in same directory as access.py with Python 3.10+.
"""
from access import alltiles,swaps,cov,F,Counter,defaultdict,combinations
from itertools import permutations

def main():
    groups=defaultdict(list)
    for a,b in combinations(alltiles[0],2):
        if not set(a)&set(b):groups[frozenset(a+b)].append((a,b))
    sizes=Counter(map(len,groups.values()))
    assert sizes=={1:4500,3:80}
    print('union multiplicities',sorted(sizes.items()))
    links=defaultdict(list)
    for L in groups.values():
        if len(L)==1:continue
        for a,b in L:
            reachable=set()
            for shape,r,u,v in swaps(a,b):
                if shape!=(3,3):continue
                assert r==3
                for s,d,p,q in swaps(u,v):
                    if s!=(0,0):continue
                    assert d==3
                    reachable.add((p,q))
            assert reachable=={x for t in L for x in permutations(t)}-{(b,a)}
            links[a,b].extend(t for t in L if t!=(a,b))
    ref=frozenset(tuple(range(i,i+4)) for i in range(0,32,4))
    todo=[min(ref)]
    for x in todo:
        for y in sorted(ref):
            if y not in todo and links[tuple(sorted((x,y)))]:todo.append(y)
    assert len(todo)==8
    print('connected transpositions among reference blocks',len(todo))
    queue=[ref];seen=set(queue)
    edges=0
    for A in queue:
        for a,b in combinations(sorted(A),2):
            for t in links[a,b]:
                B=A.difference([a,b]).union(t)
                edges+=1
                if B not in seen:queue.append(B);seen.add(B)
    assert seen=={frozenset(t)for t in cov(F)}
    assert len(seen)==16065 and edges==2*80640
    print('all square tilings connected at C=2',len(seen),edges//2)
if __name__=='__main__':main()
