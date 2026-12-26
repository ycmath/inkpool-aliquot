"""Recover the state from only maximum-curvature interactions.
No access to hidden point IDs or non-anchor joint readings.
"""
from blind import signal, fixture, cases, test
from itertools import combinations,product
from collections import defaultdict,Counter

if not __debug__:
    raise RuntimeError("enable assertions")


def recover(read,count):
    g,A,mix=signal(read,count)
    nb={i:{i} for i in A}
    cross={i:set() for i in A}
    for i,j in combinations(A,2):
        h=mix(i,j)
        if h in (20,40):
            nb[i].add(j)
            nb[j].add(i)
        elif h==0:
            cross[i].add(j)
            cross[j].add(i)
    S=sorted({frozenset(nb[i]&nb[j]) for i in A for j in nb[i] if i<j},key=sorted)
    V=range(len(S))
    assert len(S)==32 and min(map(len,S))>=7
    # Same row exactly when no two incident probes are row-disjoint.
    sets=[set.union(*(cross[p] for p in s)) for s in S]
    R=tuple(sorted({tuple(y for y in V if not sets[x]&S[y]) for x in V}))
    assert len(R)==8 and all(len(r)==4 for r in R)
    owner={x:i for i,r in enumerate(R) for x in r}
    assert len(owner)==32
    E={p:tuple(x for x in V if p in S[x]) for p in A}
    assert all(len(e)==2 for e in E.values())
    adj=[{sum(E[p])-x for p in s} for x,s in enumerate(S)]
    side={0:0}
    todo=[0]
    while todo:
        x=todo.pop()
        for y in adj[x]:
            if y not in side:
                side[y]=1-side[x]
                todo.append(y)
            assert side[y]!=side[x]
    assert len(side)==32
    K=[[15 if x==y else -1 if side[x]==side[y] else
        None if owner[x]==owner[y] else -3 if y in adj[x] else 5 for y in V] for x in V]
    # A distance-3 row has at most 2x2 unknown incidences. Degree 10
    # determines it up to at most two perfect matchings of a 2x2 block.
    refinements=0
    for row in R:
        missing=[(x,y) for x,y in combinations(row,2) if K[x][y] is None]
        choices=[]
        for pat in product((-3,5),repeat=len(missing)):
            need={x:10-K[x].count(-3) for x in row}
            for (x,y),a in zip(missing,pat):
                if a==-3:
                    need[x]-=1
                    need[y]-=1
            if not any(need.values()):
                choices.append(pat)
        assert len(choices) in (1,2)
        if len(choices)==2:
            refinements+=1
            a,b=missing[0]
            for i,j in product(sorted(S[a]),sorted(S[b])):
                u=sum(E[i])-a
                v=sum(E[j])-b
                if owner[u]!=owner[v]:
                    value=mix(i,j)+K[a][v]+K[u][b]-K[u][v]
                    choices=[p for p in choices if p[0]==value]
                    break
        pat,=choices
        for (x,y),a in zip(missing,pat):
            K[x][y]=K[y][x]=a
    return R,K,E,S,refinements


def local_checks():
    # Pair scalar table up to translations. 0 indicates disjoint labels.
    def w(a,b):
        d=(a^b).bit_count()
        return 15-2*d*(6-d)
    table=defaultdict(set)
    for b in range(1,32):
        for c,d in combinations(range(32),2):
            if (c,d)==(0,b) or w(c,d)!=-3:
                continue
            share=bool({0,b}&{c,d})
            table[(15-w(0,b))//2,share].add(abs(w(0,c)-w(0,d)-w(b,c)+w(b,d)))
    assert table=={(5,False):{4,12},(5,True):{12},(8,False):{0,8},
                   (8,True):{16,24},(9,False):{4,12},(9,True):{20}}
    print('curvature, shared label, absolute inner product',[(k,sorted(v)) for k,v in sorted(table.items())])
    for x,y in product(range(32),repeat=2):
        if (x^y).bit_count()%2==0:
            assert sum(w(x,z)==w(y,z)==-3 for z in range(32))==(10 if x==y else 6)


def main():
    local_checks()
    for i,(name,M) in enumerate(cases()):
        raw,truth,W,counts=fixture(M,20261227+i)
        def measured(key):
            # Strictly smaller than 1/64 in original C units.
            return 128*raw(key)+127*(-1)**(len(key)+sum(key))
        from fractions import Fraction
        R,K,E,S,extra=recover(lambda key:Fraction(measured(key),128),len(truth))
        a=len(E)
        assert sum(counts.values())==897+a*(a-1)//2
        full=decode_again(M,20261227+i)
        assert (R,K,S)==(full[0],full[1],full[3])
        print(name,'total readings',sum(counts.values()),'ambiguous rows resolved',extra)
    print('PASS')


def decode_again(M,seed):
    from blind import decode
    raw,truth,_,_=fixture(M,seed)
    return decode(raw,len(truth))


if __name__=='__main__':
    main()
