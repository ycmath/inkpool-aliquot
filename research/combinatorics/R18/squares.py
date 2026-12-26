"""Exact connectivity of all square partitions. Python 3.10+ standard library only."""
from barrier import *
from collections import deque
def main():
    V=list(covers(FULL))
    pos={frozenset(t):i for i,t in enumerate(V)}
    assert len(pos)==len(V)==16065
    pool=sorted(set(f for v in V for f in v))
    assert len(pool)==120
    opts=defaultdict(list)
    for a,b in combinations(pool,2):
        if not (mask(a)&mask(b)):opts[mask(a)|mask(b)].append((a,b))
    switches=defaultdict(list)
    for group in opts.values():
        for (a,b),(c,d) in permutations(group,2):
            assert all(len(set(x)&set(y))==2 for x in (a,b) for y in (c,d))
            for u,v in ((c,d),(d,c)):
                B=sum(sum((x-y)**2 for x,y in zip(vec(f),vec(g))) for f,g in ((a,u),(b,v)))
                assert B==192  # (1/4)^2 times B = 12
            switches[a,b].append((c,d))
    # A reference partition with eight parallel faces, and its transposition graph.
    ref=frozenset(f for f in pool if axes(f)==(1,2))
    assert len(ref)==8
    q=[min(ref)]
    for a in q:
        for b in sorted(ref):
            if b not in q and switches[tuple(sorted((a,b)))]:q.append(b)
    assert len(q)==8
    print("transpositions reach all",len(q),"parallel blocks")
    depth={pos[ref]:0}
    q=[pos[ref]]
    directed=0
    for idx in q:
        P=V[idx]
        for a,b in combinations(P,2):
            assert a<b
            for c,d in switches[a,b]:
                nxt=pos[frozenset(P).difference([a,b]).union([c,d])]
                directed+=1
                if nxt not in depth:
                    depth[nxt]=depth[idx]+1
                    q.append(nxt)
    assert len(depth)==16065
    print("vertices, undirected edges, max depth",len(V),directed//2,max(depth.values()))
    print("reachable by depth",sorted(Counter(depth.values()).items()))
    assert sum(bool(starts(P)) for P in V)==14385
    print("all square partitions connected with C <= 3, including arbitrary block labels")
if __name__=="__main__":main()
