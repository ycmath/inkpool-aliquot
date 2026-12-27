"""Decode blocks and the optimal width from blind swap responses.
Python >=3.10, exact arithmetic, deterministic. All bit responses are
computed from the initial state, never from a previous probe's endpoint.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("enable assertions")

Z = tuple(range(32))
H = tuple(range(16))
L = tuple(z.bit_count()*(6-z.bit_count()) for z in Z)
K = tuple(15-2*v for v in L)


@cache
def score(t):
    return tuple(sum(K[x^y] for x in t) for y in Z)


@cache
def cost4(t):
    return 24-sum(score(t)[x] for x in t)//4


def covers_of_half(U,budget,positive):
    table = defaultdict(list)
    for t in combinations(sorted(U),4):
        v = cost4(t)
        if int(positive)<=v<=budget:
            table[t[0]].append((t,v))
    def solve(S,left):
        if not S:
            yield ()
            return
        for t,v in table[min(S)]:
            if v<=left and set(t)<=S:
                for tail in solve(S-set(t),left-v):
                    yield (t,)+tail
    return solve(set(U),budget)


@cache
def instances():
    cases = set(covers_of_half(H,16,True))
    opposite = tuple(covers_of_half(Z[16:],0,False))
    assert (len(cases),len(opposite))==(4528,30)
    maps = []
    for p in permutations((1,2,4,8)):
        u = [sum(p[j] for j in range(4) if x>>j&1) for x in H]
        for c in H:
            maps.append(tuple(x^c for x in u))
    assert len(set(maps))==384
    representatives = []
    while cases:
        M = min(cases)
        orbit = {tuple(sorted(tuple(sorted(f[x] for x in t)) for t in M)) for f in maps}
        assert orbit<=cases
        representatives.append((M,len(orbit)))
        cases-=orbit
    assert len(representatives)==28
    return tuple(representatives),opposite


def rays(R,k):
    for group in combinations(R,k):
        for tail in permutations(group[1:]):
            rows = group[:1]+tail
            for v in product(*rows):
                pairs = list(zip(rows,v,v[1:]+v[:1]))
                d4 = sum(score(t)[x]-score(t)[y] for t,x,y in pairs)
                assert d4%4==0
                yield d4//4,sum(L[x^y] for t,x,y in pairs),v


def rotate(R,v):
    receive=dict(zip(v,v[1:]+v[:1]))
    result=tuple(tuple(sorted(receive.get(z,z) for z in row)) for row in R)
    assert all(len(set(t))==4 for t in result)
    return result


@cache
def answer(R):
    """R23A, Theorems 1–2. Compute the winning initial directions.
    The check below also constructs witnesses to the zero-cost goal.
    """
    values=[]
    for k in (2,3,4):
        for d,g,v in rays(R,k):
            assert d>=4
            values.append((F(d*d,4*g),k,v))
    e,k,_=min(values)
    assert k in (2,4) and e<1
    return k,e,tuple(v for price,j,v in values if price==e and j==k)


def matrix(M):
    """For an unordered pair record (2D,G). Within a row use (0,0)."""
    n=4*len(M)
    table=[[(0,0)]*n for _ in range(n)]
    for p,q in combinations(M,2):
        for x,y in product(p,q):
            d4=score(p)[x]-score(p)[y]+score(q)[y]-score(q)[x]
            assert d4%4==0
            table[x][y]=table[y][x]=(d4//2,2*L[x^y])
    return table


def response(M):
    # At t=2/3, nine times the observed cost increment is 3D-G.
    return [[3*d//2-g for d,g in row] for row in matrix(M)]


def components(G):
    left=set(range(len(G)))
    while left:
        part=set()
        todo={min(left)}
        while todo:
            i=todo.pop()
            part.add(i)
            todo|=G[i]-part
        left-=part
        yield part


def clique_covers(G,k,V):
    if not V:
        yield ()
        return
    i=min(V)
    for tail in combinations(sorted(G[i]&V),k-1):
        if all(y in G[x] for x,y in combinations(tail,2)):
            t=(i,)+tail
            for rest in clique_covers(G,k,V-set(t)):
                yield (t,)+rest


def one(S):
    if len(S)!=1:
        raise ValueError("ambiguous")
    return next(iter(S))


def decode(G):
    """Only graph edges available. Infer capacity, blocks, charged side,
    optimal width and the directed first move whenever width four is needed.
    Row order is immaterial. Return point map sender -> recipient's old point.
    """
    count=sum(map(len,G))//2
    k=min(map(len,components(G)))
    candidates=list(clique_covers(G,k,set(range(len(G)))))
    def residual(P):
        return {x:G[x]-set(t) for t in P for x in t}
    def score_cover(P):
        return sum(any(n<=set(t) for t in P) for n in residual(P).values() if len(n)==2)
    P=one([s for s in candidates if score_cover(s)==max(map(score_cover,candidates))])
    D=residual(P)
    sides=sorted(P,key=lambda t:sum(len(D[x]) for x in t))
    assert all(sum(len(D[x])for x in t)<=1 for t in sides[:4])
    assert all(sum(len(D[x])for x in t)>=3 for t in sides[4:])
    active=tuple(sorted(sides[4:]))
    if count<73:
        return P,active,2,{},len(candidates)
    high={x for x in D if len(D[x])>=5}
    marked={x for x in high if any(len(D[y])==1 for y in D[x])}
    chosen=marked | (high & set.intersection(*(D[x] for x in marked)))
    assert len(chosen)==4
    send={}
    for x in chosen:
        z=one((D[x]&high)-chosen)
        u=one({v for v in D[z] if len(D[v])==2})
        send[x]=one(D[u]-{z})
    return P,active,4,send,len(candidates)


def main():
    cases,opposite=instances()
    classes=defaultdict(set)
    covers=Counter()
    for M,m in cases:
        k,e,opts=answer(M)
        if k==4:
            v=one(opts)
            target=rotate(M,v)
            assert all(cost4(t)==0 for t in target)
            print('four',M,'mass',m,'receives next',v)
        for Q in opposite:
            raw=response(M+Q)
            G=[{y for y,value in enumerate(row) if value<=8 and x!=y}
               for x,row in enumerate(raw)]
            P,active,width,send,num=decode(G)
            assert P==M+Q and active==M and k==width
            if k==4:
                assert send==dict(zip(v[1:]+v[:1],v))
            count=sum(map(len,G))//2
            classes[k].add(count)
            covers[num]+=1
    assert max(classes[2])==72 and classes[4]=={73,76}
    print('pass counts 2',sorted(classes[2]))
    print('pass counts 4',sorted(classes[4]))
    print('number of covers before tie break',dict(sorted(covers.items())))
    print('verified',len(cases)*len(opposite),'representative pairs')
    print('PASS')


if __name__=='__main__':
    main()
