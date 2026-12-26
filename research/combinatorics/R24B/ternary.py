"""Keep ternary interactions of the longest exchanges only."""
from blind import signal,cases,fixture
from itertools import combinations,product

if not __debug__:
    raise RuntimeError('enable assertions')


def observe(read,count):
    _,A,mix=signal(read,count)
    data={}
    for i,j in combinations(A,2):
        z=mix(i,j)
        data[i,j]=2 if z in (20,40) else int(z!=0)
    return A,data


def partition(A,record):
    nb={i:{i} for i in A}
    cross={i:set() for i in A}
    for i,j in combinations(A,2):
        h=record[i,j]
        if h==2:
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
    return R,K,E,S

def folded(G):
    """Exact test for the folded 6-cube, via the neighbors of vertex 0."""
    unit=(1,2,4,8,16,31)
    adj=[{j for j,a in enumerate(row) if a==5} for row in G]
    if any(len(t)!=6 for t in adj):
        return False
    lab={0:0}
    lab.update(zip(sorted(adj[0]),unit))
    for p in range(1,32):
        if p in lab:
            continue
        a=adj[0]&adj[p]
        if len(a)==2:
            x,y=a
            lab[p]=lab[x]^lab[y]
    if len(lab)!=22 or len(set(lab.values()))!=22:
        return False
    lookup={frozenset(z^j for j in unit):z for z in range(32)}
    for p in range(1,32):
        if p in lab:
            continue
        if not adj[p]<=lab.keys():
            return False
        word=lookup.get(frozenset(lab[x] for x in adj[p]))
        if word is None:
            return False
        lab[p]=word
    if len(set(lab.values()))!=32:
        return False
    def val(x,y):
        d=(lab[x]^lab[y]).bit_count()
        return 15-2*d*(6-d)
    return all(G[i][j]==val(i,j) for i,j in product(range(32),repeat=2))


def complete(R,K):
    free=[]
    for row in R:
        gaps=[(x,y) for x,y in combinations(row,2) if K[x][y] is None]
        opts=[]
        for pat in product((-3,5),repeat=len(gaps)):
            need={x:10-K[x].count(-3) for x in row}
            for (x,y),a in zip(gaps,pat):
                if a==-3:
                    need[x]-=1
                    need[y]-=1
            if not any(need.values()):
                opts.append(list(zip(gaps,pat)))
        assert len(opts) in (1,2)
        free.append(opts)
    answers=[]
    tries=0
    for edits in product(*free):
        tries+=1
        H=[r[:] for r in K]
        for group in edits:
            for (x,y),v in group:
                H[x][y]=H[y][x]=v
        if folded(H):
            answers.append(H)
    assert len(answers) in (1,2)
    return answers,tries


def solve(A,record):
    R,K,E,S=partition(A,record)
    answers,tries=complete(R,K)
    return R,answers,E,S,tries


if __name__=='__main__':
    for i,(name,M) in enumerate(cases()):
        read,truth,W,counts=fixture(M,20261227+i)
        A,data=observe(read,len(truth))
        R,answers,E,S,tries=solve(A,data)
        K,=answers
        perm=[]
        for e in S:
            z,=set.intersection(*(set(truth[j]) for j in e))
            perm.append(z)
        assert all(K[x][y]==sum(a*b for a,b in zip(W[perm[x]],W[perm[y]]))
                   for x,y in product(range(32),repeat=2))
        assert {frozenset(perm[x] for x in t) for t in R}==set(map(frozenset,M))
        print(name,'anchors',len(A),'ternary symbols',len(data),'local completions',tries,'valid 1')
    print('PASS')
