"""Decode anonymous swap buttons from their individual and joint scalar costs.
All readings are in units of 1/64 of the original cost. The decoder sees
no sign labels, original cells, button endpoints or row IDs.
"""
from itertools import combinations, product
from collections import Counter
from functools import cache

if not __debug__:
    raise RuntimeError("enable assertions")


def rounded(x,d):
    q,r=divmod(x,d)
    if 2*r==d:
        raise ValueError('ambiguous rounding')
    return q+int(2*r>d)


def signal(read,count):
    C=read(())
    H=[read((p,)) for p in range(count)]
    g=[rounded(2*H[p]-read((p,p))-C,16) for p in range(count)]
    assert set(g)<={5,8,9}
    A=[i for i,val in enumerate(g) if val==9]
    @cache
    def score(i,j):
        return 4*rounded(H[i]+H[j]-C-read((i,j)),8)
    def mix(i,j):
        assert i!=j and (g[i]==9 or g[j]==9)
        return score(min(i,j),max(i,j))
    return g,A,mix


def decode(read,count):
    g,A,mix=signal(read,count)
    nb={i:{i} for i in A}
    for i,j in combinations(A,2):
        if mix(i,j) in (20,40):
            nb[i].add(j)
            nb[j].add(i)
    stars=sorted({frozenset(nb[i]&nb[j]) for i in A for j in nb[i] if i<j},key=sorted)
    n=len(stars)
    assert n==32 and min(map(len,stars))>=7
    E={i:tuple(x for x,S in enumerate(stars) if i in S) for i in A}
    assert all(len(v)==2 for v in E.values())
    for i in range(count):
        if g[i]!=9:
            E[i]=tuple(x for x,S in enumerate(stars)
                       if all((abs(mix(i,j))>=16 if g[i]==8 else abs(mix(i,j)) in (12,24))
                              for j in S))
            assert len(E[i])==2
    assert len(set(E.values()))==count
    pairs={v:i for i,v in E.items()}
    rows={frozenset(y for y in range(n) if tuple(sorted((x,y))) not in pairs)
          for x in range(n)}
    R=tuple(sorted(tuple(sorted(r)) for r in rows))
    assert len(R)==8 and all(len(r)==4 for r in R)
    owner={x:i for i,r in enumerate(R) for x in r}
    assert len(owner)==n
    K=[[None]*n for _ in range(n)]
    for x in range(n):
        K[x][x]=15
    for (x,y),i in pairs.items():
        assert owner[x]!=owner[y]
        K[x][y]=K[y][x]=15-2*g[i]
    for row in R:
        for a,b in combinations(row,2):
            for i,j in product(sorted(stars[a]),sorted(stars[b])):
                u=sum(E[i])-a
                v=sum(E[j])-b
                if owner[u]!=owner[v]:
                    K[a][b]=K[b][a]=mix(i,j)+K[a][v]+K[u][b]-K[u][v]
                    break
            assert K[a][b] in (5,-1,-3)
    return R,K,tuple(E[i] for i in range(count)),stars

def fixture(rows,nonce=20261227):
    """Generate a meter from 15 raw pair coordinates, plus separate audit data."""
    home={x:i for i,t in enumerate(rows) for x in t}
    W=[tuple(1-2*(((x>>i)^(x>>j))&1) for i,j in combinations(range(6),2))
       for x in range(32)]
    B=[[sum(W[x][j] for x in t)*2 for j in range(15)] for t in rows]
    edges=[(x,y) for x,y in combinations(range(32),2) if home[x]!=home[y]]
    for i in range(len(edges)-1,0,-1):
        nonce=(1664525*nonce+1013904223)%(1<<32)
        j=nonce%(i+1)
        edges[i],edges[j]=edges[j],edges[i]
    v=[]
    for x,y in edges:
        v.append({home[x]:tuple(b-a for a,b in zip(W[x],W[y])),
                  home[y]:tuple(a-b for a,b in zip(W[x],W[y]))})
    base=64*48-sum(x*x for row in B for x in row)
    half=[base-sum(2*x*y+y*y for i,z in q.items() for x,y in zip(B[i],z)) for q in v]
    counts=Counter()
    def read(key):
        counts[len(key)]+=1
        if not key:
            return base
        if len(key)==1:
            return half[key[0]]
        i,j=key
        return half[i]+half[j]-base-2*sum(x*y for a,u in v[i].items() if a in v[j]
                                            for x,y in zip(u,v[j][a]))
    return read,edges,W,counts


A0=((0,1,3,4),(2,6,7,10),(5,8,9,13),(11,12,14,15))
B0=((0,1,3,4),(2,6,7,10),(5,9,11,13),(8,12,14,15))
clean=tuple(tuple(range(i,i+4)) for i in range(0,32,4))


def cases():
    yield 'A',A0+clean[4:]
    yield 'B',B0+clean[4:]
    for n in range(4,9):
        order=(0,3,5,6)[:n//2]+(1,2,4,7)[:n-n//2]
        x=[set(t) for t in clean]
        def y(i):
            return 4*i+i.bit_count()%2
        for i,j in zip(order,order[1:]+order[:1]):
            x[i].remove(y(i))
            x[i].add(y(j))
        yield 'P'+str(n),tuple(tuple(sorted(t)) for t in x)
    yield 'clean',clean
    yield 'interleaved',tuple(tuple(range(i,32,8)) for i in range(8))
    yield 'eight_ties',tuple(tuple(x^t for t in (0,3,4,7)) for x in (0,1,8,9,16,17,24,25))


def test(name,rows,seed):
    read,truth,W,counts=fixture(rows,seed)
    R,K,E,S=decode(read,len(truth))
    perm=[]
    for fiber in S:
        z,=set.intersection(*(set(truth[i]) for i in fiber))
        perm.append(z)
    assert sorted(perm)==list(range(32))
    assert {frozenset(perm[i] for i in r) for r in R}==set(map(frozenset,rows))
    assert all(set(truth[i])=={perm[x] for x in e} for i,e in enumerate(E))
    assert all(K[x][y]==sum(a*b for a,b in zip(W[perm[x]],W[perm[y]]))
               for x in range(32) for y in range(32))
    a=sum(map(len,S))//2
    print(name,'anchors',a,'physical readings',sum(counts.values()),'min star',min(map(len,S)))
    assert sum(counts.values())<=1+2*len(E)+a*(a-1)//2+a*(len(E)-a)
    return R,K,E,perm


if __name__=='__main__':
    for i,(name,r) in enumerate(cases()):
        test(name,r,20261227+i)
    print('PASS')
