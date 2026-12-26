"""Recover a grid at one integral site and audit the linear laws over a trajectory.
Python 3.10+. Binary rank is a lower certificate for integer matrix rank.
The written normal form gives the real upper bound.
"""
from collections import defaultdict
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")


def scramble(count,seed=20261227):
    a=list(range(count))
    for i in range(count-1,0,-1):
        seed=(1664525*seed+1013904223) % (1<<32)
        j=seed%(i+1)
        a[i],a[j]=a[j],a[i]
    return a


def catalogue(grid,home):
    """Only the evidence generator and final scoring know this layout."""
    for x,y in combinations(range(len(home)),2):
        a,b=home[x],home[y]
        if a!=b:
            yield tuple(sorted((grid[a][x],grid[b][y]))),tuple(sorted((grid[b][x],grid[a][y])))


def decode(records):
    """Recover rows, columns and occupied cells from loss/gain signatures alone."""
    ext=defaultdict(set)
    gain=defaultdict(list)
    for p,q in records:
        x,y=p
        ext[x].add(y)
        ext[y].add(x)
        for a in q:
            gain[a].append(set(p))
    occupied=frozenset(ext)
    assert not occupied.intersection(gain)
    groups={x:occupied.difference(ext[x]) for x in ext}
    assert all(len(g)>=2 and all(groups[y]==g for y in g) for g in groups.values())
    rows={g:set(g) for g in groups.values()}
    cols={v:{v} for v in occupied}
    for v,pairs in gain.items():
        x,=set.intersection(*pairs)
        leaves=frozenset(set.union(*pairs)-{x})
        assert leaves in rows and x not in leaves
        cols[x].add(v)
        rows[leaves].add(v)
    R=set(map(frozenset,rows.values()))
    Z=set(map(frozenset,cols.values()))
    assert all(len(r&z)==1 for r,z in product(R,Z))
    assert len(records)==len(set(records))==sum(len(i)*len(j) for i,j in combinations(rows,2))
    return R,Z,occupied


def mask(S):
    return sum(1<<j for j in S)


def add(basis,v):
    while v:
        bit=v & -v
        if bit not in basis:
            basis[bit]=v
            return 1
        v ^= basis[bit]
    return 0


def binary_basis(records):
    table={}
    chosen=[]
    for neg,pos in records:
        if add(table,mask(neg+pos)):
            chosen.append((neg,pos))
    return chosen


def components(m,history):
    ids=list(range(m))
    for i,j in history:
        a,b=ids[i],ids[j]
        ids=[a if x==b else x for x in ids]
    return tuple(frozenset(i for i in range(m) if ids[i]==t) for t in sorted(set(ids)))


def candidate_laws(grid,origin,parts):
    """Support of each primitive ray in the nonnegative cone, coordinate IDs."""
    for r in grid:
        yield frozenset(r)
    for z in zip(*grid):
        yield frozenset(z)
    for i,A in enumerate(parts):
        other=parts[:i]+parts[i+1:]
        for h in range(1,len(other)):
            for out in combinations(other,h):
                S=set().union(*out)
                yield frozenset(row[z] for j,row in enumerate(grid) for z,k in enumerate(origin)
                                if (k in A and j in A|S) or (j in A and k not in A|S))


def check_ray_rank(records,rays,N):
    # Cross-check extremality against the actual data. The restrictions of the
    # observed vectors to a ray support must span a space of codimension one.
    small=binary_basis(records)
    assert len(small)<=N
    for L in rays:
        bits=mask(L)
        basis={}
        for p,q in small:
            a=mask(p)&bits
            b=mask(q)&bits
            assert a.bit_count()==b.bit_count()
            add(basis,a|b)
        assert len(basis)==len(L)-1


def check(cap,history,verbose=False):
    m,n=len(cap),sum(cap)
    ids=scramble(m*n)
    grid=[ids[n*i:n*(i+1)] for i in range(m)]
    origin=[i for i,k in enumerate(cap) for _ in range(k)]
    home=origin[:]
    log=[]
    ranks=[]
    laws=[]
    for t in range(len(history)+1):
        if t:
            i,j=history[t-1]
            a,b=home.index(i),home.index(j)
            home[a],home[b]=home[b],home[a]
        rec=list(catalogue(grid,home))
        R,Z,M=decode(rec)
        assert R==set(map(frozenset,grid)) and Z==set(map(frozenset,zip(*grid)))
        assert M==frozenset(grid[home[z]][z] for z in range(n))
        log.extend(rec)
        parts=components(m,history[:t])
        c=len(parts)
        chosen=binary_basis(log)
        rank=len(chosen)
        assert rank==(m-1)*(n-1)-comb(c-1,2)
        rays=list(candidate_laws(grid,origin,parts))
        assert len(rays)==len(set(rays))==m+n+c*max(0,2**(c-1)-2)
        if verbose:
            # Direct real conservation by equality of integer sums.
            compressed=[(mask(a),mask(b)) for a,b in set(log)]
            for L in rays:
                s=mask(L)
                assert all((p&s).bit_count()==(q&s).bit_count() for p,q in compressed)
            check_ray_rank(log,rays,m*n)
            print(t,c,rank,rank-(ranks[-1] if ranks else 0),m*n-rank,len(rays),len(rays)-m-n)
        ranks.append(rank)
        laws.append(len(rays))
    return ranks,laws


if __name__=='__main__':
    print('scramble LCG 20261227, grid 8 x 32, capacity four')
    print('swaps components rank added dim_conserved primitive excess_primitive')
    ranks,laws=check([4]*8,[(0,i) for i in range(1,8)],True)
    assert ranks==[196,202,207,211,214,216,217,217]
    assert laws==[1048,474,220,110,64,46,40,40]
    n=0
    for h in product(combinations(range(4),2),repeat=3):
        check([2,3,2,2],h)
        n+=1
    print('all three-swap row histories at capacities 2,3,2,2',n)
    print('PASS')
