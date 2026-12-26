"""Budgeted identity observations and robust selection of one ring.
No random input. This is a finite model of observation memory on R23B cycles.
"""
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise RuntimeError('enable assertions')


def pair_observation(bits, reads):
    # Vertex 0 is the fixed reference. Vertex i uses the i-th bit (i>=1).
    return sum((((bits>>u)^(bits>>v))&1)<<j for j,(u,v) in enumerate(reads))


def candidates(n,reads):
    return [pair_observation(2*x,reads) for x in range(1<<n)]


def width_girth_query():
    # Two triangles with a weighted menu of possible observations. Probes
    # between non-neighbors are optional comparisons in this explicit model.
    rings = [(1,2,3),(4,5,6)]
    weighted = [(0,4,1),(4,1,1),(4,2,1),(4,3,1),(1,2,4),(2,3,4),
                (1,3,4),(0,1,8),(4,5,7),(5,6,7),(4,6,7)]
    words = candidates(6,[(u,v) for u,v,w in weighted])
    best = [(10**9,())]*3
    for mask in range(1<<len(weighted)):
        selected = [e for i,e in enumerate(weighted) if mask>>i&1]
        cost = sum(w for u,v,w in selected)
        # Method 1. Potentially invisible changes at each block are found
        # by comparing all hidden orientation assignments to the zero word.
        kernel = [x*2 for x,p in enumerate(words) if p&mask==0]
        directed = []
        prepared = []
        for ring in rings:
            support = sum(1<<a for a in ring)
            directed.append(all(t&support==0 for t in kernel))
            prepared.append(all(t&support in (0,support) for t in kernel))
        # Method 2. Connectivity of measured pairs, independent of outcomes.
        parent = list(range(7))
        def root(i):
            while i!=parent[i]:
                i=parent[i]
            return i
        for u,v,w in selected:
            parent[root(u)] = root(v)
        assert prepared==[len({root(i) for i in R})==1 for R in rings]
        assert directed==[all(root(i)==root(0) for i in R) for R in rings]
        for j,ok in enumerate((any(prepared),any(directed),all(directed))):
            if ok:
                best[j]=min(best[j],(cost,tuple((u,v) for u,v,w in selected)))
    assert [x for x,v in best]==[3,4,18]
    print('weighted read sets',1<<len(weighted),'prepared / issued / all',best)


def menu(g,kind):
    if kind=='none':
        return []
    if kind=='blind':
        return [(i,1+i%g) for i in range(1,g+1)]
    path = [(0,1)]+[(i,i+1) for i in range(1,g)]
    if kind=='path':
        return path
    if kind=='loop':
        return path+[(g,0)]
    if kind=='full':
        return menu(g,'blind')+[(0,i) for i in range(1,g+1)]
    raise ValueError(kind)


def observed(g,kind):
    reads = menu(g,kind)
    table = candidates(g,reads)
    dist = min((x^y).bit_count() for x,y in combinations(table,2))
    # (closest distance, second closest distance) with multiplicity
    counts = Counter()
    for y in range(1<<len(reads)):
        a,b = sorted((y^x).bit_count() for x in table)[:2]
        counts[a,b]+=1
    return dist,counts


def failure(g,kinds):
    data = [observed(g,k) for k in kinds]
    ds = sorted([d for d,_ in data]+[0],reverse=True)
    levels = Counter()
    for t in product(*(obs.items() for _,obs in data)):
        # Product worlds. Ambiguity in every ring is necessary and sufficient:
        # to keep two different local commands live in ring i, combine its
        # second candidate with the best candidates in all other rings.
        base = sum(a for (a,b),n in t)
        mass = 1
        for _,n in t:
            mass *= n
        levels[base+max(b-a for (a,b),n in t)] += mass
    assert min(levels)==(ds[0]+ds[1]+1)//2
    print('g',g,'read menus',kinds,'distances',ds[:-1],
          'first failure',min(levels),'transcripts',sum(levels.values()))


def direct(g,kinds):
    # Independent full enumeration with intersections of available actions.
    sizes = [len(menu(g,k)) for k in kinds]
    tables = [candidates(g,menu(g,k)) for k in kinds]
    origins = []
    for world in product(range(1<<g),repeat=len(kinds)):
        word = sum(T[x]<<sum(sizes[:i]) for i,(T,x) in enumerate(zip(tables,world)))
        commands = sum(1<<(i*(1<<g)+x) for i,x in enumerate(world))
        origins.append((word,commands))
    radius = sum(sizes)+1
    for y in range(1<<sum(sizes)):
        options = -1
        for loss,cmd in sorted(((word^y).bit_count(),cmd) for word,cmd in origins):
            options &= cmd
            if options==0:
                radius=min(radius,loss)
                break
    ds = sorted([observed(g,k)[0] for k in kinds]+[0],reverse=True)
    assert radius==(ds[0]+ds[1]+1)//2
    print('direct world intersections',g,kinds,'first failure',radius,
          'worlds x transcripts',len(origins)*(1<<sum(sizes)))


if __name__=='__main__':
    width_girth_query()
    for g in (3,4):
        for ks in [('blind',),('loop',),('loop','loop'),('full','loop','path'),
                   ('full','full','full','full'),('path','path','path')]:
            failure(g,ks)
    direct(4,('loop',))
    direct(4,('loop','loop'))
    direct(3,('full','path'))
    direct(3,('path','path','path'))
    print('PASS')
