"""Exact connectivity for C<3 from the set of all square tilings.
Python 3.10+, standard library. A tile's cost is multiplied by four.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,permutations,product
if not __debug__:raise RuntimeError("Enable assertions")
D=(1,2,4,8,16,31)
F=(1<<32)-1
def h(x):return min(x.bit_count(),6-x.bit_count())
def mask(a):return sum(1<<x for x in a)
def xor(a):return a[0]^a[1]^a[2]^a[3]
def sig(a):return sum((-1)**x.bit_count()for x in a)
@lru_cache(None)
def cost(A):
    return 3*(sig(A)//2)**2+4*sum(h(x^y)==3 for x,y in combinations(A,2))
alltiles=defaultdict(list)
byxor=defaultdict(list)
for A in combinations(range(32),4):
    c=cost(A)
    alltiles[c].append(A)
    byxor[c,xor(A),sig(A)].append(A)
opts=[[a for a in alltiles[0] if j in a]for j in range(32)]
@lru_cache(None)
def count(m):
    if not m:return 1
    i=(m&-m).bit_length()-1
    return sum(count(m^mask(a)) for a in opts[i] if m&mask(a)==mask(a))
def cov(m):
    if not m:yield ();return
    i=(m&-m).bit_length()-1
    for a in opts[i]:
        ma=mask(a)
        if m&ma==ma:
            for z in cov(m^ma):yield (a,)+z
def flip(a,x,y):return tuple(sorted(set(a)-{x}|{y}))
def open_peak(c,d,b):
    # For (1-t)c+td+bt(1-t), strictly below 12 on [0,1].
    if c>=12 or d>=12:return False
    if abs(c-d)>=b:return True
    return 2*b*(c+d)+b*b+(c-d)**2<48*b
def swaps(A,B):
    for x,y in product(A,B):
        U,V=flip(A,x,y),flip(B,y,x)
        r=h(x^y)
        if open_peak(cost(A)+cost(B),cost(U)+cost(V),2*r*(6-r)):
            yield tuple(sorted((cost(U),cost(V)))),r,U,V
base=(0,1,2,4)
normal=defaultdict(list)
for a,b,c,d,e,f in permutations(D):
    p=[(a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)
       ^(d if x&8 else 0)^(e if x&16 else 0) for x in range(32)]
    for y in range(32):
        u=[x^y for x in p]
        target=tuple(sorted(u[i] for i in base))
        v=[None]*32
        for j,t in enumerate(u):v[t]=j
        normal[target].append(tuple(v))
assert set(normal)==set(alltiles[3]) and {len(L)for L in normal.values()}=={36}
def image(A,w):return tuple(sorted(w[x] for x in A))
def canonical(P):
    return min(tuple(sorted(image(A,w)for A in P))
               for s in P if cost(s)==3 for w in normal[s])
def neighbors(P):
    a,b=(s for s in P if cost(s)==3)
    for shape,r,u,v in swaps(a,b):
        if shape==(0,0):yield None
        if shape==(3,3):yield canonical((u,v)+tuple(s for s in P if not cost(s)))
    for A in (a,b):
        for B in P:
            if cost(B):continue
            for shape,r,u,v in swaps(A,B):
                if shape==(0,3):
                    # Plus one unchanged star, not included in swaps().
                    assert open_peak(6,6,2*r*(6-r))
                    yield canonical((u,v)+tuple(s for s in P if s!=A and s!=B))
def twostars():
    orbits=Counter()
    for b in byxor[3,xor(base),-sig(base)]:
        if set(base)&set(b):continue
        for R in cov(F^mask(base+b)):
            orbits[canonical((base,b)+R)]+=1
    graph=defaultdict(set)
    for u in orbits:
        for v in neighbors(u):
            assert v is None or v in orbits
            graph[u].add(v)
            graph[v].add(u)
    seen={None:0};todo=[None]
    for u in todo:
        for v in graph[u]:
            if v not in seen:
                seen[v]=seen[u]+1
                todo.append(v)
    assert len(seen)==len(orbits)+1==36
    print('two-star orbits, depth from all squares',sorted(Counter(seen[p] for p in orbits).items()))
    return sum(orbits.values())*len(alltiles[3])//2
def star7():
    outcome=Counter()
    S=(3,5,10,11)
    orbit={image(S,w) for w in normal[base]}
    active=set()
    for B in byxor[7,xor(base),-sig(base)]:
        if set(base)&set(B):continue
        n=count(F^mask(base+B))
        if not n:continue
        found=sorted((shape,d)for shape,d,u,v in swaps(base,B))
        if found:
            assert found==[((0,0),3),((4,4),1)]
            active.add(B)
        outcome[bool(found)]+=n*len(alltiles[3])
    assert active==orbit and len(active)==18
    print('star + 7/4: normalized accessible partners',len(active))
    return outcome
def paths():
    outcome=Counter()
    a=alltiles[4][0]
    for b in byxor[4,xor(a),-sig(a)]:
        if set(a)&set(b):continue
        n=count(F^mask(a+b))
        if not n:continue
        on=False
        for shape,d,u,v in swaps(a,b):
            assert shape in [(0,0),(3,3),(3,7)]
            if shape==(3,7):
                assert any(t==(0,0)for t,_,_,_ in swaps(u,v))
            on=True
        outcome[on]+=n*len(alltiles[4])//2
    return outcome
def stars_path():
    n=0
    for b in alltiles[3]:
        if sig(b)+sig(base) or set(base)&set(b):continue
        for p in byxor[4,xor(base)^xor(b),0]:
            if set(base+b)&set(p):continue
            n+=count(F^mask(base+b+p))
    return n*len(alltiles[3])//2
def main():
    assert sorted(k for k in alltiles if k<12)==[0,3,4,7,8,11]
    assert not open_peak(10,0,26)
    assert not open_peak(10,6,16)
    assert not open_peak(8,8,16)
    assert not open_peak(10,10,10)
    nt=sum(count(F^mask(a)) for a in byxor[8,0,0])
    ns=count(F)
    nstar=twostars()
    d=star7()
    p=paths()
    k=stars_path()
    rows=[('squares',ns,ns),('two-stars',nstar,nstar),('two-paths',sum(p.values()),p[True]),
          ('321',nt,0),('star+7/4',sum(d.values()),d[True]),('two-stars+path',k,0)]
    print('shape, total, accessible from some square partition')
    for row in rows:print(*row)
    print('total',sum(r[1]for r in rows),sum(r[2]for r in rows))
    assert [r[1]for r in rows]==[16065,371520,2396160,146880,1463040,8876160]
    assert [r[2]for r in rows]==[16065,371520,1710720,0,1082880,0]
if __name__=='__main__':main()
