"""Deterministic finite certificate for the four-row inequality, Python 3.10+."""
from collections import Counter
from itertools import combinations, permutations, product
from math import perm,prod
from functools import cache
import json

assert __debug__
rows=range(4)

def atoms():
    for i in range(8):
        yield (i,15-i)
    for a in product((-1,0,1),repeat=4):
        if sum(map(abs,a)) not in (2,4):
            continue
        W=[]
        for x in range(8):
            c=a[0]+sum(a[j+1]*(-1)**((x>>j)&1) for j in range(3))
            assert c%2==0
            h=(-1)**x.bit_count()*(c//2)
            W.extend([x if h>0 else 15-x]*abs(h))
        yield tuple(sorted(W))

A=tuple(atoms())
ix={a:i for i,a in enumerate(A)}
assert len(ix)==len(A)==48
for a in A:
    assert all(2*sum(x>>i&1 for x in a)==len(a) for i in rows)

def project(x,subset):
    return sum(((x>>i)&1)<<j for j,i in enumerate(subset))

def actions():
    for p in permutations(rows):
        b=[project(x,p) for x in range(16)]
        for z in range(16):
            yield tuple(ix[tuple(sorted(b[x]^z for x in a))] for a in A)
group=tuple(actions())

@cache
def canonical(t):
    return min(tuple(sorted(g[i] for i in t)) for g in group)

def matching(W,T):
    n=1<<(2*len(T))
    f=[1]+[0]*(n-1)
    for w in W:
        v=sum(1<<(2*j+((w>>i)&1)) for j,i in enumerate(T))
        for mask in range(n-1,0,-1):
            left=mask&v
            while left:
                x=left&-left
                left-=x
                f[mask]+=f[mask-x]
    return f[-1]

@cache
def value(t):
    W=tuple(x for i in t for x in A[i])
    m=len(W)//2
    h=0
    for i,j in combinations(rows,2):
        d=sum((x>>i&1) and not (x>>j&1) for x in W)
        h+=2*d*(m-d)
    f3=sum(matching(W,T) for T in combinations(rows,3))
    f4=matching(W,rows)
    num=f3-4*perm(m,3)**2+2*(m-1)*(m-2)*h
    return f4-perm(m,4)**2+(m-1)*(m-2)**2*(m-3)*h-(m-2)*(m-3)*num

def diff(t):
    return sum((-1)**(len(t)-j)*value(canonical(u)) for j in range(len(t)+1)
               for u in combinations(t,j))

def equality(t):
    w=[x for i in t for x in A[i]]
    types=Counter(tuple(((x^w[0])>>i)&1 for x in w) for i in rows)
    if max(types.values())>=3:
        return True
    if len(types)!=2:
        return False
    a,b=types
    d=sum(x!=y for x,y in zip(a,b))//2
    return min(d,len(w)//2-d)==1

def assignments(t):
    def D(i,j,x):
        return ((x>>i)^(x>>j))&1
    ans=0
    for j in (1,2,3):
        k,l=sorted(set(rows)-{0,j})
        ans+=sum(D(0,j,a)*(1-D(0,j,b))*D(k,l,c)*(1-D(k,l,d))
              for a,b,c,d in permutations(t))
    return ans

def check(size,limit):
    from itertools import combinations_with_replacement as subs
    bins={}
    seen=set()
    for t in subs(range(limit),size):
        if t in seen:
            continue
        orbit={tuple(sorted(g[i] for i in t)) for g in group}
        assert t==min(orbit) and seen.isdisjoint(orbit)
        seen.update(orbit)
        c=diff(t)
        lengths=tuple(sorted(len(A[i]) for i in t))
        assert (c==0)==(sum(lengths)<8 if size<4 else equality(t))
        assert c>=0
        if size==4:
            assert 3*c>=4*assignments(t)
        if size==3:
            w=[j//2 for j in lengths]
            assert c>=6*prod(w)*sum(a for a in w if a>=2)
        k=''.join(map(str,lengths))
        if k not in bins:
            bins[k]=[]
        bins[k].append((t,len(orbit),c,assignments(t) if size==4 else None))
    return {k:dict(orbits=len(L),multisets=sum(n for _,n,_,_ in L),
            minimum=min(x for _,_,x,_ in L),maximum=max(x for _,_,x,_ in L),
            histogram=dict(sorted(Counter(x for _,_,x,_ in L).items())),
            rows=L) for k,L in sorted(bins.items())}

if __name__=='__main__':
    report={'seed':None,'atoms':A,'certificate':{}}
    for size in range(1,5):
        report['certificate'].update(check(size,48 if size<4 else 8))
    print(json.dumps(report,indent=1))
