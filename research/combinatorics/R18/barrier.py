"""R18. Exact path certificates, no sampling, Python 3.10+ standard library.
Costs below are measured in C=8*Delta. Print order is deterministic.
"""
from fractions import Fraction as Q
from itertools import combinations,permutations,product
from collections import defaultdict,Counter
from functools import lru_cache
if not __debug__: raise RuntimeError("enable assertions")

D=(1,2,4,8,16,31)
FULL=(1<<32)-1
T=(0,1,6,7)
def mask(t): return sum(1<<j for j in t)
def dist(x,y):
    n=(x^y).bit_count()
    return min(n,6-n)
def norm2(x,y): return (0,20,32,36)[dist(x,y)]
def face(p,i,j):return tuple(sorted([p,p^i,p^j,p^i^j]))
def vec(f):
    return tuple(sum(1-2*((x>>i ^ x>>j)&1) for x in f) for i,j in combinations(range(6),2))
@lru_cache(None)
def cost(f):
    return 6-Q(sum(i*i for i in vec(f)),16)
def C(P):return sum(cost(f) for f in P)
def axes(f):return tuple(a for a in D if f[0]^a in f)
def starts(P):return tuple(a for a in D if all(a not in axes(f) for f in P))
def aligned(R):return tuple(a for a in [2,4] if all(a not in axes(f) for f in R))
def swap(P,x,y):
    assert x!=y and not any(x in f and y in f for f in P)
    return tuple(tuple(sorted(y if z==x else x if z==y else z for z in f))for f in P)
opts=[[face(x,i,j) for i,j in combinations(D,2)]for x in range(32)]
def covers(left):
    if left==0:
        yield ()
        return
    i=(left&-left).bit_length()-1
    for f in opts[i]:
        m=mask(f)
        if m&left==m:
            for R in covers(left^m):yield (f,)+R

def transforms():
    # coordinate swaps in the doubleton and permutations in the triple,
    # followed by translations by T. All preserve T.
    for i,j in permutations([2,4]):
        for a,b,c in permutations([8,16,31]):
            for q in T:
                yield tuple(q^(x&1)^(i if x&2 else 0)^(j if x&4 else 0)
                            ^(a if x&8 else 0)^(b if x&16 else 0) for x in range(32))
def transform(f,w):return tuple(sorted(w[x] for x in f))
W=tuple(transforms())
assert len(set(W))==48
for w in W:
    assert sorted(w)==list(range(32)) and transform(T,w)==T
    assert all(dist(x,y)==dist(w[x],w[y]) for x,y in combinations(range(32),2))

# The discovery search over point exchanges is replaced by four explicit
# recipes. Verification requires no assumption about the search space.
recipes=(
    ((0,3),(6,11),(6,8),(7,9)),
    ((0,3),(6,11),(0,14),(1,15)),
    ((0,3),(6,11),(10,4),(11,5)),
    ((0,22),(1,23))
)
def curve(P,x,y):
    V=swap(P,x,y)
    B=Q(norm2(x,y),8)
    assert B==Q(sum((a-b)**2 for u,v in zip(P,V) for a,b in zip(vec(u),vec(v))),16)
    L,R=C(P),C(V)
    def value(t):return (1-t)*L+t*R+t*(1-t)*B
    k=min(1,max(0,(B+R-L)/(2*B)))
    return V,k,value(k)

def cert(P,steps):
    vals=[]
    for x,y in steps:
        if any(x in f and y in f for f in P):return None
        P,k,height=curve(P,x,y)
        vals.append((C(P),k,height))
    if C(P) or not starts(P):return None
    return vals
def boundary(P):
    # Test every 2-cycle at m=1 and m=10/9. A k>=3 cycle is
    # bounded uniformly by 2+(3-2/k)m-9m^2/(4k).
    t1=Q(1,2)
    t2=Q(5,9)
    vals=[]
    def replace(f,x,y):return tuple(sorted(set(f)-{x}|{y}))
    for a,b in combinations(P,2):
        for x,y in product(a,b):
            new=2-cost(a)-cost(b)+cost(replace(a,x,y))+cost(replace(b,y,x))
            B=Q(norm2(x,y),8)
            vals.append(tuple(2*(1-t)+new*t+B*t*(1-t) for t in [t1,t2]))
    assert len(vals)==448
    return tuple(map(min,zip(*vals)))

def main():
    assert cost(T)==2
    hist=Counter()
    examples=set()
    covered=set()
    # Work with the original 306, without quotienting for the lower bound.
    allR=list(covers(FULL^mask(T)))
    assert len(allR)==306
    for R in allR:
        if not aligned(R):continue
        P=(T,)+R
        b1,b2=boundary(P)
        M,m=max((b1,Q(1)),(b2,Q(10,9)))
        assert M in [3,Q(61,18)]
        assert 2+Q(7,3)*m-Q(3,4)*m*m>M
        # Membership of the two neighbors in the same residual square.
        split=not any({2,3}<=set(f) or {4,5}<=set(f) for f in R)
        assert (M==Q(61,18))==split
        hist[len(aligned(R)),M]+=1
        if R in covered: continue
        orbit={tuple(sorted(transform(f,w)for f in R))for w in W}
        covered.update(orbit)
        assert all(aligned(z)for z in orbit)
        found=False
        for w in W:
            for j,q in enumerate(recipes):
                steps=tuple((w[x],w[y]) for x,y in q)
                result=cert(P,steps)
                if result and max(t[2]for t in result)==M:
                    found=True
                    print("orbit",len(orbit),"tiling",R,"path",steps,"peak",M)
                    if j not in examples:
                        examples.add(j)
                        print("recipe",j+1,"steps",(len(result)))
                        for c,u,h in result:print("C_end, maximizing parameter, peak",c,u,h)
                    break
            if found:break
        assert found
    assert len(covered)==252
    assert hist=={(1,Q(3)):192,(2,Q(3)):42,(2,Q(61,18)):18}
    for (n,M),v in sorted(hist.items()):
        print("anchors, C, Delta, fixed counts, global counts",n,M,M/8,v,480*v)
    print("lower certificates",448*len(covered),"paired tests at two levels")
    print("all 252 admissible completions checked")
if __name__=='__main__':main()
