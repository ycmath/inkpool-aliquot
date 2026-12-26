"""Exact deterministic checks for SWITCH.md. Standard library, Python >= 3.9."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import perm
import json

def kernel(b, h, j):
    return Q((b-h+1)*perm(b+j,h)*perm(b-j,h),perm(b,h)**2)

def curvature(b, h, j):
    value = sum(c*kernel(b,h+i,j) for i,c in enumerate((1,-2,1)))
    assert value == Q(perm(b+j,h)*perm(b-j,h)*j*j*(j*j-1),
                      perm(b,h)**2*(b-h)**2*(b-h-1))
    return value

def weight(M, ell, y, r):
    z = M-y
    return (r-2)*y*z+(3-ell)*z+(ell-1)*y+Q(M*(M-1)*(6-r),10)

def verify_ratios():
    totals = Counter()
    for m in range(5,61):
        b=m-3
        M=m-4
        for h in range(m-4):
            d=b-h-2
            g=curvature(b,h,2)
            r=curvature(b,h,3)/g if b>=3 else Q(6)
            T=(b+1)**2*curvature(b+1,h,2)/g
            assert 0<=r<=6 and (b==2 or r==Q(6*d*(b+3),(b-2)*(d+5)))
            assert T==Q((b-1)*(b+3)*(d+2),d+5)
            assert T==M*(M+1)-Q(M*(M-1)*(6-r),10)
            totals["kernel_ratios"]+=1
        for ell,y,r in product(range(5), range(M+1), (0,6)):
            w=weight(M,ell,y,r)
            if w<0:
                assert (ell,y) in ((4,0),(0,M))
                transformed=weight(M,3,1,r)
                assert transformed==weight(M,1,M-1,r) and w+2*M*transformed>=0
                totals["negative_endpoints"]+=1
            totals["endpoint_weights"]+=1
    return dict(totals)

def local():
    totals=Counter()
    for m in range(5,8):
        M=m-4
        edges={k:[(1<<i)|(1<<j) for i,j in combinations(range(m),2)
                  if ((k>>i)^(k>>j))&1] for k in range(0,1<<m,2)}
        for c,d in combinations(sorted(edges)+[1<<m],2):
            if d==1<<m:
                d=c
            groups=Counter(e|f for e in edges[c] for f in edges[d] if not e&f)
            for x in range(m+1):
                table=Counter()
                for mask,n in groups.items():
                    ell=(mask&((1<<x)-1)).bit_count()
                    table[ell]+=n
                for r in (0,6):
                    score=sum(n*weight(M,ell,x-ell,r) for ell,n in table.items())
                    assert score>=0
                    totals["half_cut_pair_endpoint_checks"]+=1
    return dict(totals)

def direct(m):
    """Compute the original G by unrestricted disjoint-edge counting."""
    U=range(2*m)
    @lru_cache(None)
    def edges(c):
        return [(1<<i)|(1<<j) for i in U if (c>>i)&1
                 for j in U if not ((c>>j)&1)]
    @lru_cache(None)
    def H(J):
        state={0:1}
        for c in J:
            new=defaultdict(int)
            for old,n in state.items():
                for e in edges(c):
                    if not old&e:
                        new[old|e]+=n
            state=new
        h=0
        for i,j in combinations(J,2):
            k=(i&~j).bit_count()
            h+=2*k*(m-k)
        return Q(h,m*m*(m-1))+(m-len(J)+1)*(Q(sum(state.values()),perm(m,len(J))**2)-1)
    @lru_cache(None)
    def G(J):
        return H(J)-sum(H(triple) for triple in combinations(J,3))
    B=(1<<m)-1
    stats=Counter()
    def take(indices):
        return sum(1<<i for i in indices)
    masks=[B,B^1^(1<<m),take(range(0,2*m,2)),take((i+m//2)%(2*m) for i in range(m)),
           take((i*3)%(2*m) for i in range(m)) if m%3 else B^3^(3<<m)]
    for a,c,d in [(1,2,3),(2,3,4),(1,1,1),(0,2,2),(3,0,4),(1,0,1),(3,4,3),(4,3,2)]:
        A,C,D=masks[a],masks[c],masks[d]
        def g(p,q):
            return G(tuple(sorted((A,)*p+(B,)*q+(C,D))))
        for h in range(m-4):
            x=sum(k*(g(1,h+i)-g(0,h+i)) for i,k in enumerate((1,-2,1)))
            assert x>=0
            stats["direct_third_differences"]+=1
        for p in range(1,m-2):
            for q in range(1,m-1-p):
                assert g(p,q)>=p*q*g(1,1)+max(g(p,0),g(0,q))>=0
                stats["direct_lower_bounds"]+=1
    return dict(stats)

if __name__=="__main__":
    assert __debug__
    print(json.dumps({"config":{"seed":None,"output":"switch_check.json",
            "ratio_m":[5,60],"local_m":[5,7],"direct_m":[5,7],
            "local":"all pairs up to cut reversals and row order, all choices of x up to permutation",
            "direct":"eight deterministic quadruples per m, every feasible h,p,q"},
            "arithmetic":"exact integers and fractions",
            "role":"exploratory checks of analytic proof",
            "failure":{"m":5,"h":0,"ell":4,"y":0,"r":6,
                       "w":int(weight(1,4,0,6)),"neighbor_weight":int(weight(1,3,1,6))},
            "checks":verify_ratios() | local(), "direct":{m:direct(m) for m in range(5,8)}},
            indent=2,sort_keys=True))
