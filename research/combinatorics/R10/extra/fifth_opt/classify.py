from functools import cache
from itertools import combinations,product
from collections import Counter
from math import factorial,prod
@cache
def kp(mask,n):
    # Permutation expansion of injective slot moments. Each cycle supplies 2 * mu.
    if not mask: return {():1}
    ans=Counter()
    u=mask&-mask;rest=mask^u;i=rest
    while i:
        a=i|u
        par=sum(((((a>>(2*j))&3).bit_count())%2)<<j for j in range(n))
        if par.bit_count()!=1:
            c=(-1)**i.bit_count()*factorial(i.bit_count())*2
            for term,n0 in kp(mask^a,n).items():ans[tuple(sorted((par,)+term))]+=c*n0
        i=(i-1)&rest
    return {k:v for k,v in ans.items() if v}
def terms(t):
    # 4**t * J_t
    s=Counter()
    for u in range(t+1):
        x=Counter({():prod(2*(2*j-3) for j in range(t-u))*(-1)**u})
        for j in range(u,t):
            X=Counter()
            for a,c in x.items():
                X[(0,)+a]+=c
                X[a]-=j*c
            x=X
        for U in combinations(range(t),u):
            y=sum(3<<(2*i) for i in U)
            for a,c in kp(y,t).items():
                for b,d in x.items():s[b+a]+=c*d
    return {k:v for k,v in s.items() if v}

# The preceding two routines expand the polynomial as in FIVE.md.
T = terms(5)
I = range(5)
E = tuple(combinations(I,2))
BITS = tuple(1<<i for i in I)
WORDS = tuple(product((-1,1),repeat=5))
CHI = [[prod(x[i] for i in I if u>>i&1) for u in range(32)] for x in WORDS]
WIN = [(0,0,0,0), (1,0,1,1), (0,-2,-2,6), (-1,0,3,11),
       (0,0,4,12), (1,0,-3,5), (0,-2,2,2), (-1,0,-1,15)]

def lower(r):
    """Every assignment before reversing or permuting rows."""
    p = (0,1,0,-1)[r%4]
    for zz in product((-2,2) if r in (2,6) else (0,),repeat=10):
        a = [0]*32
        for (i,j),z in zip(E,zz):
            mask = BITS[i] + BITS[j]
            a[mask], a[31-mask] = p,z
        choices = []
        for i in I:
            u = (-r-6*p-sum(z for ij,z in zip(E,zz) if i in ij))%8
            if r == 5:
                assert u == 5
                choices.append((-3,5))
            elif u == 4:
                choices.append((-4,4))
            else:
                choices.append((u if u<4 else u-8,))
        for ww in product(*choices):
            for b,w in zip(BITS,ww):
                a[31-b]=w
            yield tuple(a)

def endpoint(r,a):
    H = [sum(row[j]*a[j] for j in range(1,31)) for row in CHI]
    d = -min(h for h,row in zip(H,CHI) if row[31]<0)
    e = -min(h for h,row in zip(H,CHI) if row[31]>0)
    assert all((r+h+(r-d)*row[31])%16==0 for h,row in zip(H,CHI))
    return d,e

def polynomial(a,d):
    """Ordinary coefficients of 4J after substituting v = m-d."""
    co = [0]*6
    for k,c in T.items():
        u,j = k.count(0),k.count(31)
        c *= prod(a[t] for t in k if t not in (0,31))
        if c==0:continue
        if j:
            assert k==(31,31) and c==-36*1024
            co[0]+=c*d*d
            co[1]-=2*c*d
            co[2]+=c
        else:
            co[u]+=c
    assert all(t%256==0 for t in co)
    return tuple(t//256 for t in co)

def main():
    assert __debug__ and len(T)==387
    assert {k:c for k,c in T.items() if 31 in k} == {
        **{(j,31-j,31):12288 for j in range(1,16) if j.bit_count() in (2,3)},
        (31,31):-36864}
    print("r lower scores winners d e | coefficients of 4J in descending degree")
    for r,(p,z,w,d) in enumerate(WIN):
        base=tuple((0,0,p,z,w,0)[t.bit_count()] for t in range(32))
        orbit={base} if p else {tuple(x*y for x,y in zip(base,row)) for row in CHI if row[31]==1}
        D,e = endpoint(r,base)
        assert D==d and d+e<=36
        best=polynomial(base,d)
        totals=Counter()
        winners=set()
        for a in lower(r):
            f,g = endpoint(r,a)
            score=polynomial(a,f)
            totals[score]+=1
            diff=[x-y for x,y in zip(score,best)]
            assert not any(diff[2:])
            if score==best:
                assert f==d
                winners.add(a)
            else:
                assert diff[1]>=0 and diff[0]+max(18,f)*diff[1]>0
        assert orbit==winners
        print(r,sum(totals.values()),len(totals),len(winners),d,e,"|",*reversed(best))
    print("PASS")

if __name__=="__main__":
    main()
