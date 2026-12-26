"""Exact pair-preserving directions, support budget 12. Python 3.10+, no dependencies."""
from itertools import permutations, combinations_with_replacement, combinations
from functools import cache
from collections import Counter
import json

@cache
def choices(k):
    return tuple(x for x in range(1<<k) if x.bit_count()==(k+1)//2)
@cache
def canonical(k):
    return tuple(x for x in choices(k) if k%2 or x<(1<<(k-1)))
@cache
def action(k):
    a=[]
    for p in permutations(range(k)):
        a.append({x:sum(1<<p[i] for i in range(k) if x>>i&1) for x in choices(k)})
    return a
@cache
def Projected(k):
    out=[]
    for a in action(k):
        out.append({x:(a[x] if k%2 else min(a[x],((1<<k)-1)^a[x])) for x in canonical(k)})
    return out
def least(k,p):
    return all(p<=tuple(sorted(a[x] for x in p)) for a in Projected(k))

def partners(k,p):
    # Use independent permutations of columns at the second side to pin its first row.
    # The first side is consistent with the same row orientations.
    def extend(q):
        j=len(q)
        if j==len(p):
            yield q
            return
        if p[j]==p[j-1]:
            yield from extend(q+(q[-1],))
            return
        for w in choices(k):
            if all((w&y).bit_count()==(p[j]&x).bit_count() for x,y in zip(p,q)):
                yield from extend(q+(w,))
    for q in extend((choices(k)[0],)):
        if not (columns(k,p)&columns(k,q)):
            yield q

def columns(k,p):
    return {sum(((x>>i)&1)<<j for j,x in enumerate(p)) for i in range(k)}

def parts(s,k):
    distinct=partners_all=disjoint=0
    kept=[]
    for p in combinations_with_replacement(canonical(k),s):
        if not least(k,p): continue
        distinct+=1
        seen=set()
        for q in partners(k,p):
            disjoint+=1
            if q in seen: continue
            partners_all+=1
            kept.append((p,q))
            seen.update(tuple(a[x] for x in q) for a in action(k) if a[q[0]]==q[0])
    return dict(p_reps=distinct,disjoint=disjoint,retained=partners_all),kept
from math import perm, factorial
@cache
def products(m,row):
    ans=[]
    n=2*m
    for mask in range(1,1<<n):
        a=(mask&row).bit_count()
        ans.append(a*(mask.bit_count()-a))
    return ans
@cache
def factors(m,s):
    return [(-1)**x.bit_count()*(x.bit_count()**(2*(m-s))) for x in range(1,1<<(2*m))]

def matching(m,rows):
    s=len(rows); a=factors(m,s)
    for row in rows:
        assert row.bit_count()==m
        a=[x*y for x,y in zip(a,products(m,row))]
    t=sum(a)
    assert t%factorial(2*m-2*s)==0
    return t//factorial(2*m-2*s)

def common(p,q,k,m):
    n=2*m-2*k
    if not n:
        yield (0,)*len(p);return
    assert k==4
    # Normalize only the common columns. No row reorientation at this stage.
    def extend(r):
        if len(r)==len(p):
            yield r; return
        for x in choices(n):
            if len(r) and p[len(r)]==p[len(r)-1] and q[len(r)]==q[len(r)-1] and x<r[-1]:continue
            t=r+(x,)
            if all(t<=tuple(a[y] for y in t) for a in action(n)):
                yield from extend(t)
    yield from extend(())

def tr(w,k):
    return tuple(k-2*(a^b^c).bit_count() for a,b,c in combinations(w,3))

def calc(m,k,p,q,r):
    s=len(p)
    def f(a,b):
        rows=tuple(x+(y<<k)+(z<<(2*k)) for x,y,z in zip(a,b,r))
        return matching(m,rows)
    aa,ab,bb=f(p,p),f(p,q),f(q,q)
    df=aa+bb-2*ab
    e=sum((x-y)**2 for x,y in zip(tr(p,k),tr(q,k)))
    d=2*(m-s+1)*df+(m-2)*perm(m-3,s-3)**2*e
    return dict(m=m,s=s,k=k,p=p,q=q,r=r,counts=[aa,ab,bb],D2F=df,Delta_triple_norm=e,curvature_numerator=d)

def all_cases():
    for k in [4,5,6]:
        for s in range(4,7):
            a,kept=parts(s,k)
            for m in range(max(s,k),7):
                hist=Counter()
                example={}
                for p,q in kept:
                    for r in common(p,q,k,m):
                        z=calc(m,k,p,q,r)
                        v=z["curvature_numerator"]
                        hist[v]+=1
                        if not example or v<example["curvature_numerator"]:example=z
                yield dict(m=m,k=k,s=s,**a,checked=sum(hist.values()),minimum=example,distinct=len(hist),
                           negative=sum(h for v,h in hist.items() if v<0),zero=hist[0])
if __name__=='__main__':
    for row in all_cases():
        assert not row["negative"] and not row["zero"]
        print(json.dumps(row),flush=True)
