"""A controller for homogeneous sign products. Only the one-bit callback sees hidden targets."""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from itertools import permutations
from functools import lru_cache
import json

def span(B):
    g=[0]
    for b in B:g.extend([x^b for x in g])
    return tuple(sorted(g))
def lift(x,n):return x|((x.bit_count()&1)<<n)
def syndrome(x,B):return sum(((a&x).bit_count()&1)<<j for j,a in enumerate(B))
def identify(n,changed):
    """Infer a basis, given stable exact tests for any product change. Stop at rank four."""
    if n not in (9,10):raise ValueError('certified for n=9 or 10')
    reps=[0];masks=[];tests=[]
    for i in range(n):
        t=1<<i
        for s,x in enumerate(reps):
            reply=bool(changed(x^t));tests.append((x^t,reply))
            if not reply:break
        else:
            s=len(reps)
            reps.extend([x^t for x in reps])
            masks.append(0)
            if len(masks)==4:raise ValueError('rank 4 precludes four-wise uniformity')
        for j in range(len(masks)):
            if s>>j&1:masks[j]|=t
    if any(a.bit_count()<=4 for a in span(masks)[1:]):raise ValueError('fixed short product')
    return tuple(masks),tests
def key(n,B):return n,tuple(sorted(lift(a,n).bit_count() for a in span(B)[1:]))
def groups(n,B):
    H=span([lift(h,n)for h in B])
    cols=[tuple((h>>j)&1 for h in H[1:])for j in range(n+1)]
    return [sum((c==label)<<i for i,c in enumerate(cols)) for label in sorted(set(cols))]
def orbit(x,blocks):
    a=tuple((x&b).bit_count()for b in blocks)
    return min(a,tuple(b.bit_count()-v for b,v in zip(blocks,a)))
@lru_cache(None)
def records():
    rows=[json.loads(s)for s in Path(__file__).with_name('joint.jsonl').read_text().splitlines()]
    return {(*key(t['n'],t['B']),t['kind']):t for t in rows}
def expand(row):
    n=row['n'];blocks=groups(n,row['B']);data={tuple(a[:-1]):F(a[-1]) for a in row['K']}
    assert len(data)==len(row['K']) and all(v>0 for v in data.values())
    labels=[orbit(x,blocks)for x in range(1<<n)]
    count=Counter(labels)
    assert set(data)<=set(count) and labels[0] not in data
    return tuple(data.get(a,F(0))/count[a] if x else F(1)for x,a in enumerate(labels))

def align(n,src,target):
    """Return permutation old_slot -> observed_slot including the extra reference."""
    A=[lift(t,n)for t in src];H=span([lift(t,n)for t in target])
    def table(B):
        d={}
        for j in range(n+1):d.setdefault(syndrome(1<<j,B),[]).append(j)
        return d
    base=table(A)
    for B in permutations(H[1:],len(A)):
        if any(u.bit_count()!=v.bit_count() for u,v in zip(A,B)):continue
        d=table(B)
        if not all(len(d.get(k,()))==len(v) for k,v in base.items()):continue
        p=[0]*(n+1)
        for k in base:
            for u,v in zip(base[k],d[k]):p[u]=v
        return tuple(p)
    raise ValueError('invalid profile')
def move(z,p):return sum(1<<j for i,j in enumerate(p) if z>>i&1)
def shift(z,p):
    n=len(p)-1;x=move(z,p)
    return (x^((1<<(n+1))-1)) if x>>n else x
def plan(n,changed,kind='max'):
    B,log=identify(n,changed)
    if not B:return B,log,tuple([F(1)]+[F(0)]*((1<<n)-1))
    r=records()[(*key(n,B),kind)]
    p=align(n,r['B'],B)
    K=[F(0)]*(1<<n)
    for z,v in enumerate(expand(r)):K[shift(z,p)]=v
    return B,log,tuple(K)
def fwht(a):
    v=list(a);step=1
    while step<len(v):
        for i in range(0,len(v),2*step):
            for j in range(i,i+step):
                x,y=v[j],v[j+step];v[j]=x+y;v[j+step]=x-y
        step*=2
    return v
def apply(weights,B,K):
    """Return normalized probability vector and raw total / input total."""
    if len(weights)!=len(K) or min(weights)<0 or sum(weights)<=0:raise ValueError('weights')
    W=fwht(weights)
    if any(a for i,a in enumerate(W) if 0<i.bit_count()<=4):raise ValueError('low moments')
    v=fwht([a*b for a,b in zip(W,fwht(K))])
    accepted=[a if not syndrome(x,B) else 0 for x,a in enumerate(v)]
    total=sum(accepted)
    if not total:raise ValueError('empty output')
    return [F(a,total) for a in accepted],F(total,len(K)*sum(weights))
if __name__=='__main__':
    hidden=(937,818,964)
    B,queries,K=plan(10,lambda z:bool(syndrome(z,hidden)))
    out,cost=apply([1]*1024,B,K)
    print('observations',len(queries),'inferred basis',B,'support',sum(v>0 for v in out),'cost',cost)
