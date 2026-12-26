"""Finite census of two direct rule spaces. The only dependency is SymPy."""
from itertools import combinations
from collections import Counter
def span(A):
 S=[0]
 for a in A:S+=[x^a for x in S]
 return S
def worlds():
 high=[x for x in range(1024)if 5<=x.bit_count()<=8]
 for ia,a in enumerate(high):
  for b in high[ia+1:]:
   c=a^b
   if c<b or not 5<=c.bit_count()<=8:continue
   for d in high:
    if d<=b:continue
    if all((d^h)>d and 5<=(d^h).bit_count()<=8 for h in (a,b,c)):
     yield (a,b,d)
def edges(h,k):
 H=[i for i,a in enumerate(h)if a.bit_count()==5]
 K=[i for i,a in enumerate(k)if a.bit_count()==5]
 return [[(i,j)for i in I for j in J if (h[i]^k[j]).bit_count()<=4]for I,J in [(H,K),(range(1,8),range(1,8))]]
from itertools import permutations,product
def five(S):return tuple(sorted(x for x in S if x.bit_count()==5))
def perms(H):
 v=[sum(1<<j for j,a in enumerate(H) if a>>i&1) for i in range(10)]
 d={k:[i for i,t in enumerate(v)if t==k]for k in set(v)}
 for p in permutations(range(4)):
  T={a:sum(1<<p[i]for i in range(4)if a>>i&1)for a in d}
  if any(len(d.get(T[a],()))!=len(d[a])for a in d):continue
  for q in product(*(permutations(d[b])for b in T.values())):
   mapping=[0]*10
   for j,k in zip(d,q):
    for i,r in zip(d[j],k):mapping[i]=r
   yield tuple(sum(1<<mapping[i]for i in range(10)if a>>i&1)for a in range(1024))
def classes(h):
 P=list(perms(five(h)))
 done=set()
 for b in worlds():
  k=span(b);F=five(k)
  if len(F)!=4 or F in done:continue
  orbit={tuple(sorted(p[a]for a in F))for p in P};done.update(orbit)
  if len(set(h)&set(k))==1:yield b,len(orbit)
 assert len(done)==28350
def comps(h,k):
 seen=set()
 for c in range(1024):
  if c in seen:continue
  G=[{i}for i in range(16)]
  for i,a in enumerate(h):
   for j,b in enumerate(k,8):
    w=c^a^b;seen.add(w)
    if w.bit_count()<=4:
     U=G[i]|G[j]
     for l in U:G[l]=U
  if len(G[0])==16:continue
  yield c,sorted(set(tuple(sorted(z))for z in G))
def trac(h,k,c,g):
 z=Counter()
 for i,a in enumerate(h):
  for j,b in enumerate(k):
   if (i in g)!=((j+8)in g):z[(a^b^c).bit_count()]+=1
 return z

from sympy import Matrix
from fractions import Fraction as Q
from math import gcd, lcm
import json, sys
BASE=(937,818,964)
if not __debug__: raise RuntimeError("Enable assertions")
def sign(a,b): return 1-2*((a&b).bit_count()%2)
def label(h,x): return sum(((x&h[1<<i]).bit_count()%2)<<i for i in range(3))
def allowed(h,k):
    e=edges(h,k)[0]
    return [(s,t) for s,t in product(range(8),repeat=2)
            if all(sign(i,s)+sign(j,t)>=0 for i,j in e)]
def row(i,j,pool):return [sign(i,s)*sign(j,t) for s,t in pool]
def blocks(h,k):
    seen=set()
    for c in range(1024):
        if c in seen:continue
        data=[(c^a^b,i,j)for i,a in enumerate(h)for j,b in enumerate(k)]
        seen.update(v for v,i,j in data)
        yield c,data
def block(h,k,c,data,pool):
    A=[row(i,j,pool) for v,i,j in data if v.bit_count()<=4 or
       (c==0 and v.bit_count()==5 and i*j==0)]
    assert A
    return Matrix(A).nullspace()
def tests(h,k):
    """Sharp extra individual character means. Off-axis cells allow
    nonnegative increments only. Observations are exact signed means."""
    pool=allowed(h,k)
    gc=list(comps(h,k))
    dim=sum(len(g)-1 for c,g in gc)
    external=[(c,g) for c,g in gc if c]
    data=next(blocks(h,k))[1]
    T=block(h,k,0,data,pool)
    d=len(T)
    assert d<=2 and dim in (1,2) and len(external)<=1
    rec=dict(face=dim, cells=len(pool),null=d,graphs=[[c,list(map(len,g))] for c,g in gc])
    if d:
        F=Matrix.hstack(*T)
        I=[i for i,(s,t) in enumerate(pool) if s*t]
        def mixed(a):return bool(I and min(a[i] for i in I)<0<max(a[i] for i in I))
        if d==2: assert len(I)==2 and F[I,:].det()!=0
        if d==2 or not mixed(T[0]):
            assert not external
            reads=[]
            for a,i,j in sorted(data,key=lambda z:(z[0].bit_count(),z[0])):
                v=Matrix([row(i,j,pool)])*F
                if not any(v):continue
                assert a.bit_count()>=5
                if d==2: assert not mixed(F*v.nullspace()[0])
                reads.append((a,v))
            a,v=reads[0]
            use=[a]
            if d==2:use.append(next(b for b,u in reads if v.col_join(u).rank()==2))
            assert max(a.bit_count() for a in use)<=6
            r5=Matrix([list(v) for a,v in reads if a.bit_count()==5]).rank()
            assert (r5<d)==any(a.bit_count()==6 for a in use)
            return dict(rec,reads=use,kind='cells')
    if external:
        c,g=external[0]
        assert len(g)==2
        a=min(c^a^b for i,a in enumerate(h) for j,b in enumerate(k)
              if (i in g[0])!=((j+8) in g[0]) and (c^a^b).bit_count()==5)
        return dict(rec,reads=[a],kind='external')
    return dict(rec,reads=[],kind='none')
def primitive(v):
    z=lcm(*(int(q.denominator) for q in v))
    a=[int(q*z) for q in v]
    k=gcd(*a)
    return tuple(b//k for b in a)

def rays(rows):
    """Intersect a simplicial cone with successive closed half-spaces.
    All coordinates and all adjacency tests are exact."""
    W=Matrix(sorted(rows))
    ids=W.T.rref()[1]
    d=W.cols
    assert len(ids)==d
    R=sorted(primitive(u)for u in W[list(ids),:].inv().columnspace())
    done=set(ids)
    dot=lambda i,u: sum(a*b for a,b in zip(A[i],u))
    A=sorted(rows)
    tight={u:sum(1<<i for i in ids if dot(i,u)==0) for u in R}
    while len(done)<len(rows):
        def costs(i):
            vals=[dot(i,u) for u in R]
            p=sum(v>0 for v in vals); n=sum(v<0 for v in vals)
            return (p*n,-n,i)
        _,_,idx=min(costs(i) for i in range(len(rows)) if i not in done)
        done.add(idx)
        v={u:dot(idx,u)for u in R}
        add={}
        for p in [u for u in R if v[u]>0]:
            for n in [u for u in R if v[u]<0]:
                common=tight[p]&tight[n]
                if any(common & tight[q]==common for q in R if q!=p and q!=n):continue
                a=primitive([v[p]*y-v[n]*x for x,y in zip(p,n)])
                add[a]=common|(1<<idx)
        tight={u:(tight[u]|(1<<idx if v[u]==0 else 0)) for u in R if v[u]>=0}
        tight.update(add)
        R=sorted(tight)
    for u in R:
        assert all(dot(i,u)>=0 for i in range(len(rows)))
        assert Matrix([a for i,a in enumerate(A) if dot(i,u)==0]).rank()==d-1
    return R
def energy(h,k):
    """Cone with means (a,a,a,a,b,b,b,b) and mass a+b.
    Each row for an allowed word is its mass multiplied by 128."""
    pool=allowed(h,k)
    modes=[]; out=[]
    for c,data in blocks(h,k):
        T=block(h,k,c,data,pool)
        if not T:continue
        start=2+len(modes)
        modes.extend((c,primitive(u))for u in T)
        for a,i,j in data:
            if a.bit_count()!=5:continue
            z=tuple(sum(b*r for b,r in zip(row(i,j,pool),u))for _,u in modes[start-2:])
            if any(z):out.append((start,z))
    constraints={(1,0)+(0,)*len(modes),(0,1)+(0,)*len(modes)}
    for x in range(1024):
        s,t=label(h,x),label(k,x)
        if (s,t) not in pool:continue
        i=pool.index((s,t))
        w=(int(s==0),int(t==0))+tuple(8*sign(c,x)*u[i]for c,u in modes)
        if any(w): constraints.add(primitive(w))
    R=rays(constraints)
    stats=Counter()
    for a,b,*w in R:
        v=(a,b,*w)
        D=sum(sum(j*z for j,z in zip(v[i:],r))**2 for i,r in out)
        if a*b==0:
            assert D==0 and not any(w)
            continue
        stats[str(Q(a,a+b)),str(Q(D,a*b))]+=1
    assert len(R)==sum(stats.values())+2
    return dict(vertices=len(R),variables=len(modes)+2,
                maxratio=str(max((Q(q)for t,q in stats),default=0)),
                interior=[[t,q,l]for (t,q),l in sorted(stats.items())])
if __name__=='__main__':
    h=span(BASE)
    assert len(set(perms(five(h))))==128
    stats=Counter();C=Counter();count=0
    for B,s in classes(h):
        k=span(B); d=tests(h,k)
        if d['reads']:
            a=energy(h,k)
            print(B,s,a,file=sys.stderr,flush=True)
            d.update(a)
        else:d.update(vertices=2,maxratio='0')
        print(json.dumps(dict(basis=B,orbit=s,**d),separators=(',',':')))
        stats[d['face'],d['kind'],tuple(x.bit_count()for x in d['reads']),d['maxratio']]+=s
        C[len(d['reads'])]+=s
        count+=1
    assert count==285 and C=={0:24448,1:976,2:128}
    assert sum(s for (d,u,k,t),s in stats.items() if d==1)==25152
    assert sum(s for (d,u,k,t),s in stats.items() if 6 in k)==320
    assert max(Q(t) for d,u,k,t in stats)==8
    print(count,C,stats,file=sys.stderr)

