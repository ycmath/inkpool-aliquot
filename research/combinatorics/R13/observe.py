"""Exact projection selector and regression examples. Standard library only.
Input to select is a mapping or list of signed order-five moments indexed by masks.
Promise: underlying law is uniform through four coordinates."""
import lzma
from verify_projection import all_families, span, fives, permutations, stabilizer, fwht, Q, json
from collections import Counter
from pathlib import Path
from functools import cache
if not __debug__:raise RuntimeError("Enable assertions")
H=span((937,818,964))

def dot(a,x):return (a&x).bit_count()%2
def label(h,x):return sum(dot(h[1<<j],x)<<j for j in range(3))
def move(f,g):
    def cols(f):
        D={}
        for i in range(10):
            e=tuple(j for j,x in enumerate(f)if x>>i&1)
            D.setdefault(e,[]).append(i)
        return D
    A,B=cols(f),cols(g)
    for p in permutations(range(4)):
        m={e:tuple(sorted(p[i]for i in e))for e in A}
        if all(len(A[e])==len(B[m[e]])for e in A):
            r={i:j for e in A for i,j in zip(A[e],B[m[e]])}
            return lambda a:sum(1<<r[i]for i in range(10)if a>>i&1)
    raise ValueError('invalid K4 family')
@cache
def tables():
    S=list(stabilizer(fives(H)));D={}
    p=Path(__file__).resolve().parent/'checks'/'projection.jsonl'
    for B,J,_ in map(json.loads,lzma.open(str(p)+'.xz','rt')):
        k=fives(span(B))
        for s in S:
            F=tuple(sorted(s[a]for a in k))
            D[F]=s[J]
    assert len(D)==25552
    return D
def panel(f,g):
    t=move(f,fives(H))
    k=tuple(sorted(t(x)for x in g))
    J=tables()[k]
    return sum(1<<i for i in range(10)if t(1<<i)&J)
@cache
def families():return sorted(all_families())
def select(mom):
    """A first qualifying direct pair, or None. Failure is inconclusive."""
    def score(f):return sum(abs(mom[a]) for a in f)
    order=sorted(((score(f),f)for f in families()),reverse=True)
    threshold=4-Q(1,1024)
    for i,(a,f) in enumerate(order):
        if 2*a<threshold:break
        U=set(span(f[:3]))
        for j in range(i+1,len(order)):
            b,g=order[j]
            if a+b<threshold:break
            if U&set(span(g[:3]))=={0}:
                return f,g,panel(f,g),4-a-b
    return None
def moments(law):
    assert len(law)==1024 and min(law)>=0 and sum(law)==1
    v=fwht(law)
    assert not any(b for a,b in enumerate(v) if 0<a.bit_count()<=4)
    return v
def V(v):return sum(b*b for a,b in enumerate(v) if a.bit_count()==5)
def cell(h,k,x):return label(h,x),label(k,x)
def mix(h,k,t=Q(1,2)):
    return [(t*(s==0)+(1-t)*(u==0))/128 for s,u in (cell(h,k,x)for x in range(1024))]
def test():
    h=H;k=span((31,229,866));law=mix(h,k)
    v=moments(law)
    A=fives(h)+fives(k)
    F=[a for a in range(1024)if a.bit_count()==5]
    assert set(A)=={a for a in F if v[a]}
    from itertools import combinations
    assert len([1 for a,b,c,d in combinations(A,4)if not a^b^c^d])==2
    assert not any(all(v[r^j]==0 for j in range(1024)if 0<j.bit_count()<=4)for r in range(1,1024))
    w=[int(label(h,x)==0)+int(label(k,x)!=0) for x in range(1024)]
    assert V(v)==2 and all(V(moments([m*(y if i else 2-y)for m,y in zip(law,w)]))==4 for i in range(2))
    assert sum(m*(y-1)**2 for m,y in zip(law,w))==Q(7,8)
    print('binary report',V(v),'to 4, predictability 7/8, no safe nonzero parity')
    k=span((31,227,839));law=mix(h,k);v=moments(law)
    delta={(0,3):-1,(6,0):-1,(1,4):1,(7,7):1}
    u=moments([p+Q(delta.get(cell(h,k,x),0),256)for x,p in enumerate(law)])
    diff=Counter(a.bit_count()for a in range(1024)if v[a]!=u[a])
    assert diff=={6:12,8:4} and v[839]==Q(1,2) and u[839]==Q(1,4) and 31^856==839
    print('same 252 means, two original probes multiplied',v[839],u[839])
    k=span((31,237,841));law=mix(h,k);v=moments(law)
    u=v[:]
    for i,a in enumerate(h):
        for j,b in enumerate(k):u[3^a^b]+=Q(int(i in (0,3,5,6))-int(j<4),8)
    other=[t/1024 for t in fwht(u)]
    assert moments(other)==u and V(u)==Q(17,8)
    def hist(law):
        c=Counter()
        for x,m in enumerate(law):c[cell(h,k,x)]+=m
        return c
    assert hist(law)==hist(other) and u[803]!=v[803]
    print('same joint law, energies',V(v),V(u))
    k=span((31,425,710))
    D={(0,3):(1,-1),(0,7):(-1,0),(1,0):(-1,1),(1,4):(1,0),(6,0):(0,-1),(7,3):(0,1)}
    T=[tuple(sum((1-2*dot(i,s))*(1-2*dot(j,t))*y[u]for (s,t),y in D.items())for u in range(2))for i in range(8)for j in range(8)]
    vals={a^b:T[8*i+j]for i,a in enumerate(h)for j,b in enumerate(k)}
    assert all(w in {(0,0),(4,0),(-4,0),(0,4),(0,-4),(4,-4),(-4,4)} for w in T)
    assert vals[729]==(-4,0) and vals[937]==(0,-4) and vals[217]==(4,-4)
    print('two extra probes necessary, 217 and 729 suffice')
    k=span((47,343,709))
    W=[Q(int((t==0 and s!=6) or (s,t)==(0,5)),128)for s,t in (cell(h,k,x)for x in range(1024))]
    v=moments(W)
    assert V(v)==4 and all(v[i]==Q(1,4)for i in fives(h))and all(v[i]==Q(3,4)for i in fives(k))
    assert max(abs(v[j])for j in F)==Q(3,4)
    assert Counter(abs(v[j]) for j in F if v[j])=={Q(3,4):4,Q(1,4):28}
    assert all(not v[q] for q in range(1,1024) if not q&~439)
    assert V(moments(mix(h,k,Q(1,4))))==Q(5,2)
    print('non-mixture equality, fixed masks',[i for i,b in enumerate(v)if i and abs(b)==1])
    for t in (Q(0),Q(1,4096),Q(1,2048)):
        a=moments([(1-t)*p+t/1024 for p in W]);r=select(a)
        if t>Q(1,4096):assert r is None;print('outside local range, no decision');continue
        f,g,J,e=r
        assert e==4*t
        assert all(abs(a[j])<=2*e for j in F if not j&~J)
        assert V(a)<=4-e*(1-543*e)/4
        print('selected',f,g,'J',J,'gap',e,'V5',V(a))
if __name__=='__main__':test()

