"""Exact object inference from named reply sets and two independent orders.

Reads the varying-column projection in cases.json.
Only optional pair names and the SET of possible binary replies enter discover().
Coordinate values, endpoint labels and row names are absent from duality tests.
No randomness. CPython 3.10+ with assertions enabled.
"""
from itertools import combinations, product
from collections import Counter
from math import factorial, prod

if not __debug__:
    raise RuntimeError("enable assertions")


def edge(x,y):
    return (min(x,y),max(x,y))


def relabel(t,f):
    return frozenset(edge(t.get(a,a),t.get(b,b)) for a,b in f)


def classes(V,F):
    def allowed(x,y):
        return all(relabel({x:y,y:x},f) in F for f in F)
    B=sorted(set(tuple(y for y in V if allowed(x,y)) for x in V))
    assert sorted(x for b in B for x in b)==V
    return B


def matchings(S,E):
    if not S:
        yield frozenset()
        return
    x=min(S)
    for y in sorted(S-{x}):
        if (x,y) in E:
            for f in matchings(S-{x,y},E):
                yield f|{(x,y)}


def components(V,E):
    parts={x:{x} for x in V}
    for x,y in sorted(E):
        block=parts[x]|parts[y]
        for z in block:
            parts[z]=block
    return sorted({tuple(sorted(t)) for t in parts.values()})


def volume(B,q):
    t=prod(factorial(len(b)) for b in B)
    d=prod(factorial(m)*(2**m if i==j else 1)
           for (i,j),m in Counter(q).items())
    assert t%d==0
    return t//d


def connectivity(F,d):
    vertices=sorted(F,key=lambda x:tuple(sorted(x)) if type(x)!=int else x)
    group=[{i} for i in range(len(vertices))]
    if len(group)==1:
        return 0
    for cost,i,j in sorted((d(vertices[i],vertices[j]),i,j)
                           for i,j in combinations(range(len(vertices)),2)):
        J=group[i]|group[j]
        if len(J)==len(vertices):
            return cost
        for h in J:
            group[h]=J
    raise AssertionError


def absent_order(M,F):
    # Smallest forbidden subset of this absent matching.
    for d in range(1,len(M)+1):
        for s in combinations(sorted(M),d):
            if not any(set(s)<=f for f in F):
                return d
    raise AssertionError


def discover(Q,A):
    J=[j for j,a in enumerate(zip(*A)) if len(set(a))>1]
    F={frozenset(Q[j] for j in J if a[j]) for a in A}
    E=set().union(*F)
    V=sorted({x for e in E for x in e})
    assert len(F)==len(A)
    assert all(sorted(x for e in f for x in e)==V for f in F)
    B=classes(V,F)
    index={x:k for k,b in enumerate(B) for x in b}
    def quota(f):
        return tuple(sorted(edge(index[x],index[y]) for x,y in f))
    counts=Counter(map(quota,F))
    assert all(counts[q]==volume(B,q) for q in counts)
    omega=set(matchings(set(V),E))
    assert {m for m in omega if quota(m) in counts}==F
    law=max((absent_order(m,F) for m in omega-F),default=0)
    def distance(f,g):
        return len(f)-len(components(V,f|g))
    dynamic=connectivity(F,distance)
    # Independently generate actual global operations. No relabelling assumption
    # about individual input outcomes, just preservation of the whole family.
    reachable={min(F,key=lambda f:tuple(sorted(f)))}
    trans=[{x:y,y:x} for x,y in combinations(V,2)]
    for order in range(1,dynamic+1):
        ops=[]
        for t in product(trans,repeat=order):
            p={x:x for x in V}
            for h in t:
                p={x:h.get(y,y) for x,y in p.items()}
            if all(relabel(p,f) in F for f in F):
                ops.append(p)
        while True:
            new=reachable|{relabel(p,f) for p in ops for f in reachable}
            if new==reachable:
                break
            reachable=new
        assert (reachable==F)==(order==dynamic)
    assert reachable==F
    if len(counts)>1:
        comp=components(V,E)
        assert len(comp)==2 and all(len(block)==4 for block in comp)
        assert len(omega)==4 and len(F)==2 and len(E)==8
        assert len(set.intersection(*(set(f) for f in F)))==0
    return len(F),len(omega),B,len(counts),dynamic,law


def audit_data():
    import json
    from pathlib import Path
    cases=json.loads(Path(__file__).with_name('cases.json').read_text())
    const=[]
    checks={}
    print('id observed supported blocks quota-count move-order law-order')
    for i in range(28):
        Q=list(map(tuple,cases[i]['questions']))
        A=[tuple(c=='1' for c in s) for s in cases[i]['replies']]
        f,g,B,h,d,k=discover(Q,A)
        if f==1:
            const.append(i)
            assert (g,B,h,d,k)==(1,[],1,0,0)
        else:
            print(i,f,g,B,h,d,k)
            checks[i]=(f,g,tuple(sorted(map(len,B))),h,d,k)
    print('constant',const)
    a=(4,4,(2,)*4,1,1,0)
    b=(2,4,(1,)*8,2,2,2)
    assert checks=={0:(36,36,(3,)*4,1,1,0),1:(12,12,(2,2,3,3),1,1,0),
                    2:a,3:(8,8,(1,1,2,2,2,2),1,1,0),11:b,12:a,13:b,14:a,
                    27:(16,24,(2,)*4,1,1,2)}


def allspaces(n):
    # Extend a subspace of n-1 by no new vector or exactly one coset.
    if n==0:
        yield frozenset({0})
        return
    for L in allspaces(n-1):
        yield L
        unused=set(range(1<<(n-1)))
        while unused:
            t=min(unused)
            A={x^t for x in L}
            unused-=A
            yield L|frozenset(y|(1<<(n-1)) for y in A)


def order(S):
    span={0}
    for x in sorted(S,key=lambda x:(x.bit_count(),x)):
        if x not in span:
            span|={y^x for y in span}
            if len(span)==len(S):
                return x.bit_count()
    return 0


def local(n,S):
    # Strongest allowed local predicates, computed directly by projection.
    U=set(range(1<<n))-S
    if not U:
        return 0
    for mask in sorted(range(1<<n),key=int.bit_count):
        good={x&mask for x in S}
        U={x for x in U if (x&mask) in good}
        if not U:
            return mask.bit_count()
    raise AssertionError


def check(n,S,deep=True):
    D={x for x in range(1<<n) if all((x&y).bit_count()%2==0 for y in S)}
    assert len(S)*len(D)==1<<n
    r=len(S).bit_length()-1
    t,k=order(S),order(D)
    assert t<=n-r+1 and k<=r+1
    if deep:
        assert connectivity(S,lambda x,y:(x^y).bit_count())==t
        assert local(n,S)==k
    return t,k


def duality():
    for n in range(1,7):
        spaces=set(allspaces(n))
        assert len(spaces)==(2,5,16,67,374,2825)[n-1]
        orders={S:check(n,S) for S in spaces}
        results=Counter(orders.values())
        equality=set()
        for r in range(1,n):
            for J in combinations(range(n),r):
                mask=sum(1<<j for j in J)
                equality.add(frozenset(x | ((x.bit_count()%2)*mask)
                                       for x in range(1<<n) if not x&mask))
        assert equality=={S for S,v in orders.items() if sum(v)==n+2}
        print('all binary subspaces',n,len(spaces),'max total',
              max(t+k for t,k in results),'equal',len(equality))
    for r,s in product(range(1,6),repeat=2):
        C={x<<r | (x.bit_count()%2)*((1<<r)-1) for x in range(1<<s)}
        assert check(r+s,C)==(r+1,s+1)
    print('connected equality examples r,s=1..5',25)
    for n in (3,4):
        best=0
        for mask in range(1,1<<(1<<n)):
            S={x for x in range(1<<n) if mask>>x&1}
            val=local(n,S)+connectivity(S,lambda x,y:(x^y).bit_count())
            if n>=4 and val==2*n-1:
                A={1<<i for i in range(n)}|{(1<<n)-1}
                assert any({x^a for x in A}==S for a in range(1<<n))
            best=max(best,val)
        assert best==2*n-1
        print('all nonempty families',n,(1<<(1<<n))-1,'max total',best)
    for n in range(3,10):
        A={1<<i for i in range(n)}|{(1<<n)-1}
        assert local(n,A)==n
        assert connectivity(A,lambda x,y:(x^y).bit_count())==n-1
    print('nonlinear equality examples n=3..9 verified')


if __name__=='__main__':
    audit_data()
    duality()
    print('PASS')
