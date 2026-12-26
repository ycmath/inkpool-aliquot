"""Integer verifier for the robust projection. No LP solver or external data.
Run in the directory containing checks. Uses stdlib only."""
import lzma
from itertools import combinations, permutations, product
from fractions import Fraction as Q
import json,sys
if not __debug__:raise RuntimeError("Run without -O")

def span(B):
    a=[0]
    for b in B:a.extend([x^b for x in a])
    return a
def fives(g):return tuple(sorted(x for x in g if x.bit_count()==5))
def all_families():
    # Edge sizes 1,1,2,2,2,2 in K4 with opposite singletons.
    edges=((0,1),(2,3),(0,2),(0,3),(1,2),(1,3))
    def visit(j,left,rows):
        if j==6:
            yield tuple(sorted(rows));return
        for take in combinations(left,1 if j<2 else 2):
            mask=sum(1<<i for i in take)
            yield from visit(j+1,[i for i in left if i not in take],
                  [w^(mask if a in edges[j] else 0) for a,w in enumerate(rows)])
    return set(visit(0,list(range(10)),[0]*4))
def stabilizer(f):
    D={}
    for i in range(10):
        e=tuple(j for j,w in enumerate(f) if w>>i&1)
        D.setdefault(e,[]).append(i)
    for p in permutations(range(4)):
        m={e:tuple(sorted(p[i] for i in e)) for e in D}
        if any(len(D[e])!=len(D[m[e]])for e in D):continue
        for loc in product(*(permutations(D[m[e]])for e in D)):
            w={a:b for e,l in zip(D,loc) for a,b in zip(D[e],l)}
            yield tuple(sum(1<<w[i]for i in range(10)if x>>i&1)for x in range(1024))
def fwht(A):
    v=A[:];h=1
    while h<len(v):
        for j in range(0,len(v),2*h):
            for k in range(j,j+h):v[k],v[k+h]=v[k]+v[k+h],v[k]-v[k+h]
        h*=2
    return v
def verify(B,J,R):
    assert 0<=J<1024 and J.bit_count()==7 and len(R)==4
    k=span(B);f,g=fives(h),fives(k)
    assert len(g)==4 and min(v.bit_count()for v in k[1:])>=5
    assert any(all((x^y).bit_count()<=4 for x,y in zip(f,p)) for p in permutations(g))
    S=[a^b for a in h for b in k]
    assert len(set(S))==64
    low=lambda q:[i for i,v in enumerate(S)if 0<(q^v).bit_count()<=4]
    I=low(0)
    targets=[q for q in range(1024)if not q&~J and q.bit_count()>=5]
    assert len(targets)==29
    result=[]
    for (a,b),items in zip(product(range(2),repeat=2),R):
        raw=[0]*64;raw[0]=4
        for m,t in [(f,a),(g,b)]:
            for i,x in enumerate(m):raw[S.index(x)]=1 if i==0 and t else -1
        if a*b:
            items=[items];qs=[None]
        else:qs=targets
        assert len(qs)==len(items)
        C=[]
        for q,(d,c,sparse) in zip(qs,items):
            assert type(c)==type(d)==int and d>0 and 0<=c<=2*d
            U=[c*y for y in raw];V=[0]*64
            T=[]if q is None else low(q)
            for i,v in sparse:
                assert type(i)==type(v)==int and 0<=i<len(I)+len(T)
                if i<len(I):U[I[i]]+=v
                else:V[T[i-len(I)]]+=v
            assert all(u>=abs(d-v)for u,v in zip(fwht(U),fwht(V)))
            C.append(Q(c,d))
        if a*b:assert 0<C[0]<=2
        else:
            assert sum(c*c for c in C)<=32 and sum(C)<=31
            result.append((sum(c*c for c in C),sum(C)))
    return result
if __name__=='__main__':
    h=span((937,818,964))
    allf=all_families(); assert len(allf)==28350
    keep={g for g in allf if set(h)&set(span(g[:3]))=={0}}
    assert len(keep)==25552
    stab=list(stabilizer(fives(h)));assert len(set(stab))==128
    assert all(tuple(sorted(p[x]for x in fives(h)))==fives(h) for p in stab)
    done=0;stats=[]
    for B,J,R in map(json.loads,(open(sys.argv[1]) if len(sys.argv)>1 else lzma.open('checks/projection.jsonl.xz','rt'))):
        k=span(B);G={tuple(sorted(p[x]for x in fives(k)))for p in stab}
        assert G<=keep
        keep-=G
        stats+=verify(B,J,R);done+=1
    assert not keep and done==285
    print('28350 families, 25552 direct partners, 285 orbits')
    print('one common 7-set per representative, 3 signed cases x 29 tests and 1 exclusion per orbit')
    print('64 pointwise inequalities per test, total',64*done*88)
    print('max sum C^2',max(x for x,y in stats),'max sum C',max(y for x,y in stats))
    print('uniform bounds 32, 31, exclusion gap >= 1/2')
    print('collision inequality: 4+128*eps^2-(1-31*eps)*eps/4 = 4-eps*(1-543*eps)/4')
    assert Q(1-543*Q(1,1024),4)>Q(1,9)

