"""Enumerate every strict comparator cell, solve the count-only width problem
and its response-error margin, then test the identity obstruction.
Requires blind.py. Prices are C increments, not absolute costs.
"""
from blind import (F,H,Z,K,Counter,answer,combinations,instances,matrix,
                   response,rotate,cache,product)

if not __debug__:
    raise RuntimeError('enable assertions')


def all_histograms():
    cases,opposite=instances()
    observations=[]
    for R,m in cases:
        for Q in opposite:
            V=matrix(R+Q)
            c=Counter(V[x][y]for x,y in combinations(Z,2))
            assert sum(c.values())==496 and c[0,0]==48
            observations.append((answer(R)[0],c))
    return observations


def peak_margin(l,h,left,right):
    a=right[0]-left[0]
    b=right[1]-left[1]
    tests=[l,h]
    if b>0 and l<=F(a,2*b)<=h:
        tests.append(F(a,2*b))
    return max((t*(a-t*b)/8,t)for t in tests)


def select():
    data=all_histograms()
    types=sorted({k for w,c in data for k in c})
    events=sorted({F(0),F(1)}|{F(a-b,g-h) for (a,g),(b,h) in combinations(types,2)
                               if g!=h and 0<F(a-b,g-h)<1})
    assert len(types)==34
    print('number of response polynomials',len(types),'breakpoints',*[str(t)for t in events])
    all_cuts=set()
    good={}
    for l,h in zip(events,events[1:]):
        t=(l+h)/2
        v=sorted(types,key=lambda d:d[0]-t*d[1])
        cnt=[0]*len(data)
        for j,(a,b) in enumerate(zip(v,v[1:]),1):
            mask=frozenset(v[:j])
            all_cuts.add(mask)
            bags={2:set(),4:set()}
            for i,(width,c) in enumerate(data):
                cnt[i]+=c[a]
                bags[width].add(cnt[i])
            if bags[2]&bags[4]:
                continue
            margin,probe=peak_margin(l,h,a,b)
            limit=probe*((a[0]+b[0])-probe*(a[1]+b[1]))/8
            rec=(margin,probe,limit,sorted(bags[2]),sorted(bags[4]))
            good[mask]=max(rec,good.get(mask,rec))
    assert len(all_cuts)==82 and len(good)==2
    table={len(mask):out for mask,out in good.items()}
    assert table[10][:3]==(F(1,16),F(1,2),F(17,16))
    assert table[8][:3]==(F(9,64),F(3,4),F(39,64))
    print('distinct nontrivial comparators',len(all_cuts),'count-separating',len(good))
    for n,res in sorted(table.items()):
        print('number of accepted types',n,'maximum uniform response margin, time, threshold',
              *res[:3],'counts for widths 2 and 4',*res[3:])
    return good


def obstruction(good):
    R=((0,1,2,4),(3,5,6,7),(8,9,10,12),(11,13,14,15))
    Q=instances()[1][0]
    f=list(Z)
    for x,y,z in ((3,5,6),(11,13,14)):
        f[x],f[y],f[z]=y,z,x
    w,e,opts=answer(R)
    assert w==2 and e==F(1,2)
    V=matrix(R+Q)
    A=[set()for i in range(3)]
    for x,y in opts:
        for i in range(3):
            A[i].add(tuple(sorted((x,y))))
            x,y=f[x],f[y]
    assert len(set.union(*A))==3*len(A[0])
    assert all(V[x][y]==(12,18) for x,y in A[0])
    for mask in good:
        if len(mask)==10:
            assert all((V[x][y]in mask)==(V[f[x]][f[y]]in mask)for x,y in combinations(Z,2))
        else:
            M=((0,1,3,4),(2,6,7,10),(5,8,9,13),(11,12,14,15))
            U=matrix(M+Q)
            assert answer(M)[0]==4 and len(answer(M)[2])==1
            assert all((U[x][y]in mask)==(U[x][y]==(0,0))for x,y in combinations(Z,2))
            print('8-type observation on A contains only within-row pairs')
    print('three indistinguishable labelled instances with disjoint best swaps')
    for z in A:
        print(sorted(z))
    # A single added global comparator on active pairs cannot determine the Gram.
    # The first symmetry affects the low pair types alone, the second the high.
    S=matrix(R)
    for pairs,types in [([(1,2),(9,10)],{(12,10),(12,18)}),
                        ([(1,2),(5,6)],{(20,10),(20,18)})]:
        p=list(H)
        for x,y in pairs:
            p[x],p[y]=y,x
        assert any(K[x^y]!=K[p[x]^p[y]]for x,y in combinations(H,2))
        diffs={S[x][y]for x,y in combinations(H,2)if S[x][y]!=S[p[x]][p[y]]}
        assert diffs==types
        print('within-block transpositions',pairs,'alter exactly types',sorted(diffs))


if __name__=='__main__':
    obstruction(select())
    print('PASS')
