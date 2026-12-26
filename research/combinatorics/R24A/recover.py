"""Recover conservation blocks from a scrambled catalogue of signed moves.

Only stable scalar-cell IDs and signed supports are visible to recover().
Positive and negative pairs may be exchanged in any record. Python >= 3.10.
The outputs are deterministic. No external packages, no search for a row order.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
from math import isqrt, comb
if not __debug__:
    raise RuntimeError("enable assertions")


def plus(x,y):
    # Ternary vector, represented by bit sets for +1 and -1.
    a,b=x
    c,d=y
    g,h=~(a|b),~(c|d)
    return (a&h)|(g&c)|(b&d),(b&h)|(g&d)|(a&c)


def echelon(stream):
    pivots={}
    def reduce(v):
        while v[0]|v[1]:
            s=v[0]|v[1]
            p=s&-s
            if p not in pivots:
                return p,v
            row=pivots[p]
            v=plus(v,row[::-1] if v[0]&p else row)
        return 0,v
    for u in stream:
        p,v=reduce(u)
        if p:
            pivots[p]=v if v[0]&p else v[::-1]
    # Elimination by columns in decreasing order to obtain a linear remainder map.
    sig={}
    for i in reversed(range(max((p.bit_length() for p in pivots), default=0))):
        p=1<<i
        if p not in pivots:
            sig[i]=(p,0)
        else:
            u,w=pivots[p]
            v=(0,0)
            for z,negative in [(u^p,True),(w,False)]:
                while z:
                    bit=z&-z
                    c=sig.get(bit.bit_length()-1,(bit,0))
                    v=plus(v,c[::-1] if negative else c)
                    z-=bit
            sig[i]=v
    return len(pivots),sig


def pairs(rec):
    a,b,c,d=rec
    return (1<<a)|(1<<b),(1<<c)|(1<<d)


def valid(record,blocks):
    a,b,c,d=record
    return all(sorted((index[a],index[b]))==sorted((index[c],index[d]))
               for index in blocks)


def model(rows,cols,N):
    def vector(blocks):
        assert sorted(u for t in blocks for u in t)==list(range(N))
        return {u:i for i,t in enumerate(blocks) for u in t}
    a,b=vector(rows),vector(cols)
    assert len(a)==N==len(rows)*len(cols)==len({(a[v],b[v]) for v in a})
    return a,b


def recover(N,records):
    """Certified examples have m>=4 and n>=2*m-1 and fewer than (2m-3)(n-1)
    erasures. No m, n or erasure list is given to this function.
    """
    incidence=[[] for _ in range(N)]
    for i,(a,b,c,d) in enumerate(records,1):
        assert len({a,b,c,d})==4
        for z in a,b: incidence[z].append(i)
        for z in c,d: incidence[z].append(-i)
    absent=[i for i,L in enumerate(incidence) if not L]
    by_code={tuple(L):i for i,L in enumerate(incidence)}
    opposite=[(i,by_code[C]) for i,L in enumerate(incidence)
              if (C:=tuple(-e for e in L)) in by_code and i<by_code[C] and L]
    if len(absent)>1 or len(opposite)>2 or (absent and opposite):
        raise ValueError('insufficient for the one-defect certificate')
    # When m=4 a two-cell exception and the complementary pair in its
    # four-cell column are both valid descriptions of the same missing mode.
    exc=absent if absent else list(opposite[0]) if opposite else []
    core=sorted(set(range(N))-set(exc))
    rank,sig=echelon(map(pairs,records))
    for i in range(N):
        sig.setdefault(i,(1<<i,0))
    assert all(plus(sig[a],sig[b])==plus(sig[c],sig[d]) for a,b,c,d in records)
    # Two ordered differences coincide precisely when the corresponding
    # balanced signed rectangle belongs to the observed ternary span.
    buckets=defaultdict(list)
    for x,y in permutations(core,2):
        buckets[plus(sig[x],sig[y][::-1])].append((x,y))
    neighbors={x:{x} for x in core}
    for pairs0 in buckets.values():
        if len(pairs0)>1:
            for x,y in pairs0:
                neighbors[x].add(y)
    lines={frozenset(neighbors[x]&neighbors[y]) for x in core for y in neighbors[x] if x<y}
    rows=sorted((L for L in lines if len(L)>isqrt(N)),key=min)
    cols=sorted((L for L in lines if len(L)<=isqrt(N)),key=min)
    m,n=len(rows),len(cols)
    if m*n!=N or m<4 or n<2*m-1 or rank!=(m-1)*(n-1)-bool(exc):
        raise ValueError('outside reconstruction certificate')
    holes=[(i,j) for i,R in enumerate(rows) for j,C in enumerate(cols) if not R&C]
    assert len(holes)==len(exc)
    fits=[]
    for perm in permutations(exc):
        R,C=rows[:],cols[:]
        for x,(i,j) in zip(perm,holes):
            R[i]=R[i]|{x}
            C[j]=C[j]|{x}
        indexes=model(R,C,N)
        if all(valid(rec,indexes) for rec in records):
            fits.append((set(R),set(C)))
    if len(fits)!=1:
        raise ValueError('ambiguous or incompatible')
    return fits[0],rank,exc


def label_grid(m,n):
    # Fixed permutation of N scalar channels without relying on RNG versions.
    # This player creates the evidence and is not imported by the decoder.
    p=list(range(m*n))
    seed=20261227
    for i in range(m*n-1,0,-1):
        seed=(1664525*seed+1013904223)%(1<<32)
        j=seed%(i+1)
        p[i],p[j]=p[j],p[i]
    return [p[j*n:(j+1)*n] for j in range(m)]


def canonical(x,y,z,w):
    return tuple(q for side in sorted([sorted([x,y]),sorted([z,w])]) for q in side)


def catalogue(A):
    return {canonical(U[i],V[j],U[j],V[i]) for U,V in combinations(A,2)
            for i,j in combinations(range(len(U)),2)}


def blocks(A):
    return set(map(frozenset,A)),set(map(frozenset,zip(*A)))


def main():
    print('seed=20261227 scalar permutation only')
    for m,n in [(4,7),(4,16),(5,9),(8,32)]:
        A=label_grid(m,n)
        N=m*n
        R=sorted(catalogue(A))
        d=(m-1)*(n-1)
        threshold=(2*m-3)*(n-1)
        assert len(R)==comb(m,2)*comb(n,2)
        s,t=A[0][0],A[1][0]
        print('grid',m,n,'records',len(R),'complete rank',d,'threshold',threshold)
        # Explicit independent sample, determinant of the interior minor is a unit.
        anchor=[canonical(A[0][0],A[i][j],A[0][j],A[i][0])
                for i in range(1,m) for j in range(1,n)]
        assert len(anchor)==d
        single=[e for e in R if s not in e]
        separated=[e for e in R if s not in e and t not in e]
        twins=[e for e in R if s in e and t in e]
        assert len(single)==len(R)-d
        assert len(twins)==n-1 and len(separated)==len(R)-threshold
        for name,data,k in [('basis',anchor,0),
                            ('full',R,0),
                            ('one silent',single,1),
                            ('one silent plus extra erasures',single[:len(separated)+1],1),
                            ('opposites',separated+twins,2),
                            ('one witness left',separated+twins[:1],2)]:
            # Swapping all signs of selected records changes no result.
            data=[e if j%2 else e[2:]+e[:2] for j,e in enumerate(data)]
            ans,rank,exc=recover(N,data)
            assert ans==blocks(A) and len(exc)==k and rank==d-(k>0)
            print(name,'observed',len(data),'rank',rank,'exceptions',len(exc))
        B=[row[:] for row in A]
        B[0][0],B[1][0]=B[1][0],B[0][0]
        assert blocks(B)!=blocks(A)
        assert catalogue(B)&set(R)==set(separated)
        assert len(catalogue(B)^set(R))==2*threshold
        # Signed catalogue observations can be ambiguous at or above half
        # the minimum replacement distance even when the sample size is known.
        true,false=set(R),catalogue(B)
        l=threshold//2
        noisy=set(separated)|set(sorted(true-false)[:l])|set(sorted(false-true)[:threshold-l])
        assert len(noisy)==len(R) and max(len(noisy-true),len(noisy-false))==(threshold+1)//2
        print('first ambiguous replacement budget',(threshold+1)//2)
        # A one-dimensional loss of arbitrary evidence can already be ambiguous.
        # Take the intersection of both tangent spaces by cancelling the s-t gap.
        u=next(r for r in anchor if s in r and t not in r)
        def gap(rec):
            x,y=pairs(rec)
            return ((x>>s&1)-(y>>s&1))-((x>>t&1)-(y>>t&1))
        assert abs(gap(u))==1
        common=[]
        for r in anchor:
            if r==u: continue
            def common_law(A):
                def coefficient(z,rec):
                    return int(z in rec[:2])-int(z in rec[2:])
                return all(sum(coefficient(z,r)-gap(r)*gap(u)*coefficient(z,u) for z in line)==0
                           for lines in blocks(A) for line in lines)
            assert common_law(A) and common_law(B)
            v=pairs(r)
            # Cancellation here uses the ternary field. The same integer
            # operation before reduction gives a real shared basis.
            for _ in range((-gap(r)*gap(u))%3):
                v=plus(v,pairs(u))
            common.append(v)
        assert echelon(common)[0]==d-1
        print('distinct models at threshold, common rectangles',len(separated),
              'common arbitrary basis',len(common))
        try:
            recover(N,separated)
        except ValueError:
            pass
        else:
            raise AssertionError('false certainty')
    # A lone dense move under the rectangular prior can in principle
    # distinguish all additive binary masks, even in a rank-one sample.
    m,n=3,4
    A=label_grid(m,n)
    v=[0]*(m*n)
    for i,j in product(range(1,m),range(1,n)):
        w=3**((i-1)*(n-1)+j-1)
        for x in [A[i][j],A[0][0]]: v[x]+=w
        for x in [A[0][j],A[i][0]]: v[x]-=w
    zero=[frozenset(x for x in range(m*n) if b>>x&1) for b in range(1,1<<(m*n))
          if sum(a for x,a in enumerate(v) if b>>x&1)==0]
    assert {s for s in zero if not any(t<s for t in zero)}==set.union(*blocks(A))
    assert len(zero)+1==(1<<m)+(1<<n)-2
    print('single dense 3x4 test: conserved binary masks including zero',len(zero)+1)
    print('PASS')


if __name__=='__main__':
    main()
