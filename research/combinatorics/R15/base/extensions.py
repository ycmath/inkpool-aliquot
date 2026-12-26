from itertools import combinations,permutations,product
from collections import Counter
def designs(e):
    rows=[{i for i,x in enumerate(e) if a in x}for a in range(6)]
    A=[set(u)for u in combinations(range(9),4)if all(1<=len(set(u)&x)<=2 for x in rows)]
    B={p:q for p,q in [(w,1+int(set(e[w[0]]).isdisjoint(e[w[1]])))for w in combinations(range(9),2)]}
    def go(C,F,U):
        if not any(F.values()):
            yield tuple(sorted(sum(1<<i for i in u)for u in U))
            return
        p=min((p for p in F if F[p]),key=lambda p:sum(set(p)<=w for w in C)-F[p])
        P=[u for u in C if set(p)<=u]
        for W in combinations(P,F[p]):
            if any(not 1<=len(u&v)<=2 for u,v in combinations(W,2)):continue
            G={k:t-sum(set(k)<=u for u in W)for k,t in F.items()}
            if min(G.values())<0:continue
            D=[u for u in C if all(1<=len(u&v)<=2 for v in W)and all(G[q]for q in combinations(sorted(u),2))]
            yield from go(D,G,U+list(W))
    return len(A),list(go(A,B,[]))

from cross import chi,fwht,mass
import sys,json,math
if not __debug__:raise RuntimeError("Assertions must be on")
def arrays():
    for name,e in [('K33',list(product(range(3),range(3,6)))),
      ('prism',list(combinations(range(3),2))+list(combinations(range(3,6),2))+[(0,3),(1,4),(2,5)])]:
        n,v=designs(e)
        assert len(v)==len(set(v))==(22 if name=='K33' else 4)
        for k in sorted(v):
            B=[0]+list(k)+[511^sum(1<<i for i,q in enumerate(e) if j in q) for j in range(6)]
            assert len(set(B))==16 and all(b.bit_count()%2==0 for b in B)
            assert all((u^v).bit_count()in (4,6) for u,v in combinations(B,2))
            C=[i for i in range(512)if i.bit_count()%2 and all((b^i).bit_count()not in (1,9)for b in B)]
            assert len(C)==96
            yield name,sorted(B),C
def rref(A,p=101):
    n=len(A[0]); M=[[v%p for v in a]for a in A]
    pos=[]
    for j in range(n):
        k=len(pos)
        l=next((i for i in range(k,len(M)) if M[i][j]),None)
        if l is None:continue
        M[l],M[k]=M[k],M[l]
        y=pow(M[k][j],-1,p)
        b=M[k]=[u*y%p for u in M[k]]
        for i,a in enumerate(M):
            t=a[j]
            if t and i!=k:M[i]=[(u-t*v)%p for u,v in zip(a,b)]
        pos.append(j)
    return M[:len(pos)],pos
def verify():
    records=[]
    for name,B,C in arrays():
        base=[2*int(x in B)+int(x in C) for x in range(512)]
        W=fwht(base)
        assert W[0]==128 and not any(W[x] for x in range(1,512) if x.bit_count()<=4)
        assert sum(W[x]**2 for x in range(512)if x.bit_count()==5)==9*128**2//4
        A=[[chi(j,x)for x in C]for j in range(512)if j.bit_count()<=3]
        M,piv=rref(A); free=[i for i in range(96) if i not in piv]
        hits=[]
        for v in product((1,-1),repeat=len(free)):
            t=[0]*96
            for i,b in zip(free,v):t[i]=b
            for j,row in zip(piv,M):
                t[j]=(-sum(u*row[i]for u,i in zip(v,free))+50)%101-50
            if not all(abs(b)==1 for b in t):continue
            if any(sum(u*y for u,y in zip(a,t))for a in A):continue
            hits.append(t)
        assert len(hits)>0 and len(rref(hits)[1])==len(free)
        k=len(free)
        assert k in (2,6) and len(hits)==2*k
        basis=hits[:k]
        assert set(map(tuple,hits))==set(tuple(s*t for t in u)for u in basis for s in (-1,1))
        assert all(sum(a*b for a,b in zip(x,y))==0 for x,y in combinations(basis,2))
        pat=Counter(tuple(v[0]*u for u in v) for v in zip(*basis))
        goal=[p for p in product((1,-1), repeat=k)if p[0]==1 and (k==2 or math.prod(p)==1)]
        assert pat=={p:96//len(goal)for p in goal}
        for u in product((1,-1), repeat=k):
            if k==6 and math.prod(u)==-1:
                dots=[sum(a*b for a,b in zip(u,v))for v in zip(*basis)]
                assert Counter(map(abs,dots))=={0:60,4:36}
                tight=[p for p in goal if abs(sum(a*b for a,b in zip(u,p)))==4]
                assert len(tight)==len(rref(tight)[1])==6
        for j in range(k):
            assert len(rref([tuple(p[j]*a for a in p) for p in goal])[1])==k
        hist=[sum(abs(W[i])==v for i in range(512)if i.bit_count()==5)for v in (0,32,64)]
        assert sum(hist)==126
        halves=[x for x in range(512) if x.bit_count()==5 and abs(W[x])==64]
        pairs2=sum((x&y).bit_count()==2 for x,y in combinations(halves,2))
        assert k==(6 if pairs2 else 2)
        assert (len(halves),pairs2) in ((5,4),(3,0),(9,18),(3,3),(1,0))
        if len(halves)==3:
            a,b,c=halves
            assert (a&b&c).bit_count()==(0 if k==6 else 3)
            assert (a|b|c)==511
            assert all((u&v).bit_count()==(2 if k==6 else 3) for u,v in combinations(halves,2))

        ext=[0]*1024
        for x in B:ext[x]=ext[x+512]=1
        for x,c in zip(C,hits[0]):ext[x+512*int(c<0)]=1
        T=fwht(ext)
        assert T[0]==128 and all(T[i]==0 for i in range(1,1024)if i.bit_count()<=4)
        assert sum(T[i]**2 for i in range(1024)if i.bit_count()==5)==15*128**2//4
        records.append(dict(graph=name,B=B,odd=C,kernel_dimension=len(free),optimal_extensions=len(hits),
                        cross=(base==mass),histogram=hist,halves=halves,pairs2=pairs2,axes_negative=[[x for x,t in zip(C,h) if t<0]for h in basis],first_negative=[x for x,t in zip(C,hits[0])if t<0]))
    assert sum(q['cross']for q in records)==1
    stats=Counter((q['graph'],tuple(q['histogram']),q['kernel_dimension'],q['optimal_extensions']) for q in records)
    assert stats=={('K33',(105,16,5),6,12):9, ('K33',(99,24,3),2,4):12, ('K33',(117,0,9),6,12):1,
                   ('prism',(99,24,3),6,12):1, ('prism',(93,32,1),2,4):3}
    print(json.dumps(records,separators=(',',':')))
    print('marked solutions',len(records),'(nullity, optimizers)',sorted(Counter((q['kernel_dimension'],q['optimal_extensions']) for q in records).items()),file=sys.stderr)
if __name__=='__main__':verify()

