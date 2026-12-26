"""Python 3.10+ stdlib, no sampling. python3 -B boundary.py path/to/words.txt"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations as choose
from math import comb
from pathlib import Path
from fractions import Fraction as F
import sys
if not __debug__: raise RuntimeError("Enable Python assertions")
FULL=(1<<32)-1
D=(1,2,4,8,16,31)
axes=range(6)
edges=tuple(choose(axes,2))
def mask(T):return sum(1<<i for i in T)
def vec(T):return tuple(sum((-1)**(((i>>j)^(i>>k))&1)for i in T)for j,k in edges)
def group(v):
    sizes=Counter(1+sum(abs(t)==4 and i in e for e,t in zip(edges,v))for i in axes)
    return tuple(sorted((s for s,k in sizes.items() for _ in range(k//s)),reverse=True))
def faces(p,i,j):return (p,p^D[i],p^D[j],p^D[i]^D[j])
opts=[[(mask(faces(k,i,j)),i,j) for i,j in edges]for k in range(32)]
@lru_cache(None)
def tail(left):
    if not left:return 1
    k=(left&-left).bit_length()-1
    return sum(tail(left^m)for m,i,j in opts[k] if left&m==m)
def visit(left,used=0):
    if not left:yield used;return
    k=(left&-left).bit_length()-1
    for m,i,j in opts[k]:
        if left&m==m:yield from visit(left^m,used|(1<<i)|(1<<j))
def counts():
    types=defaultdict(list);allv=Counter();xor={};par={}
    for T in choose(range(32),4):
        v=vec(T);allv[v]+=1
        cost4=(96-sum(t*t for t in v))//4
        assert sum(t*t for t in v)==96-4*cost4
        if cost4<=8:
            m=mask(T)
            types[cost4].append((m,v))
            xor[m]=T[0]^T[1]^T[2]^T[3]
            par[m]=sum((-1)**z.bit_count() for z in T)
    for q,L in sorted(types.items()):
        assert all(allv[v]==1 for m,v in L)
        print("cost",F(q,4),"four-sets",len(L),"no vector collisions")
    assert sorted(types)==[0,3,4,7,8]
    print("tilings by squares",tail(FULL))
    for q in (3,4,7,8):
        C=Counter()
        for m,v in types[q]:
            C[group(v)]+=0 if xor[m] or par[m] else tail(FULL^m)
        print("single defect",F(q,4),sorted(C.items()))
    for a,b in ((3,3),(3,4),(4,4)):
        # Translations and coordinate permutations are transitive on each type.
        m=types[a][0][0]
        fixed=sum(tail(FULL^m^n)for n,v in types[b] if m&n==0 and xor[m]==xor[n] and par[m]+par[n]==0)
        print("two defects",F(a,4),F(b,4),"fixed",fixed,"all",fixed*len(types[a])//(2 if a==b else 1))
    S=(0,24,31,7)
    assert group(vec(S))==(3,2,1)
    hist=Counter(2-((u>>3)&3).bit_count() for u in visit(FULL^mask(S)))
    n=sum(group(v)==(3,2,1) for m,v in types[8])
    assert (n,hist)==(480,{0:54,1:192,2:60})
    print("fixed 321 by available common axes",sorted(hist.items()))
    print("all 321+7 tilings, attaining, inactive",n*sum(hist.values()),n*(hist[1]+hist[2]),n*hist[0])
def K(n,k,d):
    return sum((-1)**i*comb(d,i)*comb(n-d,k-i)for i in range(k+1))
def witness(path):
    tiles=[(0,24,31,7)]
    left=FULL^mask(tiles[0])
    for i,j in ((1,4),(2,4),(0,5),(1,5),(2,4),(2,5),(1,4)):
        k=(left&-left).bit_length()-1
        t=faces(k,i,j)
        assert left&mask(t)==mask(t) and 3 not in (i,j)
        left^=mask(t)
        tiles.append(t)
    assert not left
    print("tiles",tiles)
    rows=[list(map(int,s.split())) for s in Path(path).read_text().splitlines()]
    assert len(rows)==8 and all(len(row)==16 for row in rows)
    words=[]
    for B,T in zip(rows,tiles):
        for x in B:
            # choose Y so product of all Y except zero-based coordinate 3 equals X_1
            Y=[z if ((z.bit_count()^(z>>3)^x)&1)==0 else z^63 for z in T]
            assert all(((y.bit_count()^(y>>3)^x)&1)==0 for y in Y)
            assert all(sum((-1)**((y>>j)&1)for y in Y)==0 for j in axes)
            words.extend(x+(y<<15)for y in Y)
    assert len(words)==len(set(words))==512
    assert Counter(w>>15 for w in words)=={z:8 for z in range(64)}
    hist=Counter()
    for a in words:
        for b in words:
            w=a^b
            hist[(w&32767).bit_count(),(w>>15).bit_count()]+=1
    def e(i,j):
        return F(sum(n*K(15,i,d)*K(6,j,t) for (d,t),n in hist.items()),512**2)
    assert all(e(i,j)==0 for i in range(5)for j in range(5-i) if i+j)
    assert e(0,6)==0
    scores=[e(5-j,j)for j in range(6)]
    assert scores==[42,0,F(115,4),F(17,4),0,0]
    print("V components",*scores,"V",sum(scores),"loss",6-scores[2]/5,"higher",sum(scores[3:]))
if __name__=='__main__':
    witness(sys.argv[1]if len(sys.argv)>1 else Path(__file__).with_name("words.txt"))
    counts()
