"""Run with Python 3.10 or later, standard library, no randomness."""
from itertools import combinations,product
from pathlib import Path
from math import comb
from collections import Counter
from fractions import Fraction as F
import sys
if not __debug__:raise RuntimeError("enable assertions")
def rank(W):
    rows=[list(map(F,r))for r in W];k=0
    for j in range(len(W[0])):
        t=next((t for t in range(k,len(rows)) if rows[t][j]),None)
        if t is None:continue
        rows[k],rows[t]=rows[t],rows[k]
        for i in range(k+1,len(rows)):
            if rows[i][j]:
                c=rows[i][j]/rows[k][j]
                rows[i]=[a-c*b for a,b in zip(rows[i],rows[k])]
        k+=1
        if k==len(rows):break
    return k
def check_quads():
    pts=[y+(1,)for y in product((1,-1),repeat=5)]
    def line(v):return (1,)+tuple(a*b for a,b in combinations(v,2))
    C=Counter()
    for q in combinations(pts,4):
        # ranks via exact integral Gram positivity
        W=[line(v) for v in q]
        def gram(U):
            return [[sum(a*b for a,b in zip(v,w))for v in U]for w in U]
        def nonsing(U):
            G=gram(U)
            for j in range(4):
                if not G[j][j]:return False
                for i in range(j+1,4):
                    G[i]=[x*G[j][j]-y*G[i][j] for x,y in zip(G[i],G[j])]
            return True
        assert nonsing(W)
        if nonsing(q):C[(4,)]+=1;continue
        assert rank(q)==3
        classes=Counter(tuple(u*v[0] for u in v)for v in zip(*q))
        mult=tuple(sorted(classes.values(),reverse=True))
        assert mult in ((4,1,1),(3,2,1),(2,2,2))
        C[(3,*mult)]+=1
    assert sum(C.values())==comb(32,4)
    for t,n in sorted(C.items()):print("rank and sizes",t,"count",n)
def K(n,d,t):
    return sum((-1)**i*comb(d,i)*comb(n-d,t-i)for i in range(t+1))
def verify(path):
    cells=[list(map(int,s.split()))for s in Path(path).read_text().splitlines()[-8:]]
    assert len(cells)==8 and all(len(c)==16 for c in cells)
    for k in range(5):
        S=set(list(product((1,-1),repeat=2))[:k])
        faces=Counter();words=[]
        for xs,(a,b,c) in zip(cells,product((1,-1),repeat=3)):
            for x in xs:
                for u,v in product((1,-1),repeat=2):
                    d=v if (a,b) in S else u
                    y=(u,a*u,b*u,c*d,v,a*b*(1-2*(x&1))*u*v)
                    z=sum(1<<i for i,t in enumerate(y)if t==-1)
                    words.append(x+(z<<15))
                    faces[min(z,63-z)]+=1
        assert len(words)==512 and len(faces)==32 and set(faces.values())=={16}
        counts=Counter()
        for x in words:
            for z in words:
                d=x^z
                counts[(d&32767).bit_count(),(d>>15).bit_count()]+=1
        def E(i,j):
            return F(sum(w*K(15,d,i)*K(6,e,j) for (d,e),w in counts.items()),len(words)**2)
        assert all(E(i,j)==0 for i in range(5)for j in range(5-i)if i+j)
        assert E(0,6)==0
        t=[E(5-i,i) for i in range(6)]
        assert t==[42,0,5*(6-F(k,2)),4+F(k,2),0,0]
        print("k",k,"G",t[2]/5,"T3",t[3],"T4",t[4],"T5",t[5],"V5",sum(t))
if __name__=='__main__':
    check_quads()
    verify(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("words.txt"))
