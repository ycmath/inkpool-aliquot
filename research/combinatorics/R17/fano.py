"""Deterministic exact checks of two auxiliary examples; Python 3.10+."""
from collections import Counter
from itertools import combinations,product
from fractions import Fraction as F
from math import comb,prod
from pathlib import Path
import sys
if not __debug__:raise RuntimeError("enable assertions")
def K(n,d,t):
    return sum((-1)**i*comb(d,i)*comb(n-d,t-i)for i in range(t+1))
def run(path):
    cells=[list(map(int,s.split()))for s in Path(path).read_text().splitlines()[-8:]]
    assert len(cells)==8 and all(len(c)==16 for c in cells)
    for mode in range(2):
        words=[]
        A=[]
        for xs,(a,b,d) in zip(cells,product((1,-1),repeat=3)):
            T=[]
            for x in xs:
                i,j,k=[1-2*(x>>l &1) for l in range(3)]
                f=a*k;g=f*i;h=f*j
                T.append((f,g,h,f*g*h))
                for u,v,w in product((1,-1),repeat=3):
                    if not mode:
                        y=(u,v,w,f*u*v,g*u*w,h*v*w)
                    else:
                        if w<0:continue
                        t=d*i*u*v
                        y=(u,a*u,v,b*v,t,a*b*t)
                    z=sum(1<<r for r,t in enumerate(y) if t==-1)
                    words.append(x+(z<<15))
            assert all(sum(c)==0 for c in zip(*T))
            A.extend(zip(xs,T))
        assert all(sum((1-2*((x>>i)&1))*c[k] for x,c in A)==0 for k in range(4) for i in range(15))
        counts=Counter()
        for x in words:
            for z in words:
                d=x^z
                counts[(d&32767).bit_count(),(d>>15).bit_count()]+=1
        def E(i,j):
            return F(sum(w*K(15,d,i)*K(6,e,j) for (d,e),w in counts.items()),len(words)**2)
        assert all(E(i,j)==0 for i in range(5)for j in range(5-i)if i+j)
        gamma=F(sum((-1)**(x>>15).bit_count()for x in words),len(words))
        assert gamma==mode
        t=[E(5-i,i) for i in range(6)]
        assert t==([42,0,0,4,2,0]if mode==0 else [42,0,15,8,0,0])
        print("gamma",gamma,"G",t[2]/5,"T3",t[3],"T4",t[4],"T5",t[5],"V5",sum(t))
if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("words.txt"))
