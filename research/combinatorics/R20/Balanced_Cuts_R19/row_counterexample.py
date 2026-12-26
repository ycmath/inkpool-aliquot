"""A full law falsifying the rowwise bound on R18 p.16. Exact integers."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from math import prod
from collections import Counter
from functools import lru_cache
from paths import mon

def main():
    X=[int(x) for x in Path(__file__).with_name("words.txt").read_text().split()]
    den=4096  # one delta = 32/4096, each p and signed mass below in units of 1/4096
    d=32
    T=[[0,1,2,4],[3,5,6,7]]+[list(range(i,i+4))for i in range(8,32,4)]
    Y=mon(1)
    signed=[3,-2,1,0]
    atoms=[]
    for i,x in enumerate(X):
        p=[0]*32
        q=[0]*32
        for z in range(32):
            s=z.bit_count()
            if i<32 and z<8:
                if i==0:
                    p[z]=[1024+18,1024-38,32,0][s]
                    q[z]=16*signed[s]
                elif i<16:
                    p[z]=[1024-14,1024-6,0,32][s]
                else:
                    a=16-2*(x^X[0]).bit_count()
                    assert abs(a)==4
                    p[z]=[12,8,1024-2,1024-30][s]
                    q[z]=-a*signed[s]
            elif i>=32 and z in T[i//16]:
                p[z]=1024
        assert sum(p)==den
        for z,(a,b) in enumerate(zip(p,q)):
            assert a>=abs(b) and (a+b)%2==0
            for word,wt in [(z,(a+b)//2),(z^63,(a-b)//2)]:
                if wt:atoms.append((i,x+(word<<15),wt))
    # A bitset for the atoms of each common weight. Rowwise h123 and block scores separately.
    masks=Counter()
    for j,(_,a,w) in enumerate(atoms):masks[w]|=1<<j
    cols=[sum(((a>>k)&1)<<j for j,(_,a,_) in enumerate(atoms))for k in range(21)]
    def num(I):
        v=0
        for k in I:v^=cols[k]
        return sum(w*(m.bit_count()-2*(v&m).bit_count())for w,m in masks.items())
    assert num(())==128*den and num(range(15,21))==0
    numeq=0
    for n in range(1,5):
        for I in combinations(range(21),n):
            assert num(I)==0
            numeq+=1
    print('four-wise uniformity: zero nonconstant moments',numeq,'gamma',0)
    p=[[0]*32 for _ in T]
    h=0
    for i,a,w in atoms:
        y=a>>15
        z=y if y<32 else y^63
        p[i//16][z]+=F(w,16*den)
        if i==0:h+=F(w,den)*(-1)**(y&7).bit_count()
    assert all(sum(r)==F(1,4)for r in zip(*p))
    W=mon(2)
    C=48
    M=0
    for b,r in enumerate(p):
        g=[sum(u*v for u,v in zip(r,s)) for s in zip(*W)]
        gstar=[F(sum(s[z]for z in T[b]),4) for s in zip(*W)]
        C-=sum(a*a for a in g)
        M+=sum(a*(b0-a)for a,b0 in zip(g,gstar))
        s=[sum(u*v for u,v in zip(g,w))for w in W]
        assert min(s[z]for z in T[b])>max(s[z] for z in range(32)if z not in T[b])
    rho=sum(p[0][i]for i in [3,5,6,7])
    assert h==F(6,128)>4*rho==F(9,256)
    assert M>0 and C<F(83,40)
    print('unique maximizing partition SS+6Q; M',M,'C',C,'less than 83/40')
    print('h123 first row',h,'4rho',4*rho,'ratio',h/(4*rho))
    print('PASS')
if __name__=='__main__':main()
