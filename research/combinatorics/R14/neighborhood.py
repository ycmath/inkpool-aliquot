"""Exact checks of the cubic transfer operator, all 26 rooted completions."""
import json
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from cross import fwht, X
if not __debug__: raise RuntimeError("Run with assertions")
def p(d): return (d-3)*(d-5)*(d-7)
def dot(u,v):return sum(x*y for x,y in zip(u,v))
def check(r):
    B=r["B"]; O=r["odd"]
    G=[[10-2*(i^j).bit_count() for j in B] for i in B]
    P=[[p((b^i).bit_count()) for i in B] for b in B]
    # G is a Gram matrix, 7680 * (-P)^(-1) is 64 I + G
    D=[[64*(i==j)+x for j,x in enumerate(row)]for i,row in enumerate(G)]
    assert all(dot(a,b)==-7680*(i==j)for i,a in enumerate(P)for j,b in enumerate(D))
    w=fwht([2*int(x in B)+int(x in O) for x in X])
    f=fwht([w[i] if i.bit_count()==5 else 0 for i in X])
    assert all(f[x]==576 for x in B) and all(f[x]==192 for x in O)
    assert all(not p((x^b).bit_count())for b in B for x in O)
    L=Counter()
    for i in X:
        if i in B+O:continue
        v=[p((i^b).bit_count())for b in B]
        z=[dot(a,v)for a in D]
        assert 96*sum(z)==7680*sum(v)
        e=[0]*512
        for y,t in zip(B,z):e[y]=t
        if i.bit_count()%2==0:e[i]=7680
        h=fwht(e)
        alpha=Q(sum(z),7680)
        gain=Q(f[i],128)-Q(3,2)+3*alpha
        assert gain<=-1 and alpha>=-Q(1,2)
        L[sum(v),Q(f[i],128),Q(dot(e,e),7680**2),Q(sum(4*h[j]**2 for j in X if j.bit_count()==5),7680**2)]+=1
    assert L=={(-48,Q(-1,2),Q(173,800),Q(2826,25)):144,
               (0,Q(1,2),Q(431,400),Q(15324,25)):144,
               (-48,Q(-3,2),Q(431,400),Q(15324,25)):96,
               (48,Q(-9,2),Q(173,800),Q(2826,25)):16}
    return L
if __name__=="__main__":
    rows=json.loads(Path(__file__).with_name("checks").joinpath("ext.json").read_text())
    assert len(rows)==26
    for row in rows:L=check(row)
    print("Verified outside columns",len(rows)*400)
    for key,n in sorted(L.items()):print(n,*map(str,key))
    assert Q(15324,25)<614
    s=Q(1,200)
    assert Q(96,128**2)+Q(431,400)*s*s<Q(77,1000)**2
    assert Q(431,400)<Q(26,25)**2
    cap=Q(9,4)+Q(15324,25)*s*s+256*(Q(77,1000)+Q(26,25)*s)**2
    assert cap<4
    print("Local radius 1/307. Deletion exclusion radius 1/200. Ten-sign upper bound",cap)

