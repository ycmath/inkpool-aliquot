"""R17. Check the local constants and verify mixture coefficients by direct enumeration.
Pure Python 3.10+. No sampling. Input words.txt in the same directory.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product,combinations
from math import comb
from pathlib import Path

def constants():
    for H,n in [(F(17,4),2),(F(5),5),(F(21,4),8)]:
        gap=4-F(5,2)*(H-4)-F(32,5*n)
        assert gap>0
        print("graph H n margin",H,n,gap)
    assert (4-F(20,7))**2>F(64,56)
    assert F(5,8)*(2-F(5,8))>F(6,7)
    assert F(3,16)/(2-F(5,8))==F(3,22)
    assert F(4,9)-F(1,18)+F(1,36)==F(5,12)
    assert F(5,12)+F(20,36)==F(35,36)
    gap=F(2,3)-F(7,9)*F(5,8)-F(35,36)*F(3,22)
    assert gap==F(19,396)
    assert F(2,3)*F(5,16)+F(73,21)*F(5,16)**2+F(3,16)<F(3,4)
    print("small-loss margin on mu, Delta",gap,gap/2)
    # Three counting bounds for the four aligned positions
    rows=list(product((1,-1),repeat=4))
    for A in rows:
        p=1
        for i in A:p*=i
        k=(4-abs(sum(A)))//2
        e=sum((p*i-F(sum(A),4))**2 for i in A)
        assert e==[0,7,4][k]
        assert sum(1-i*j for i,j in combinations(A,2))==[0,6,8][k]
        for B in rows:
            if abs(sum(B))==4:
                assert abs(sum(x*y for x,y in zip(A,B)))==4-2*k
    # Fold at the sixth coordinate. Check all four-point costs.
    counts=Counter()
    for points in combinations(range(32),4):
        d=[min((x^y).bit_count(),6-(x^y).bit_count()) for x,y in combinations(points,2)]
        pairnorm=F(60+2*sum((15,5,-1,-3)[t] for t in d),16)
        loss=6-pairnorm
        a,b,c,e=points
        sig=sum((-1)**x.bit_count() for x in points)
        assert loss==F(3*sig**2,16)+d.count(3)
        assert loss==0 or loss>=F(3,4)
        if not loss: assert a^b^c^e==0 and not sig
        if a^b^c^e==0 and not sig: assert not loss or loss>=2
        counts[loss]+=1
    assert sum(counts.values())==35960
    print("four-point cost histogram",*[str(q)+"="+str(counts[q]) for q in sorted(counts)])

def laws():
    rows=[list(map(int,s.split()))for s in Path(__file__).with_name("words.txt").read_text().splitlines()]
    P,Q,R,S,L=[Counter() for _ in range(5)]
    for block,(a,b,c) in zip(rows,product((1,-1),repeat=3)):
        for x in block:
            H=1-2*(x&1)
            def add(law,y,mass):
                assert mass>=0
                if mass:law[x+(sum((s<0)<<j for j,s in enumerate(y))<<15)]+=mass
            for u,v in product((1,-1),repeat=2):
                add(P,(u,a*u,b*u,c*u,v,a*b*H*u*v),1)
                add(Q,(u,a*u,b*u,c*v,v,a*b*H*u*v),1)
                add(R,(u,a*u,b*u,c*u,v,a*b*c*u*v),1)
                for w in (1,-1):
                    # The page 15 construction is affine in a. Use both endpoints.
                    y=(w,a*w,b*w,c*w,u,v)
                    add(S,y,1+a*b*H*u*v*w)
                    add(L,y,1+a*b*c*u*v)
    return P,Q,R,S,L

def kraw(n,k,d):
    return sum((-1)**j*comb(d,j)*comb(n-d,k-j) for j in range(k+1))
def cross(A,B):
    hist=Counter()
    for x,i in A.items():
        for y,j in B.items():
            d=x^y
            hist[(d&32767).bit_count(),(d>>15).bit_count()]+=i*j
    def E(i,j):
        return F(sum(v*kraw(15,i,d)*kraw(6,j,e)for (d,e),v in hist.items()),A.total()*B.total())
    assert all(E(i,j)==0 for i in range(5)for j in range(5-i) if i+j)
    return [E(5-j,j)for j in range(6)]
def main():
    if not __debug__:raise RuntimeError("Enable assertions")
    constants()
    P,Q,R,S,L=laws()
    for law,expected in zip([P,Q,R,S,L],[0,0,0,0,1]):
        assert F(sum(n*(-1)**(x>>15).bit_count()for x,n in law.items()),law.total())==expected
    for key,A,B,g,t3,t5 in [
        ('PP',P,P,6,4,0),('PQ',P,Q,3,3,0),('QQ',Q,Q,4,6,0),
        ('RR',R,R,6,0,1),('SS',S,S,6,4,0),('SL',S,L,6,0,0),('LL',L,L,7,0,0)]:
        out=cross(A,B)
        print(key,*out)
        assert out==[42,0,5*g,t3,0,t5]
    import twist
    _,T=twist.law(Path(__file__).with_name("words.txt"))
    for key,A,want in [('RT',R,[0,0]),('TT',T,[F(3,16),0])]:
        out=cross(A,T)
        print(key,*out)
        assert out[4:]==want
    print("verified homogeneous coefficients and fifth-order witness")
if __name__=="__main__":main()
