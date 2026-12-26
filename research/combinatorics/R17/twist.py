"""Exact interaction check with Python 3.10+ standard library, no randomness.
Use python3 twist.py path/to/words.txt > twist.out
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import comb
import sys
if not __debug__:
    raise RuntimeError("Enable assertions")
def K(n,k,t):
    return sum((-1)**i*comb(t,i)*comb(n-t,k-i) for i in range(k+1))
def law(path):
    blocks=[list(map(int,s.split())) for s in Path(path).read_text().splitlines()]
    assert len(blocks)==8 and all(len(rows)==16 for rows in blocks)
    masses=[Counter(),Counter()]
    for rows,(a,b,c) in zip(blocks,product((1,-1),repeat=3)):
        for x in rows:
            h=1-2*(x&1)
            for u,v,w0 in product((1,-1),repeat=3):
                for t in (0,1):
                    w=h*a*b*u*v if t==0 else w0
                    r=c*h*u*v if t==1 and a==b==1 else 1
                    y=(w,a*w,b*w,c*w*r,u,v)
                    mask=sum((z<0)<<i for i,z in enumerate(y))
                    masses[t][x+(mask<<15)]+=1
    return masses
def main(path):
    p,q=law(path)
    for m in [p,q]:
        assert sum(m.values())==1024
        count=Counter()
        for v,n in m.items():count[v>>15]+=n
        assert len(count)==64 and set(count.values())=={16}
    # The two branch dimensions give a two-variable homogeneous quadratic
    # for every moment energy. Compare the three independent coefficients.
    expected=[[42,0,30,4,0,0],[42,0,F(105,4),0,0,0],[42,0,F(105,4),0,F(3,16),0]]
    for (m,n),want in zip([(p,p),(p,q),(q,q)],expected):
        H=Counter()
        for x,mx in m.items():
            for y,ny in n.items():
                t=x^y
                H[(t&32767).bit_count(),(t>>15).bit_count()]+=mx*ny
        def energy(i,j):
            return F(sum(cnt*K(15,i,a)*K(6,j,b) for (a,b),cnt in H.items()),1024**2)
        assert all(energy(i,j)==0 for i in range(5) for j in range(5-i) if i+j)
        score=[energy(5-j,j)for j in range(6)]
        assert score==want
        print("bilinear",*score)
    for d in (F(0),F(1,100),F(1,4),F(1,2),F(1)):
        G=6-F(3,4)*(2*d-d*d)
        t3=4*(1-d)**2
        t4=F(3,16)*d*d
        V=42+5*G+t3+t4
        print("d G T3 T4 V",d,G,t3,t4,V)
        assert V==76-F(31,2)*d+F(127,16)*d*d
        if d: assert t4/(6-G)**2==1/(3*(2-d)**2)
if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("words.txt"))
