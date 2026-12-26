"""Run python3 saturated.py words.txt > checks/saturated.out with Python 3.10+.
Exact check using the 15-bit base grouped by its eight blocks. No randomness.
"""
import itertools,sys
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
from math import comb
if not __debug__: raise RuntimeError('Assertions required')

def run(path):
    cells=[list(map(int,s.split())) for s in Path(path).read_text().splitlines()[-8:]]
    assert len(cells)==8 and all(len(c)==16 for c in cells)
    assert len({x for c in cells for x in c})==128
    for gamma in [Q(-1),Q(-99,100),Q(-2,3),Q(0),Q(1,5),Q(1,2),Q(39,40),Q(1)]:
        mass={}
        for xs,(a,b,c) in zip(cells,itertools.product((1,-1),repeat=3)):
            for x in xs:
                r=(1-abs(gamma))*(1-2*(x&1))*a*b
                for u,v,w in itertools.product((1,-1),repeat=3):
                    h=(w,w*a,w*b,w*c,u,v)
                    m=(1+a*b*c*gamma*u*v+r*u*v*w)/1024
                    assert m>=0
                    if m:
                        mask=sum(1<<i for i,y in enumerate(h)if y==-1)
                        mass[x+(mask<<15)]=m
        assert sum(mass.values())==1
        assert sum(m*(-1)**((x>>15).bit_count())for x,m in mass.items())==gamma
        den=1024*gamma.denominator
        assert all((m*den).denominator==1 for m in mass.values())
        weights=[(x,int(m*den))for x,m in mass.items()]
        cnt=Counter()
        for x,m in weights:
            for y,n in weights:
                t=x^y
                cnt[(t&32767).bit_count(),(t>>15).bit_count()]+=m*n
        def K(n,d,k):
            return sum((-1)**j*comb(d,j)*comb(n-d,k-j)for j in range(k+1))
        def e(i,j):
            return Q(sum(K(15,d,i)*K(6,t,j)*n for (d,t),n in cnt.items()),den**2)
        assert all(e(i,j)==0 for i in range(5)for j in range(5-i)if i+j)
        terms=[e(5-i,i) for i in range(6)]
        assert terms==[42,0,5*(6+gamma**2),4*(1-abs(gamma))**2,0,0]
        print(gamma,len(mass),*terms,'total',sum(terms))
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('words.txt'))
