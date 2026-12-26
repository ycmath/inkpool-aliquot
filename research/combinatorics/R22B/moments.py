"""Independent check from raw probabilities. No use of pair-vector formulas.
Each atom is a 21-bit word with rational mass. Store the positions of minus
signs as bitsets, grouped by common numerators, and sum parities exactly.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
from math import comb, lcm
from islands import WORDS

if not __debug__:
    raise RuntimeError('enable assertions')

M = ((0,1,2,3),(4,5,6,13),(7,10,11,15),(8,9,12,14))
Q = ((0,1,2,3),(4,5,6,7),(10,11,14,15),(8,9,12,13))
X = [list(map(int,row.split())) for row in WORDS.strip().splitlines()]


def law(t,old,new):
    atoms = defaultdict(F)
    for b,block in enumerate(X):
        for x in block:
            first = (-1)**(x&1)
            sources = [(M[b],1-t,0),(Q[b],t,new)] if b<4 else [
                       (tuple(range(4*b,4*b+4)),F(1),old)]
            for tile, mass, scale in sources:
                for z in tile:
                    u = first * (-1)**((z&15).bit_count()) * scale
                    for s in (1,-1):
                        y = z if s==1 else z^63
                        p = mass*(1+s*u)/1024
                        assert p>=0
                        if p:
                            atoms[x | (y<<15)] += p
    assert sum(atoms.values())==1
    return atoms


def audit(atoms):
    cols=[sum(1<<j for j,a in enumerate(atoms) if a>>k&1) for k in range(21)]
    d=lcm(*(x.denominator for x in atoms.values()))
    groups=defaultdict(int)
    for j,x in enumerate(atoms.values()):
        groups[int(d*x)] |= 1<<j
    def numerator(inds):
        z=0
        for i in inds:
            z ^= cols[i]
        return d-2*sum(n*(m&z).bit_count() for n,m in groups.items())
    for k in range(1,5):
        assert all(numerator(ii)==0 for ii in combinations(range(21),k))
    assert numerator(range(15,21))==0
    sums=[0]*6
    for I in combinations(range(21),5):
        sums[sum(i>=15 for i in I)] += numerator(I)**2
    T=[F(x,d*d) for x in sums]
    return 48-8*T[2]/5,sum(T[3:])


def main():
    tests=[(F(0),1,0),(F(1,4),1,0),(F(1),1,0),
           (F(3,100),F(3,50),1),(F(3,50),F(3,50),1),
           (F(3,50),F(1,50),1),(F(3,50),0,1)]
    for t,old,new in tests:
        c,h=audit(law(t,old,new))
        assert c==3+3*t-6*t*t
        assert h==2*(old**2+(t*new)**2)
        print('t old new',t,old,new,'cost',c,'H',h)
    print('Per law: uniformity moments',sum(comb(21,k) for k in range(1,5)),
          'gamma tests 1 fifth moments',comb(21,5))
    print('PASS')


if __name__=='__main__':
    main()
