"""The whole section and its exact transfer matrix test, standard library."""
from math import prod
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from paths import mon, tr, mm, inv, dot
from tiles import pair, wt
Y=mon(1)
W=mon(2)
Q=mon(3)
D=(0,1,6,7)
axes=(1,2,4,8,16,31)
def covers(left):
    if not left:
        yield ()
        return
    z=min(left)
    for a,b in combinations(axes,2):
        t=tuple(sorted((z,z^a,z^b,z^a^b)))
        if set(t)<=left:
            for rest in covers(left-set(t)):yield (t,)+rest
def val(t):
    # Uniform orientation by a core triple gives a signed vector of triples.
    a=[z for z in tr([Q[i]for i in t])if all(dot(z,b)==0 for b in tr([Y[i]for i in t]))][0]
    v=[dot(a,c)for c in tr([Q[i]for i in t])]
    assert all(z in (-4,0,4)for z in v)
    return [i//4 for i in v]
def r(t,x,y):
    return F(sum(pair(i,x)-pair(i,y)for i in t),4)
def main():
    v0=val(D)
    counts=Counter()
    best=0
    total=0
    possible=set()
    for P in covers(set(range(32))-set(D)):
        total+=1
        for j,t in enumerate(P):
            swaps=[]
            for a,b in ((a,b)for a in D for b in t):
                L=r(D,a,b)+r(t,b,a)
                d=wt(a^b)
                assert L>=(0,8,8,10)[d]
                if d==2 and L==8:
                    swaps.append((a,b))
                    possible.add((a,b))
                    assert b in (2,3,4,5)
                    assert b^1 in t
                    # Resulting two tiles are paths.
                    for tile,x,y in [(D,a,b),(t,b,a)]:
                        U=sorted(set(tile)-{x}|{y})
                        assert sum(pair(u,v)for u in U for v in U)==80
            if not swaps:continue
            A=[val(p) for i,p in enumerate(P)if i!=j]
            B=[v0,val(t)]
            assert [dot(z,z)for z in A+B]==[4]*6+[6,4]
            L=mm(inv(mm(A,tr(A))),A)
            U=mm(L,tr(B))
            assert max(sum(map(abs,x))for x in U)<=1
            best=max(best,max(sum(map(abs,x)) for x in L))
            assert best<=F(21,10)
            common=[i for i in (2,4)if all(p[0]^i not in p for p in P)]
            counts[len(common)]+=1
    assert total==306 and counts=={0:108,1:336,2:60}
    print('tilings',total,'(tiling, square) by common directions',sorted(counts.items()))
    print('largest l1 of left inverse row',best)
    assert len(possible)==8
    print('possible swaps',sorted(possible))
    def vec(w):
        a,b=w
        return [x-y for x,y in zip(W[a],W[b])]
    diff=[2*sum((x-y)**2 for x,y in zip(vec(i),vec(j)))for i,j in combinations(possible,2)]
    assert min(diff)==64
    print('same block double squared distance min',min(diff))
    e=F(1,128)
    m=1+e
    assert F(3,8)*m>=F(1,3) and F(1,2)-m/8>=F(1,3)
    R=3*e**2/4
    assert 1-3*e**2/m>F(2,3)
    assert 6+16*F(21,10)<=40 and 16**2*41<=34*18**2
    ans=F(34,8)*((1-e)/2+58*R)**2
    assert ans<F(53,50)<F(17,16)
    print('H upper bound at m=129/128',ans)
    print('PASS')
if __name__=='__main__':main()
