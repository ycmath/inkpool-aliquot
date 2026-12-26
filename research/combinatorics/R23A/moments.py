"""Independent check from raw probabilities. No use of pair-vector formulas.
Each atom is a 21-bit word with rational mass. Store the positions of minus
signs as bitsets, grouped by common numerators, and sum parities exactly.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
from math import comb, lcm
import four, arity

if not __debug__: raise RuntimeError("enable assertions")

WORDS = """
25600 14449 22698 1243 4380 19821 11702 29127 25151 15950 24213 740 5923 19282 11145 30712
7231 16462 8341 31972 26915 13650 21897 2552 6656 18033 9898 31451 28444 13165 21430 4039
12299 13876 27205 27770 2718 3233 20688 22255 17687 17192 8025 6502 32642 31165 9676 9203
1549 50 23619 23164 15512 15015 26326 24809 29457 29998 10591 12128 18820 20411 5066 5621
11795 10284 29789 29282 5254 4793 20168 18679 23311 23856 321 1918 24986 26533 15316 15851
30742 32297 8792 9319 17027 17596 6349 7922 3338 2869 22340 20859 14239 12704 28113 27630
18457 20006 4695 5224 29324 29875 10434 12029 15621 15162 26443 24948 1936 431 24030 23521
22042 20517 3156 2667 27791 27312 14017 12542 8966 9529 31048 32631 6547 8108 17373 17890
"""
X = [list(map(int,row.split())) for row in WORDS.strip().splitlines()]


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



def check_base():
    assert len(X)==8 and all(len(b)==16 for b in X)
    assert len(set(sum(X,[])))==128
    def sign(x,S):
        return (-1)**sum(x>>j&1 for j in S)
    for k in range(1,5):
        for I in combinations(range(15),k):
            u = [sum(sign(x,I) for x in block) for block in X]
            assert sum(u)==0
            if k<=2:
                assert all(v==0 for v in u)
    T = [[sum(sign(x,I) for x in block) for I in combinations(range(15),3)]
         for block in X]
    assert all(sum(a*b for a,b in zip(T[i],T[j]))==10240*(i==j)-1280
               for i in range(8) for j in range(8))
    print('base 128 rows verified, including triple-sum Gram')


def atoms(M,N,t,bias):
    acc=defaultdict(F)
    for i,block in enumerate(X):
        for x in block:
            for tile,mass in [(M[i],1-t),(N[i],t)]:
                for z in tile:
                    u=(-1)**((x&1)+(z&15).bit_count()) if i>=4 and bias else 0
                    for s in (1,-1):
                        p=mass*(1+s*u)/1024
                        assert p>=0
                        if p:
                            y=z if s==1 else z^63
                            acc[x | (y<<15)]+=p
    assert sum(acc.values())==1
    return acc


def cases():
    for name,R in [('A',four.A),('B',four.B)]:
        best=[]
        for k in range(2,5):
            best.append(four.levels(R)[k-2][0])
            route=four.path(R,k,4+min(best))
            yield name,k,R+arity.CLEAN[4:],[v for v,_,_ in route],True
    for n in range(4,9):
        cut=n//2
        seq=arity.EVEN[:cut]+arity.ODD[:n-cut]
        M=arity.start(seq)
        for k in range(2,n+1):
            _,labels,_,swaps=arity.verify_route(M,seq,cut,k)
            yield 'P'+str(n),k,M,[labels[::-1],*swaps],n==4


def main():
    check_base()
    unique={}
    def check(M,N,t,bias):
        if t==0: N=M
        if t==1: M,t=N,F(0)
        key=(M,N,t,bias)
        if key not in unique:
            unique[key]=audit(atoms(M,N,t,bias))
        return unique[key]
    legs=paths=0
    for name,k,M,route,bias in cases():
        paths+=1
        top=F(0)
        for v in route:
            legs+=1
            N=four.turn(M,v)
            g=sum(four.L[x^y] for x,y in zip(v,v[1:]+v[:1]))
            d=2*(four.cost(N)-four.cost(M))+F(g,2)
            for t in sorted({F(0),F(1),F(1,2),max(F(0),min(F(1),d/g))}):
                c,h=check(M,N,t,bias)
                assert h==2*int(bias)
                assert c==four.cost(M)+d*t/2-g*t*t/4
                top=max(top,c)
            M=N
        assert c==0
        print(name,'width',k,'legs',len(route),'peak',top,'H',h)
    assert paths==31
    print('paths',paths,'segments',legs,'distinct inputs audited',len(unique))
    print('per law: uniformity',sum(comb(21,k) for k in range(1,5)),
          'gamma 1 fifth moments',comb(21,5))
    print('PASS')


if __name__=='__main__':
    main()
