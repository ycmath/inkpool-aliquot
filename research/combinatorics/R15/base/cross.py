"""Exact certification of the cross law and quadratic stability. Python 3.10+."""
import json
from itertools import permutations,product
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
if not __debug__:raise RuntimeError('Run with assertions enabled')
def chi(a,x):return 1-2*((a&x).bit_count()%2)
def fwht(x):
    a=list(x); h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h):a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
        h*=2
    return a
def cross(i):
    return sum(1<<j for j in range(9) if i//3==j//3 or i%3==j%3)
def visible(x):return sum(1<<i for i,a in enumerate(A)if chi(a,x)<0)
A=[cross(i)for i in range(9)]
U={sum(1<<(3*i+j)for i,j in enumerate(p))for p in permutations(range(3))}
X=range(512)
z=[visible(x)for x in X]
mass=[2*int(t==0)+int(t in U) for t in z]
v=fwht(mass)
d=[(9+sum(chi(511^a,x)for a in A))//2-sum(chi(a,x)for a in A)for x in X]
def projections():
    assert len(set(z))==32 and Counter(mass)=={2:16,1:96,0:400}
    assert all((a.bit_count()==5) for a in A)
    assert v[0]==128 and all(not v[i] for i in X if 0<i.bit_count()<=4)
    assert all(v[i]==64*int(i in A) for i in X if i.bit_count()==5)
    assert max(map(abs,v[1:]))==64
    assert Counter(d)=={0:112,4:144,6:240,18:16}
    assert all((not d[x])==bool(mass[x]) for x in X)
    print("mask order",A)
    print("cross weights",sorted(Counter(mass).items()),"energy",sum(Q(v[i],128)**2 for i in X if i.bit_count()==5))
    print("moment counts",sorted(Counter((i.bit_count(),v[i])for i in X if v[i]).items()))
    from itertools import combinations
    masks=[511^(1<<i)^(1<<j)for i,j in combinations(range(9),2)]
    loads=Counter()
    for j in masks:
        groups={}
        for x in X:groups.setdefault(x&j,[]).append(mass[x])
        lost=sum(sum(t)-max(t)for t in groups.values())
        coll=sum(sum(t)**2-sum(a*a for a in t) for t in groups.values())
        loads[lost,coll]+=1
    print("seven projections (lost numerator over 128, ordered collision numerator over 128^2)",sorted(loads.items()))
    pairs=Counter()
    for i in X:
        for j in X:
            if mass[i]*mass[j]:pairs[(i^j).bit_count()]+=mass[i]*mass[j]
    assert sum(b*l for (a,b),l in loads.items())==8*pairs[1]+pairs[2]
    print("ordered pair counts",sorted(pairs.items()))
def assemble():
    data=json.loads(Path(__file__).with_name("pairs.json").read_text())
    den=data['denominator']
    pairs=data['pairs']
    assert len(pairs)==139 and den>0
    C=[[-1 if d[i]*d[j] else 0 for j in X] for i in X]
    shifts=[i for i in X if z[i]==0]
    assert len(shifts)==16
    for r,s,t in product(permutations(range(3)),permutations(range(3)),range(2)):
        cols=[3*s[i%3]+r[i//3] if t else 3*r[i//3]+s[i%3]for i in range(9)]
        perm=[sum(1<<cols[j]for j in range(9)if x>>j&1)for x in X]
        for i,j,u in pairs:
            assert type(u)==int and u>0
            for g in shifts:
                a,b=perm[i]^g,perm[j]^g
                val=u*d[a]*d[b]
                assert val>0 and C[a][b] in (-1,val)
                C[a][b]=C[b][a]=val
    assert all(min(a)>=0 for a in C) and sum(c>0 for a in C for c in a)==400**2
    F=[fwht(a)for a in zip(*map(fwht,C))]
    I=[x for x in X if x.bit_count()>=5]
    for i,j in product(I,repeat=2):
        want=5*int(i in A and j in A)-4*int(i==j and i.bit_count()==5)
        assert 4*F[i][j]==512**2*den*want
    print("positive pair weights",len(pairs),"min",Q(min(u for i,j,u in pairs),den))
    print("Walsh coefficient checks",len(I)**2,"C=5/4")
if __name__=='__main__':
    projections();assemble()
