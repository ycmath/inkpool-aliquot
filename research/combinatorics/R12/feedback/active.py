"""Exact local experiment. Python 3.10+, standard library, no random samples.
Run python3 active.py; output goes to stdout as JSON. No optimizer is needed."""
from itertools import combinations, product
from fractions import Fraction as F
from math import comb
from collections import defaultdict
import json
if not __debug__: raise RuntimeError('Enable assertions')
T, O = 31, 480
X=range(512)
I=range(5)
R=[O|(1<<i) for i in I]
LOW=[a for a in X if 1<=a.bit_count()<=4]
chi=lambda a,x: 1-2*((a&x).bit_count()%2)
def masks(indices,k):
    return [sum(1<<j for j in t) for t in combinations(indices,k)]
def add(K,words,mass):
    words=list(words)
    for w in words:K[w]+=F(mass,len(words))
def probe():
    K=defaultdict(F)
    for k,rows in [(1,[(0,5),(4,1)]),(3,[(2,6)]),(5,[(0,1),(4,5)])]:
        for t in masks(I,k):
            for u,m in rows:add(K,(t|o for o in masks(range(5,9),u)),F(m,16))
    for t,m in [(1,1),(7,2),(11,1)]:
        add(K,(t|o for o in range(0,512,32) if chi(O,o)<0),F(5*m,4))
    return K
def extra():
    K=defaultdict(F)
    for b in product((1,-1),repeat=3):
        a,c,e=b
        weight=F((2+a)*(2-e),32)
        d=a*c*e
        t=sum(1<<i for i,w in enumerate((1,*b,-1)) if d*w==-1)
        add(K,(t|o for o in range(0,512,32) if chi(O,o)==d),weight)
    return K
def aware(S):
    rows={1:[(0,1,F(1,2)),(1,0,F(5,4)),(1,4,F(1,4)),(3,2,F(3,2)),(4,3,F(1,2))],
          2:[(1,0,F(3,2)),(3,2,F(3)),(3,4,F(1,2))]}
    K=defaultdict(F);free=sorted(set(I)-set(S))
    for v,u,m in rows[len(S)]:
        g=sum(1<<i for i in S) if u%2 else 0
        add(K,(t|o|g for t in masks(free,v) for o in masks(range(5,9),u)),m)
    return K
def required(s):
    return {a for a in LOW if (T^a).bit_count()>4 and
            (s is None or (T^a^R[s]).bit_count()>4)}
def valid(K,S=(),value=1):
    assert all(q>=0 and chi(T,x)<0 and all(chi(R[i],x)>0 for i in S) for x,q in K.items())
    for i in S or (None,):
        for a in required(i):
            assert sum(q*chi(a,x) for x,q in K.items())==value
def damage(K):
    return [sum(w for x,w in K.items() if chi(R[i],x)<0) for i in I]
def dual():
    for z in X:
        if chi(T,z)>0:continue
        v=[chi(1<<i,z) for i in range(9)]
        av=lambda h,l:F(sum(chi(a,z)for a in masks(l,h)),comb(len(l),h))
        ot=range(5,9)
        x,y,b,D=av(1,I),av(2,I),av(2,ot),chi(O,z)
        assert (5*x+10*y-3)*b-D<=1
        for i,j in ((i,j)for i in I for j in I if i!=j):
            e,f=v[i],v[j];other=[k for k in I if k not in (i,j)]
            s,p=av(1,other)*3,av(2,other)*3
            H=(-3+3*e+s-f+p+e*f+2*f*s)/2
            assert H*b<=1-F((e-f)*D,2)
        o=av(1,ot);t=av(3,ot)
        if v[0]==D:
            a=av(1,range(1,5))
            assert -(o+t)/2-b+2*a*o+4*a*b<=1
            if v[1]==D:
                a=av(1,range(2,5))
                assert -t+3*a*(o+b)<=1
    for i,j,k in combinations(I,3):
        d,e=sorted(set(I)-{i,j,k})
        a=96|(1<<k)|(1<<d);b=96|(1<<e)
        assert a in required(k) and b in required(i)
        assert (a^b)==(T^R[i]^R[j])
def direct(K,i):
    # Input uniform on R_i+, target violation z=1/2.
    mass=defaultdict(F)
    for x in X:
        if chi(R[i],x)<0:continue
        if chi(T,x)>0:mass[x]+=1
        else:
            for z,w in K.items():mass[x^z]+=w
    assert all(chi(T,x)==1 for x in mass)
    assert all(sum(w*chi(a,x)for x,w in mass.items())==0 for a in LOW)
    return sum(w for x,w in mass.items() if chi(R[i],x)<0)/sum(mass.values())
def check():
    dual()
    K=probe();valid(K)
    assert sum(K.values())==11
    E=extra();valid(E,value=0)
    assert sum(E.values())==1 and damage(E)==[F(i,4) for i in I]
    d=damage(K);assert d==[3+F(5*i,4)for i in I]
    rates=[direct(K,i)for i in I]
    assert rates==[u/12 for u in d]
    for s in (1,2):
        for S in combinations(I,s):
            A=aware(S)
            valid(A,S)
            assert sum(A.values())==3+s
            for i in S:assert direct(A,i)==0
    h=F(5,48)
    tests=[]
    for err,m in [(0,1),(h/2-F(1,1000),1),(h/2,2),(h-F(1,1000),2),(h,3)]:
        mx=max(sum(abs(r-y)<=err for r in rates)for y in [r+err for r in rates]+[r-err for r in rates])
        assert mx==m
        tests.append([str(err),mx])
    print(json.dumps({'damage':list(map(str,d)),'z_half':list(map(str,rates)),'q_final':['4','5','infeasible'],'error_tests':tests,'full_histograms':30,'seed':None},sort_keys=True))
if __name__=='__main__':check()

