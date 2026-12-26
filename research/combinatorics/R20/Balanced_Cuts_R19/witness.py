"""Witness with a positive floor throughout. Exact five-moment checks."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from paths import mon, dot, tr
from collections import Counter
D=((0,1,6,7),(2,3,10,11),(4,5,12,13),(8,9,24,25),(14,15,16,17),
   (18,19,22,23),(20,21,28,29),(26,27,30,31))
def swap(P,x,y):
    assert not any(x in f and y in f for f in P)
    return tuple(tuple(sorted(y if a==x else x if a==y else a for a in t))for t in P)
def moments(P,j):
    rows=[list(map(int,s.split())) for s in Path(__file__).with_name('words.txt').read_text().splitlines()]
    atoms=[]
    for X,T in zip(rows,P):
        for x in X:
            for z in T:
                y=z if (z.bit_count()^(z>>j)^x)&1==0 else z^63
                assert (y.bit_count()^(y>>j)^x)&1==0
                atoms.append(x+(y<<15))
    assert len(set(atoms))==len(atoms)==512
    assert Counter(x>>15 for x in atoms)=={z:8 for z in range(64)}
    cols=[sum(((x>>k)&1)<<i for i,x in enumerate(atoms))for k in range(21)]
    scores=[F(0)]*6
    vec=[]
    for n in range(1,6):
        for I in combinations(range(21),n):
            v=0
            for k in I:v^=cols[k]
            a=F(512-2*v.bit_count(),512)
            if n<=4:assert not a
            else:
                count=sum(k>=15 for k in I)
                scores[count]+=a*a
                if count>=3:vec.append(a)
    print('PY axis',j+1,'five-moment energies',*scores)
    return scores,vec
def peak(c,d,k):
    u=min(1,max(0,(d-c+k)/(2*k)))
    return u,(1-u)*c+u*d+u*(1-u)*k
def main():
    P=[D]
    for x,y in [(0,3),(6,11),(6,8),(7,9)]:P.append(swap(P[-1],x,y))
    A,u=moments(P[0],1)
    B,v=moments(P[4],4)
    assert A==[42,0,F(115,4),F(17,4),0,0] and B==[42,0,30,4,0,0]
    assert dot(u,v)==F(3,8)
    print('higher dot',dot(u,v))
    W=mon(2)
    def g(P):
        assert sorted(sum(P,()))==list(range(32))
        return [F(sum(a),4)for t in P for a in tr([W[i] for i in t])]
    G=list(map(g,P))
    C=[48-dot(a,a)for a in G]
    def diff(i,j):return sum((a-b)**2 for a,b in zip(G[i],G[j]))
    ds=[diff(i,0)for i in range(5)]
    assert C==[2,2,F(3,2),F(3,2),0]and ds==[0,4,F(21,2),F(27,2),20]
    print('vertices',*C,'distances squared from D',*ds)
    for i in range(4):
        k=diff(i,i+1)
        a,h=peak(C[i],C[i+1],k)
        print('regular edge',i,k,a,h)
        assert h==[3,F(26,9),F(21,8),2][i]
    e=F(1,44)
    assert peak(C[4],C[0],ds[4])[0]>e
    Z=[(1-e)*c+e*2+e*(1-e)*r for c,r in zip(C,ds)]
    assert Z[4]<3
    for i in [1,2,3]:
        a,h=peak(Z[i],Z[i+1],(1-e)**2*diff(i,i+1))
        assert h<3
        print('positive floor edge',i,a,h)
    # At the last segment, the D weight increases from e to 1.
    floor=17*e**2/4
    assert e*dot(u,v)>floor
    assert floor==F(17,7744)
    print('floor',floor,'critical H',dot(u,u)/4)
    print('PASS')
if __name__=='__main__':main()
