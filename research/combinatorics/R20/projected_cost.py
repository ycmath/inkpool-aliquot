"""R20. Projected cost certificate for the normalized LL--SS section.
Exact integer/rational checks; Python 3.10+, standard library, no sampling.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
if not __debug__:
    raise RuntimeError('enable assertions')

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def pair(x):
    return tuple(1-2*((x>>i ^ x>>j)&1) for i,j in combinations(range(6),2))
W=[pair(x) for x in range(32)]
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def d2(x):
    return dot(x,x)
def g(q):
    return tuple(F(sum(row),4)for row in zip(*(W[x]for x in q)))
L=((1,3,6,7),(0,2,10,11))
S=((1,3,7,11),(0,2,6,10))
I=set(sum(L,()))
G=[tuple((5*a+4*b)/9 for a,b in zip(g(l),g(s)))for l,s in zip(L,S)]
V=[sub(g(s),g(l)) for l,s in zip(L,S)]
D=(1,2,4,8,16,31)
def all_squares():
    return sorted({tuple(sorted((x,x^a,x^b,x^a^b))) for x in range(32) for a,b in combinations(D,2)})

def main():
    assert 12-sum(map(d2,G))==F(26,9)
    assert sum(dot(a,b) for a,b in zip(G,V))==0
    assert sum(map(d2,V))==F(9,2)
    assert max(d2(sub(x,y)) for x in W for y in W)==36
    M=[max(dot(v,W[z])for v in G)if z in I else F(6) for z in range(32)]
    # For z in I the next table also certifies all H->Q slopes.
    rows=[F(9,2)*M[z] for z in sorted(I)]
    print('I',sorted(I),'9M/2',*rows)
    assert min(rows)>=9
    assert [z for z in I if F(9,2)*M[z]<19]==[6,11]
    for q in all_squares():
        v=g(q)
        assert set(dot(v,W[z]) for z in q)=={6}
        assert max(dot(v,W[z])for z in range(32) if z not in q)==0
    acc=[]
    for b in range(2):
        J=set(L[b]+S[b])
        d=[F(9,2)*(M[z]-dot(G[b],W[z])) for z in range(32)]
        assert {z for z in range(32) if d[z]==0}==J
        print('Q to H',b,'minimum',min(d[z]for z in range(32)if z not in I))
        assert min(d[z]for z in range(32)if z not in I)>=19
        for z in sorted(I-J):
            w=tuple(a/4 for a in map(F,sub(W[z],W[6])))
            e=tuple(-a for a in w)
            v=(w,e) if b==0 else (e,w)
            B=sum(map(d2,v))-sum(dot(x,y)for x,y in zip(v,V))**2/F(9,2)
            ratio=B*324/d[z]**2
            print('self',b,z,'d',d[z],'B',B,'B/A^2',ratio)
            assert B<=F(7,900)*d[z]**2
            acc.append((d[z],B))
    assert Counter(acc)=={(20,F(28,9)):2,(24,2):2,(30,2):2}
    assert F(9,4)*2<F(7,900)*28**2
    assert F(9,4)*3<F(7,900)*38**2
    for k in range(3,8):
        assert F(9,4)*(k+1)<F(7,900)*(27*k-26)**2
    # Threshold in one normalized d=20 loop is (5-3*sqrt(2))/14.
    p,q=F(5,14),F(-3,14)
    assert 28*(p*p+2*q*q)-20*p+1==28*2*p*q-20*q==0
    print('sharp constant', F(7,900)*324)
    print('PASS')
if __name__=='__main__':
    main()
