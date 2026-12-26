"""Python 3.10+, standard library, deterministic.
python3 ten_circuit.py path/to/words.txt > ten_circuit.out
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys
if not __debug__:raise RuntimeError("enable assertions")
S=(0,1,2,3,4,5,8,9,14,15)
delta=(-2,2,1,-1,1,-1,1,-1,-1,1)
f=dict(zip(S,delta))
def chi(z,T):return (-1)**sum((z>>i)&1 for i in T)
def rank(A):
    M=[list(map(F,row))for row in A]; r=0
    for i in range(len(M[0])):
        pivot=next((j for j in range(r,len(M)) if M[j][i]),None)
        if pivot is None:continue
        M[r],M[pivot]=M[pivot],M[r]
        for j in range(r+1,len(M)):
            a=M[j][i]/M[r][i]
            M[j]=[x-a*y for x,y in zip(M[j],M[r])]
        r+=1
    return r
def circuit():
    A=[[chi(z,T)for z in S]for k in (0,1,2)for T in combinations(range(5),k)]
    assert all(sum(x*y for x,y in zip(row,delta))==0 for row in A)
    assert rank(A)==9 and all(delta)
    for idx in combinations(range(10),8):
        assert rank([[row[j]for j in idx]for row in A])==8
    print('support rank nullity elementary-eight-subsets tested',len(S),rank(A),len(S)-rank(A),comb(len(S),8))
    J=[sum(f[z]*chi(z,T)for z in S) for T in combinations(range(6),4)]
    print('quartets lex',*J)
    assert F(sum(x*x for x in J),256**2)==F(7,1024)
def K(n,k,d):
    return sum((-1)**i*comb(d,i)*comb(n-d,k-i)for i in range(k+1))
def laws(path):
    rows=[list(map(int,s.split())) for s in Path(path).read_text().splitlines()]
    assert len(rows)==8 and all(len(b)==16 for b in rows)
    p,q=Counter(),Counter()
    for b,(a,b0,c) in zip(rows,product((1,-1),repeat=3)):
        label=4*(a<0)+8*(b0<0)+16*(c<0)
        m=Counter({label+i:8 for i in range(4)})
        for z in S[4:]:
            if not label:
                m[0]-=1;m[z]+=1
            elif label==z&28:
                m[z]-=1;m[0]+=1
        assert sum(m.values())==32
        if not label:assert set(m)==set(S)
        for x in b:
            h=1-2*(x&1)
            for u,v in product((1,-1),repeat=2):
                w=a*b0*h*u*v
                word=(u,v,a*w,b0*w,c*w,w)
                z=sum((y<0)<<j for j,y in enumerate(word))
                p[x+(z<<15)]+=16
            for z,n in m.items():
                w=n+(h*f[z] if not label else 0)
                assert w>=0
                if w:
                    for t in (z,z^63): q[x+(t<<15)]+=w
    for law in [p,q]:
        assert sum(law.values())==8192
        y=Counter()
        for z,n in law.items(): y[z>>15]+=n
        assert len(y)==64 and set(y.values())=={128}
        assert sum(n*(-1)**v.bit_count()for v,n in y.items())==0
    print('word counts p q denominator folded uniform gamma',len(p),len(q),8192,True,0)
    return p,q
def energy(p,q):
    H=Counter()
    for x,w in p.items():
        for y,v in q.items():
            d=x^y
            H[(d&32767).bit_count(),(d>>15).bit_count()]+=w*v
    def E(i,j):return F(sum(n*K(15,i,a)*K(6,j,b)for (a,b),n in H.items()),8192**2)
    assert all(E(i,j)==0 for i in range(5)for j in range(5-i)if i+j)
    return [E(5-j,j)for j in range(6)]
def main(path):
    circuit()
    p,q=laws(path)
    u,v,w=energy(p,p),energy(p,q),energy(q,q)
    print('p,p',*u);print('p,q',*v);print('q,q',*w)
    assert u==[42,0,30,4,0,0]
    assert v[3:]==[0,0,0] and w[3:]==[0,F(7,1024),0]
    poly=[(a,2*(b-a),a-2*b+c)for a,b,c in zip(u,v,w)]
    print('ascending poly G',*(x/5 for x in poly[2]))
    print('ascending poly T3',*poly[3])
    print('ascending poly T4',*poly[4])
    print('ascending poly V',*map(sum,zip(*poly)))
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("words.txt"))
