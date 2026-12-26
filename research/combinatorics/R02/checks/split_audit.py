from ast import literal_eval
from fractions import Fraction
from pathlib import Path
from csv import reader
from five_fast2 import F
from itertools import product
import sys
R=Path(sys.argv[1])
coeffs=literal_eval((Path(__file__).with_name('bounds.txt')).read_text().splitlines()[0])
coef={(m,t):tuple(int(Fraction(x)*120) for x in (M,H)) for m,t,M,H in coeffs}
assert all((120*Fraction(x)).denominator==1 for _,_,M,H in coeffs for x in (M,H))
with (R/'hist.csv').open() as f:
 r=reader(f);next(r)
 n=0
 for row in r:
    m,p,q,r_,*cdf=map(int,row)
    if m==6:continue
    for t,a in enumerate(cdf):
        b,c=coef.get((m,t),(0,0))
        assert (p+r_)*b+(q+r_)*c<=120*a
        n+=1
 print("checked",n,"local bounds")
def eig(k,T):
    Y=[]
    for h in range(1,k+1):
       M,H=0,0
       Q=[0]*3
       for (m,c),v in F(k,h).items():
          s=T-c
          if m==6:
             for j,(a,b) in enumerate(((2,3),(3,4),(2,4))):
                Q[j]+=v*((12+2*a<=s)+(12+2*b<=s)-2*(12+a+b<=s))
          else:
             b,d=coef.get((m,s),(0,0))
             M+=b*v;H+=d*v
       e=min(Q[2]-Q[0]-Q[1],0)
       Y.append((M+1440*(Q[0]+e),H+1440*(Q[1]+e)))
    return [[(1<<i)*w[i-1]+sum((1<<j)*w[j] for j in range(i,k)) for i in range(1,k+1)] for w in zip(*Y)]
for k in (16,17):
 for T in range(k+1,6*k-1):
    M,H=eig(k,T); d=T-k
    if T<=2*k:
       assert [i for i,v in enumerate(M,1) if v>0]==list(range(1,d))
       assert [i for i,v in enumerate(H,1) if v>0]==list(range(1,d-1))+[d]
       assert min(M+H)>=0
    elif T==2*k+2:
       assert min(M)>0 and min(H[:-1])>0 and H[-1]==0
    elif T in (2*k+1,6*k-2):
       print(k,T,min(M),min(H))
    else:
       assert min(M+H)>0
 print("k",k,"passed")
