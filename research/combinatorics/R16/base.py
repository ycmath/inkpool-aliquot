"""Deterministic integer audit of the fixed base and exact constants in the note."""
from itertools import combinations
from collections import Counter
from math import comb
from fractions import Fraction as F
from pathlib import Path
if not __debug__: raise RuntimeError("enable assertions")
B=[list(map(int,s.split())) for s in Path(__file__).with_name("words.txt").read_text().splitlines()]
X=sum(B,[])
assert len(B)==8 and all(len(t)==16 for t in B)
assert len(set(X))==128 and min(X)>=0 and max(X)<(1<<15)
for i,b in enumerate(B):
 for x in b:
  for j,c in enumerate(B):
   hist=Counter(15-2*(x^y).bit_count() for y in c)
   assert hist==({15:1,-1:15} if i==j else {3:10,-5:6})
def total(m,rows):return sum(1-2*((m&x).bit_count()%2) for x in rows)
for k in range(1,6):
 masks=[sum(1<<i for i in s)for s in combinations(range(15),k)]
 e=F(sum(total(m,X)**2 for m in masks),128**2)
 print(k,len(masks),e)
 assert e==(42 if k==5 else 0)
 if k in (1,2):assert all(total(m,b)==0 for m in masks for b in B)
 if k==3:S=[[total(m,b) for m in masks] for b in B]
gram=[[sum(u*v for u,v in zip(a,b))for b in S]for a in S]
assert all(gram[i][j]==(8960 if i==j else -1280) for i in range(8)for j in range(8))
print("Gram",gram[0])
assert F(8*(8960+1280),128**2)==5
s=F(1,40);c=(2-s)/4;p=F(7,20);rho=F(1,7)+F(1,80)
assert 8*s<=F(1,5)<min(c*c,4*p*(c-p))
assert rho<F(4,25) and 32*s+164*F(4,25)<28
assert (F(2,5)*F(10,3)/(F(10,3)-F(2,5)))*F(4,10)==F(2,11)
assert 4*(F(63,17))+F(3528,289)<28
assert 4*(7-F(63,17))==7+F(5,3)*F(63,17)
print("endpoint",s,c,4*p*(c-p),rho,32*s+164*F(4,25))
print("base and rational constants OK")
