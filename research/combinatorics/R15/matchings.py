"""Folded matchings and independent distance check of the extension examples."""
from collections import Counter
from math import comb,factorial
from fractions import Fraction as Q
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
D=(1,2,4,8,15)
def matching(S):
 if not S:yield ();return
 x=min(S)
 for j,d in enumerate(D):
  y=x^d
  if y in S:
   for t in matching(S-{x,y}):yield ((x,y,j),)+t
def f(x,i):return 1-2*((x&i).bit_count()%2)
def main():
 P=list(matching(set(range(16))))
 assert len(set(P))==len(P)==705
 hist=Counter()
 for T in P:
  A=Counter(j for _,_,j in T)
  hist[tuple(sorted(A[j]for j in range(5)))]+=1
  assert sorted(z for x,y,_ in T for z in (x,y))==list(range(16))
  totals=[0]*32;weights=Counter()
  for x,y,j in T:
   Y=[x,x^31,y,y^31]
   g=[sum(f(z,i)for z in Y)//4 for i in range(32)]
   assert all(4*g[i]==sum(f(z,i)for z in Y) for i in range(32))
   assert g==[f(x,i)*int(i.bit_count()%2==0 and not (i>>j&1))for i in range(32)]
   totals=[t+u for t,u in zip(totals,g)]
   for i in range(32):
    if i.bit_count()==2:weights[i]+=g[i]**2
  assert totals==[8]+[0]*31 and sum(weights.values())==48
  for j in range(5):
   assert sum(v for i,v in weights.items() if not(i>>j&1))==24+3*A[j]
 assert hist=={(0,0,0,0,8):5,(0,0,0,2,6):80,(0,0,0,4,4):60,(0,0,2,2,4):360,(0,2,2,2,2):200}
 for h,count in sorted(hist.items()):print(h,count)
 print('labeled optima, m=5',len(P)*factorial(8))
 for n in range(2,5):
  counts=factorial(8)//factorial(8//2**(n-1))**(2**(n-1))
  print('m',n,'V5',42+5*comb(n,2),'labeled optima',counts)
 for m in (5,6):
  assert all(sum(f(x,i) for i in range(1<<m) if i.bit_count()==2)==((m-2*x.bit_count())**2-m)//2 for x in range(1<<m))
 lines=(Path(__file__).resolve().parent/'checks/chain.out').read_text().splitlines()[-8:]
 cells=[list(map(int,s.split()))for s in lines]
 assert all(len(c)==16 for c in cells)
 for m in (2,3,4,5,6):
  words=[]
  for k,B in enumerate(cells):
   if m<=4:
    a=k%(1<<(m-1));Y=[a,a^((1<<m)-1)]
   else:
    x,y,j=P[-1][k]
    Y=[x,x^31,y,y^31]
    if m==6:Y=[z+32*(z.bit_count()%2)for z in Y]
   words.extend(x+(y<<15)for x in B for y in Y)
  hist=Counter((x^y).bit_count()for x in words for y in words);n=15+m
  def v(k):
   return sum(c*sum((-1)**i*comb(d,i)*comb(n-d,k-i) for i in range(k+1))for d,c in hist.items())/Q(len(words)**2)
  assert all(v(k)==0 for k in range(1,5))
  assert v(5)=={2:47,3:57,4:72,5:72,6:77}[m]
  print('distance check',n,len(words),v(5))
if __name__=='__main__':main()
