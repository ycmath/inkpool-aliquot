from pathlib import Path
from itertools import product, combinations_with_replacement
from fractions import Fraction
from functools import reduce
from operator import xor

def sign(i,x):
 return (-1)**((i&x).bit_count()%2)

for n,g,S in [(9,[31,227],2),(10,[937,818,964],4)]:
 supp=[x for x in range(1<<n) if all(sign(i,x)==1 for i in g)]
 v=[sum(sign(i,x) for x in supp) for i in range(1<<n)]
 assert len(supp)==128 and all(t==0 for i,t in enumerate(v) if 1<=i.bit_count()<=4)
 assert sum(t*t for i,t in enumerate(v) if i.bit_count()==5)==S*128**2
 print('witness',n,len(supp),[(i,i.bit_count()) for i,t in enumerate(v) if i and t])
assert [Fraction((3+(-1)**j)*(4-2*j),8)+Fraction((3+5*(-1)**j)*(-1)**i,4) for i in (1,2,3) for j in range(5-i,5)]==[-4,-1,0,-2,0,-4]
def search(c,l):
 if len(c)<(1<<l)-1:return None
 if l==1:return (next(iter(c)),)
 for i in sorted(c):
  s=search({j for j in c if i<j<i^j and i^j in c},l-1)
  if s:return (i,)+s
 return None
def verify(b,coeff):
 # H = {(x, xor chosen b_i)}
 C=[0]
 for y in b:C.extend([x^y for x in C])
 c={i for i,h in enumerate(C) if i and (i.bit_count()+h.bit_count()<=4)}
 basis=search(c,len(b)-3)
 if basis:
  low={0}
  for i in basis:low=low|{j^i for j in low}
  assert len(low)==1<<(len(b)-3) and low-{0}<=c
  return 1
 den,A=coeff[b]
 assert den>0 and set(A)<=(c|{0}) and A[0]==den
 assert all(sum(z*sign(i,t) for i,z in A.items())>=16*den*(t==0) for t in range(128))
 return 0
coeff={}
for line in Path(__file__).with_name('lp.txt').read_text().splitlines():
 a=list(map(int,line.split()));coeff[tuple(a[:7])]=a[7],dict(zip(a[8::2],a[9::2]))
for n,k in [(9,7),(10,5)]:
 total=low=0
 for b in combinations_with_replacement(range(1<<(n-k)),k):
  total+=1;low+=verify(b,coeff)
 print('n',n,'k',k,'total',total,'subspaces',low,'inequalities',total-low)
