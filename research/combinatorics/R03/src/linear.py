from math import *
from functools import cache
def fall(n,r):return prod(n-i for i in range(r))
@cache
def F(p,q,d,l):
 m=d+l
 if p+q>m:return 0
 # number of d on positive B within A+, and d negative B within A-
 return factorial(p)**2*sum(comb(d,i)*comb(d,j)*comb(l,p-i)*comb(l,p-j)*fall(m-p+i-j,q)*fall(m-p-i+j,q) for i in range(p+1) for j in range(p+1))
def K(p,q,d,l):
 m=d+l
 return sum(comb(p,i)*comb(q,j)*(-1)**(p+q-i-j)*fall(m-i-j,p+q-i-j)*fall(m+1-i-j,p+q-i-j)*F(i,j,d,l) for i in range(p+1) for j in range(q+1))

from fractions import Fraction as Q
import json
# K restricted to two types has degree at most t, vanishes at d+l<t.
rows={}
for t in range(4,8):
 for p in range(1,t//2+1):
  row=[K(p,t-p,d,t-d) for d in range(t+1)]
  assert min(row)>=0
  rows[f'{t},{p}']=row
  for m in range(t+5):
   for d in range(m+1):
    assert K(p,t-p,d,m-d)==sum(comb(d,r)*comb(m-d,t-r)*row[r] for r in range(t+1))

D=[1,0]
for i in range(2,19):
 D.append((i-1)*(D[-1]+2560*D[-2]))
M={}
for t in range(5,10):
 value=0
 for j in range(2,t+1):
  w=prod(range(1,2*j,2))
  extra=ceil(1280*(Q(D[2*j],2560**j)-w))
  a=prod(abs(Q(3,2)-l) for l in range(t-j))
  value+=comb(t,j)*a/2**j*((32*j*(j-1)+2*j*(t-j)*(t+j-1))*w+4*j*extra)
 M[t]=ceil(value)
M[10]=104*10**3*2**10*factorial(10)
# A_r/A_t <= (1.01/m^2)^(t-r).
def charge(t,r):
 c=(1 if t<=7 else 8) if r==3 else 11
 return c*M[t]*Q(101,25600)**(t-r)/factorial(t-r)
def upper(r):
 return sum(charge(t,r) for t in range(5 if r==3 else 8,10))+charge(10,r)*Q(50,49)
assert upper(3)<Q(3,5) and upper(4)<Q(1,10)
assert 2*Q(11,10)**3*Q(11,7)*Q(101,25600)<Q(1,50)
assert Q(256,255)**2<=Q(101,100)
print(json.dumps({'K_two_types':rows,'M':M,'tail_at_3':str(upper(3)), 'tail_at_4':str(upper(4)), 'upper_millionths':[ceil(10**6*upper(r)) for r in [3,4]]},indent=2))
