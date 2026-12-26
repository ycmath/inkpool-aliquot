import sympy as sp
from functools import cache
from math import factorial
from itertools import combinations
m=sp.Symbol('m')
r=range(4); E=list(combinations(r,2))
p=sp.symbols('a b c d e f')
w=sp.Symbol('w')
z=sp.symbols('s t u v')
X=[0]*16
X[0]=m
for ij,P in zip(E,p):X[sum(1<<i for i in ij)]=P
for i in r:X[15-(1<<i)]=z[i]
X[15]=w
@cache
def rec(D):
 if not D:return 1
 b=D&-D; rest=D-b;t=rest
 ans=0
 while True:
  L=t+b
  n=t.bit_count()
  ix=0
  for i in r:
   if (L>>(2*i))&3 in (1,2): ix+=1<<i
  if X[ix]!=0:ans+=(-1)**n*factorial(n)*2*X[ix]*rec(rest-t)
  if not t:break
  t=(t-1)&rest
 return sp.expand(ans)
def R(t):
 return rec(sum(3<<(2*x) for x in t))/(-4)**len(t)

from math import comb
from itertools import product
from fractions import Fraction
import json

def mixed(t):
 return sp.expand(sum(sp.rf(-sp.Rational(3,2),t-k)*sp.ff(m-k,t-k)*R(U)
                   for k in range(t+1) for U in combinations(range(t),k)))
C=sp.Matrix(4,4,lambda i,j:X[(1<<i)^(1<<j)])
assert sp.expand(mixed(3)-C[:3,:3].det()/2+z[3]**2)==0
J=4*mixed(4)
pairings=[(p[i],p[5-i]) for i in range(3)]
Z=(4*m+6)*sum(x*x for x in z)-8*sum(P*z[i]*z[j] for P,(i,j) in zip(p,E))
rhs=-2*C.det()+Z
for c,d in pairings:
 rhs+=3*(m*m-c*c)*(m*m-d*d)-12*(m**3-m*(c**2+d**2)+c*d*w)+6*(m*m-c*c-d*d+w*w)
assert sp.expand(J-rhs)==0
@cache
def Q(l):
 if l==0:return 1
 return -2*m*sum(comb(l-1,k-1)*factorial(2*k-1)*Q(l-k) for k in range(1,l+1))
def H(t,k):
 return sum(comb(k,i)*comb(k-i,j)*sp.rf(t,2*i)*sp.rf(t,2*j)*Q(k-i-j)
            for i in range(k+1) for j in range(k-i+1))
def B(t,r):
 return sp.expand(sum(comb(r,k)*sp.Rational(-1,4)**k*H(t,k)*sp.ff(m-t-k,r-k)*
                      sp.ff(m-t-k-sp.Rational(1,2),r-k) for k in range(r+1)))
def shift(poly):
 return [str(v) for v in sp.Poly(poly.subs(m,m+32),m).all_coeffs()]
assert sp.expand(B(5,2)-225-m*(m-10)*(2*m*m-24*m+71)/2)==0
assert [(-1)**t*Fraction(factorial(t-1)**2,2**(t-1)) for t in range(5,9)]==[-36,450,-8100,198450]
assert 2**11*factorial(4)**2*factorial(5)==2160*4**8
diff=36*B(5,3)-1125*B(6,2)-4860*B(7,1)-110160*m
assert all(Fraction(v)>0 for s in [B(t,8-t) for t in range(5,9)]+[diff] for v in shift(s))
res=dict(seed=None,identity_four="zero residual",identity_three="zero residual",nonzero_terms=len(sp.Poly(J).terms()),B={f'{t},{s-t}':str(B(t,s-t)) for s in range(5,9) for t in range(5,s+1)},diff_m_plus_32=shift(diff))
print(json.dumps(res,indent=2))

