"""Exact checks for the ten-sign bound. Python 3.10+, no dependencies or sampling."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
if not __debug__: raise RuntimeError('Please enable assertions')
A=[(0,2,9),(0,4,8),(0,5,7),(0,6,10),(1,2,7),(1,3,5),(1,4,10),(1,8,9),(2,3,10),(2,4,5),(2,6,8),(3,4,9),(3,7,8),(4,6,7),(5,6,9),(5,8,10),(7,9,10)]
B=[(0,2,3),(0,4,5),(0,6,7),(0,8,9),(1,3,4),(1,5,6),(1,7,8),(1,2,9)]
for T in [A,B]:
    assert all(len(set(t))==3 and set(t)<=set(range(11)) for t in T)
    assert all(len(set(t)&set(s))<=1 for t,s in combinations(T,2))
assert len(A)==17 and len(B)==8 and all(len(set(t)&{0,1})==1 for t in B)
print('packing sizes',len(A),len(B))
def k(i,j):
    return sum((-1)**s*comb(j,s)*comb(11-j,i-s)for s in range(i+1))
M=[[k(i,j)for j in (0,6,8,10)]for i in range(4)]
assert M==[[1]*4,[11,-1,-5,-9],[55,-5,7,35],[165,5,5,-75]]
assert [c-5*b for a,b,c,d in zip(*M)]==[0,0,32,80]
assert [17*a+8*c-d-28*b for a,b,c,d in zip(*M)]==[-16,0,208,624]
print('distance rows',M)
d=Q(7,50);w0=Q(1,13)-d/2
for n in (32,):
 vals=[]
 for k in range(n):
  r=Q(k,n);R=r+Q(1,n);s=4*R-2*R*R
  from math import isqrt
  a=Q(isqrt(int(10**8*w0/(1-r/2))),10000)
  A=Q(39,100);C=Q(6);t=Q(16,5)
  def ub(z,w):
   v=d/2-z/4-(2+r/2)*w
   assert v>=0
   assert a*a<=w<=Q(19,100)**2 and 28*z+208*v+624*w>=16 and 0<=r<R<=1
   low=(w+a*Q(19,100))/(a+Q(19,100))
   return 5*z*(Q(10,3)+t)**2+32*(v+(Q(11,3)*v/A+A*s)/2)+80*((1+s)*w+(C*w+6*v/C)/2)+(32*v+80*w)*t**2-160*t*low
  zmax=(d/2*(1-r/2)-w0*(2+r/2))/((1-r/2)/4+Q(3,26)*(2+r/2))
  if zmax<0:continue
  val=max(ub(Q(0),w0/(1-r/2)),ub(Q(0),d/(4+r)),ub(zmax,(w0+3*zmax/26)/(1-r/2)))
  assert val<0
  vals.append((val,r))
 print("intervals",n,"largest upper bound",str(max(vals)[0]),"at",str(max(vals)[1]))
print('M10 strictly below',6-d)
