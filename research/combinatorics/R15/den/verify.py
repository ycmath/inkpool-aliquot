"""python3 verify.py, no random seed. Arithmetic checks for N=192."""
from math import comb
from fractions import Fraction as Q
assert __debug__
d=lambda j:(j-3)*(j-4)*(j-6)*(j-7)
assert sum(comb(9,j)*d(j) for j in range(10))*56==512*d(0)
assert 2*40*216>255*64
for m in (64,32):
 assert [(w,1<<j)for w in range(m,3*m//2)for j in range(10)if w*(512-w)==m*(512-(1<<j))]==[(m,m)]
for p in (1,2,3):
 for pi in (-1,1):
  for h in range(-298,19-8*p,4):
   assert 16*p<=36-24*pi-4*(1+pi)*h+h*h+16*pi*p
   assert 32*p<=76+16*pi-8*(1+pi)*h+h*h
for c in range(1,7):
 for V in range(0,110,2):
  assert min(432-120*c+32*c*c+4*V,456-80*c+8*c*c-2*V)-4*c*c<=364
left=[]
for R in (32,48):
 for V in range(4,110,2):
  for s in range(V+1):
   if s==1 or (s==0 and V%8!=4):continue
   if min(352-R+8*V,426-Q(3*R,4)-Q(5*V,2))-4*s>364:
    left.append((R,V,s))
    assert 384-R+4*((96-8*V)//6)-4*s<=364
print("Nine-sign exceptional cases",left)
assert left==[(32,8,2),(32,8,3),(32,8,4),(32,10,2),(32,10,3),(32,12,0)]
assert 2*30+4*Q(144,11)>72
for i in (0,6,8,10):
 x=11-2*i+1
 assert Q(3*x*x,16)=={0:27,6:0,8:3,10:12}[i]
print("Denominator 192 arithmetic verified")
