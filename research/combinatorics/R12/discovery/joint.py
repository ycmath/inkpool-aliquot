from itertools import product
from math import prod,comb
from fractions import Fraction as F
from scipy.optimize import linprog
from functools import cache
@cache
def K(n,i,x):return F(sum((-1)**k*comb(x,k)*comb(n-x,i-k) for k in range(i+1)),comb(n,i))
def span(B):
 g=[0]
 for b in B:g+=[x^b for x in g]
 return sorted(g)
def main(n,B):
 N=n+1
 H=span([x|((x.bit_count()%2)<<n) for x in B])
 wt=sorted(x.bit_count()for x in H[1:])
 assert min(wt)>=6
 blocks=sorted(set(tuple(h>>i&1 for h in H[1:])for i in range(N)))
 sizes=[sum(tuple(h>>i&1 for h in H[1:])==b for i in range(N))for b in blocks]
 sets=list(product(*(range(s+1) for s in sizes)))
 BB=list(zip(*blocks))
 def row(a):return [prod(K(s,i,d)for s,i,d in zip(sizes,a,x))for x in sh]
 def sign(a,x):return (-1)**sum(i*d for i,d in zip(a,x))
 def high(a):
  return sum(a)>4 and sum(a)%2==0 and any(1<=sum(i if not v else s-i for v,s,i in zip(h,sizes,a))<=4 for h in BB)
 sh=[x for x in sets if any(sign(h,x)<0 for h in BB) and (tuple(s-i for s,i in zip(sizes,x))>=x)]
 co=[x for x in sets if high(x)]
 A=[row(y) for y in co];b=[-1]*len(A)

 z=linprog([1]*len(sh),A_eq=A,b_eq=b)
 if not z.success:print('infeasible',z.message);return
 m=[F(float(a)).limit_denominator(99999999) for a in z.x]
 y=[F(float(a)).limit_denominator(99999999) for a in z.eqlin.marginals]
 def dot(u,v):return sum(a*b for a,b in zip(u,v))
 ok=all(dot(v,m)==-1 for v in A) and all(dot(v,y)<=1 for v in zip(*A)) and sum(m)==-sum(y)
 print(n,B,wt,sizes,len(sh),len(co),'cost',(sum(m)+1)/len(H),'ok',ok,'den',max(v.denominator for v in m),flush=True)
 return sizes,sh,co,m,y
if __name__=='__main__':
 for n in (9,10):
  for i in range(3):
   if 10-i<=n: main(n,[31,31<<(5-i)])
 main(10,[937,818,964])
