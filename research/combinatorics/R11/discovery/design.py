from fractions import Fraction as Q
from math import comb
from scipy.optimize import linprog
def K(n,i,x):return Q(sum((-1)**k*comb(x,k)*comb(n-x,i-k) for k in range(i+1)),comb(n,i))
for n in [9,10]:
 for t in range(5,n+1):
  u=n-t
  dist=[(x,y) for x in range(1,t+1,2) for y in range(u+1)]
  roles=lambda d:[(i,j)for i in range(t+1) for j in range(u+1) if 1<=i+j<=d and t-i+j>d]
  row=lambda i,j:[K(t,i,x)*K(u,j,y) for x,y in dist]
  inds=roles(4);A=[row(i,j) for i,j in inds]
  z=linprog([1]*len(dist),A_eq=A,b_eq=[1]*len(A))
  if not z.success:print(n,t,z.message);continue
  m=[Q(float(q)).limit_denominator(99999) for q in z.x]
  val=lambda i,j:sum(a*b for a,b in zip(row(i,j),m))
  dual=[Q(float(v)).limit_denominator(99999) for v in z.eqlin.marginals]
  assert all(val(*ij)==1 for ij in inds) and all(v>=0 for v in m)
  assert all(sum(a*b for a,b in zip(col,dual))<=1 for col in zip(*A)) and sum(m)==sum(dual)
  fmt=lambda ind,v:[[i,j,str(q)] for (i,j),q in zip(ind,v) if q]
  import json
  print(json.dumps(dict(n=n,t=t,K=fmt(dist,m),dual=fmt(inds,dual))))
