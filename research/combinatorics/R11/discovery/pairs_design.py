from fractions import Fraction as Q
from itertools import product
from math import comb,prod
from scipy.optimize import linprog
def K(n,i,x):return Q(sum((-1)**k*comb(x,k)*comb(n-x,i-k) for k in range(i+1)),comb(n,i))
def solve(n,t,r,i,kind='free'):
 ns=[i,t-i,r-i,n-t-r+i]; idx=list(product(*(range(s+1)for s in ns)))
 dist=[x for x in idx if (x[0]+x[1])%2==1 and (kind!='aware' or (x[0]+x[2])%2==0)]
 T=lambda x:t+sum(x)-2*(x[0]+x[1])
 U=lambda x:t+r-2*i+sum(x)-2*(x[1]+x[2])
 inds=[x for x in idx if 1<=sum(x)<=4 and T(x)>4 and (kind!='aware' or U(x)>4)]
 row=lambda y:[prod(K(s,a,b)for s,a,b in zip(ns,y,x))for x in dist]
 A=[row(y) for y in inds];b=[1]*len(A)
 cost=[(x[0]+x[2])%2 for x in dist]
 if kind=='aware':cost=[1]*len(dist)
 if kind=='min':
  A+=[[1]*len(dist)];b+=[11 if n==9 or t<=6 else 15]
 z=linprog(cost,A_eq=A,b_eq=b)
 if not z.success:return 'ERR'
 m=[Q(float(a)).limit_denominator(999999) for a in z.x]

 dual=[Q(float(v)).limit_denominator(999999) for v in z.eqlin.marginals]
 assert all(q>=0 for q in m)
 assert all(sum(v*w for v,w in zip(a,m))==rhs for a,rhs in zip(A,b))
 assert all(sum(v*w for v,w in zip(a,dual))<=d for a,d in zip(zip(*A),cost))
 assert sum(d*w for d,w in zip(cost,m))==sum(a*w for a,w in zip(b,dual))
 fmt=lambda ind,v:[[*x,str(w)] for x,w in zip(ind,v) if w]
 return dict(n=n,t=t,r=r,i=i,kind=kind,K=fmt(dist,m),dual=fmt(inds,dual),mu=str(dual[-1]) if kind=='min' else "0")
import json
for n in (9,10):
 for t in range(5,n+1):
  for r in range(5,n+1):
   for i in range(max(0,t+r-n),min(r,t,(r+t-5)//2)+1):
    for kind in ('free','min','aware'):
     print(json.dumps(solve(n,t,r,i,kind)))
