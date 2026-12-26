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


 def dot(u,v):return sum(a*b for a,b in zip(u,v))
 ids=[tuple(sign(j,x) for j in BB) for x in sh]
 classes=sorted(set(ids))
 D=[[int(i==j) for i in ids] for j in classes]
 for test in ([0] if len(B)==3 else [0,1]):
  aa=[r+[0]*test for r in A]+([r+[-1]for r in D] if test else [])
  bb=b+([0]*len(D) if test else [])
  cc=[0]*len(sh)+[1] if test else [1]*len(sh)
  z=linprog(cc,A_eq=aa,b_eq=bb)
  assert z.success,z.message
  m=[F(float(a)).limit_denominator(100000000) for a in z.x]
  y=[F(float(a)).limit_denominator(100000000) for a in z.eqlin.marginals]
  ok=all(dot(v,m)==u for v,u in zip(aa,bb)) and all(dot(v,y)<=q for v,q in zip(zip(*aa),cc)) and dot(m,cc)==dot(bb,y)
  print(n,B,wt,len(sh),len(co),'cost',m[-1] if test else (sum(m)+1)/len(H),'ok',ok,'classes',list(map(str,[dot(v,m) for v in D])),'den',max(q.denominator for q in m),flush=True)
  assert ok and min(m)>=0
  if ok:
   import json
   obj=dict(n=n,B=B,kind=('max' if test else 'uniform'),K=[[*x,str(v)] for x,v in zip(sh,m) if v],Y=[[*a,str(v)] for a,v in zip(co,y) if v],extra=list(map(str,y[len(A):])),cost=str(m[-1] if test else (sum(m)+1)/len(H)))
   with open('packet/joint.jsonl','a') as file:file.write(json.dumps(obj)+'\n')
if __name__=='__main__':
 for n in (9,10):
  for i in range(3):
   if 10-i<=n:main(n,[31,31<<(5-i)])
 main(10,[127,127<<3])
 main(10,[937,818,964])
