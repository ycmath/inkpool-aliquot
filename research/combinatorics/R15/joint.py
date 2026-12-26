"""Integer proof of the spectral and compatibility tables."""
import json,sys
from itertools import combinations,product
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
if not __debug__: raise RuntimeError('Assertions must be enabled')
sys.path.insert(0,str(Path(__file__).resolve().parent/'base'))
from cross import chi,fwht
from extensions import rref
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mul(a,b):return [x*y for x,y in zip(a,b)]
def trans(A):return list(zip(*A))
def apply(A,v):return [dot(row,v) for row in A]
def J(P,j):return [[chi(i,x) for x in P]for i in range(512) if i.bit_count()==j]
def typeid(r):return {(9,'K33'):3,(5,'K33'):1,(3,'K33'):2,(3,'prism'):4,(1,'prism'):5}[len(r["halves"]),r['graph']]
records=json.loads((Path(__file__).resolve().parent/'base/ext.json').read_text())
def read(r):
 B,O=r['B'],r['odd']
 U=[[1-2*int(x in neg)for x in O] for neg in r['axes_negative']]
 return B,O,U
def psd(D):
 assert D==[list(v) for v in zip(*D)]
 prev=1; rk=0
 while D:
  i=max(range(len(D)),key=lambda j:D[j][j])
  if D[i][i]<=0:
   assert all(x==0 for v in D for x in v);break
  D[0],D[i]=D[i],D[0]
  for v in D:v[0],v[i]=v[i],v[0]
  a,*u=D[0]
  D=[[divexact(a*x-b*c,prev)for x,b in zip(row[1:],u)]for row,c in zip(D[1:],u)]
  prev=a;rk+=1
 return rk
def divexact(x,y):
 v,r=divmod(x,y);assert not r;return v
def spectral(P):
 low=J(P,0)+J(P,1)+J(P,2);high=J(P,3)
 assert len(low)==46 and len(high)==84
 assert all(dot(v,w)==128*(i==j) for i,v in enumerate(low) for j,w in enumerate(low))
 M=[[dot(v,w)for w in low]for v in high]
 D=[[2*128**2*int(i==j)-128*dot(v,w)+dot(M[i],M[j])
    for j,w in enumerate(high)] for i,v in enumerate(high)]
 return low,high,psd(D)
def test(r):
 B,O,U=read(r);P=B+B+O;d=len(U);kind=typeid(r)
 low,high,rk=spectral(P)
 A=[v[:16]for v in low]; C=[v[32:]for v in low]
 assert all(dot(x,y)==48*int(i==j)-2 for i,x in enumerate(trans(A))for j,y in enumerate(trans(A)))
 assert all(dot(u,v)==96*int(i==j)for i,u in enumerate(U)for j,v in enumerate(U))
 edges=[]; non=[]
 for i,j in combinations(range(d),2):
  p=mul(U[i],U[j]);w=apply(C,p)
  assert w[0]==0
  s=apply(trans(A),w)
  assert sum(s)==0
  h=[48*x-y for x,y in zip(w,apply(A,s))]
  if not any(h):
   b=[divexact(-x,96) for x in s]
   assert all(abs(x)==1 for x in b)
   assert apply(trans(C),apply(A,b))==[-16*x for x in p]
   g=b+b+p
   assert not any(apply(low,g))
   z=apply(high,g)
   l=F(dot(z,z),128**2)
   assert l in (1,F(7,4))
   y=apply(trans(high),z)
   residual=[128*a-c for a,c in zip(y,apply(trans(low),apply(low,y)))]
   assert residual==[128**2*l*x for x in g]
   edges.append((i,j,int(l*4),b))
  else:
   assert not any(apply(trans(A),h))
   f=apply(trans(C),h)
   groups=mul(f,p)
   assert Counter(groups)=={-2048:32,2048:32,4096:32}
   for z in set(groups):
    for j0 in (i,j):
     assert apply(U,[a*int(t==z) for a,t in zip(U[j0],groups)])==[32*int(k==j0)for k in range(d)]
   non.append((i,j))
 deg=Counter(k for i,j,w,b in edges for k in (i,j))
 counts=Counter(w for _,_,w,b in edges)
 assert all(deg[k]==(5 if kind==3 else 1)for k in range(d))
 assert (counts[7],counts[4])=={1:(2,1),2:(1,0),3:(6,9),4:(0,3),5:(0,1)}[kind]
 if kind==3:
  heavy=[(i,j) for i,j,w,_ in edges if w==7]
  T=[s for s in combinations(range(6),3)if all(e in heavy for e in combinations(s,2))]
  assert len(T)==2 and len(set(T[0]+T[1]))==6
 return dict(kind=kind,rank=rk,edges=edges,nonedges=non)
def inequalities():
 assert 2*F(3,8)**2+4*F(1,12)**2<F(1,3)
 assert F(3,8)+F(23,24)==F(4,3)
 # First interval at b=1 decreases, second increases. At b=1/2 use A<=1/2.
 assert F(33,16)-F(1,3)**2<2 and F(3,2)-2*F(1,2)>0
 assert F(3,2)*(1+F(1,2))-F(1,2)**2==2
 # Last interval is separately convex. The other corner checks are additional tests.
 for L,R,A in [(F(1,3),F(3,8),lambda x:F(3,8)),(F(3,8),F(1,2),lambda x:x),(F(1,2),F(1),lambda x:x*x+(1-x)**2)]:
  for a,b in product((L,R),(F(1,2),F(1))):
   u=F(3,2)*(A(a)+b*b+(1-b)**2)-(a+b-1)**2
   assert u<=2 and (u!=2 or (max(a,b)==1 and min(a,b) in (F(1,2),1)))
if __name__=='__main__':
 inequalities()
 results=[test(r)for r in records]
 assert len(results)==26
 print('rooted cases',Counter((a['kind'],a['rank'])for a in results),file=sys.stderr)
 print(json.dumps(results,separators=(',',':')))
