"""Finite part of the local variance lemma. Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import combinations as sub, permutations, product
from math import prod,gcd
from collections import Counter
if not __debug__: raise RuntimeError('enable assertions')
V=range(6); E=list(sub(V,2)); J=range(15)
def edges(a):return tuple(E.index(e) for e in sub(a,2))
T=[edges(a) for a in sub(V,3)]
Q=[edges(a) for a in sub(V,4)]
G0=F(63,17)
C=edges(range(4)); K=C+(14,)
perms=[tuple(E.index(tuple(sorted((p[i],p[j]))))for i,j in E)for p in permutations(V)]
def folded(s):
 return [tuple(y[i]*y[j] for i,j in E) for y in product((1,-1),repeat=6) if y[0]==1 and prod(y)==s]
P=folded(1);N=folded(-1)
def vertices():
 for y in P[1:]: yield 2,tuple(1+x for x in y)
 for A in sub(P[1:]+N,3):yield 4,tuple(1+sum(x) for x in zip(*A))
 for A in sub(P[1:],2):yield 3,tuple(1+sum(x) for x in zip(*A))
 for b in range(4,17):
  for A in sub(N,b):
   yield 2*(b-1),tuple(b-2+sum(x) for x in zip(*A))
def orbits():
 raw=kept=0
 S=set()
 for d,w in vertices():
  raw+=1
  if 17*sum(i*i for i in w)<=63*d*d:continue
  kept+=1
  h=gcd(d,*w)
  S.add((d//h,tuple(abs(i)//h for i in w)))
 print("raw kept distinct",raw,kept,len(S))
 for d,w in sorted(S):
  if (d,w) not in S:continue
  S.difference_update((d,tuple(w[i] for i in p)) for p in perms)
  yield d,w
 assert not S and raw==69454
def binary():
 # Rows missing 0..5 use these edges and six distinct residual triples
 picked=[(2,3),(0,3),(0,1),(1,2),(0,2),(1,3)]
 assert sorted(picked)==list(sub(range(4),2))
 triples=[set(V)-{i}-set(e) for i,e in enumerate(picked)]
 assert all(len(t)==3 for t in triples) and len(set(map(frozenset,triples)))==6
 def cost(A):
  return sum(set(A).isdisjoint(t) for t in T+Q) + F(2,3)*len(set(C)-set(A))
 U=[max(map(cost,sub(K,j))) for j in range(8)]
 print("binary costs",*U)
 cut=max(U[j]+(U[i]-U[j])*(1-(G0-i)/(j-i))**2 for i in range(4) for j in range(4,8))
 print("binary cut",cut)
 assert cut+4*G0<28 and max(U[j]+4*j for j in range(4,8))==28
def normalize(seq):
 A=list(seq);s=sum(A)
 return [F(x,s) if s else F(1,len(A)) for x in A]
def matrix(w):
 weight={t:F(1) for t in T}
 for q in Q:
  A=[t for t in T if set(t)<=set(q)]
  for t,a in zip(A,normalize(sum(w[i] for i in t)**6 for t in A)):
   weight[t]+=a
 D=[[F(2*(i==j),11) for i in J]for j in J]
 for t in T:
  use_zero=min(w[i] for i in t)==0
  p=normalize(int(w[i]==0) if use_zero else F(1,w[i]**2) for i in t)
  for i,a in zip(t,p):
   r=weight[t]*a
   D[i][i]-=r
   for j in t:
    if i!=j:
     D[i][j]+=r/2
     D[j][i]+=r/2
 assert sum(map(sum,D))==35+F(30,11)
 return D
def certify(v,D,lam):
 # x=t v + Bz. Work in homogeneous coordinates (z_1,...,z_14,t,1).
 k=v.index(max(v))
 H=sum(i*i for i in v)
 b=[[F(i==j)-(v[j]/v[k] if i==k else 0) for i in J]for j in J if j!=k]
 A=b+[v,[-1]*15]
 R=range(16)
 Y=[[sum(a[i]*D[i][j] for i in J if a[i]) for j in J]for a in A]
 W=[[sum(Y[m][i]*A[n][i] for i in J if A[n][i]) for n in R]for m in R]
 for i in J:
  for j in J: W[i][j]-=lam*sum(x*y for x,y in zip(A[i],A[j]))
 W[14][15]+=(4+lam)*H/2
 W[15][14]+=(4+lam)*H/2
 for k in range(14):
  if W[k][k]>=0:return None
  for i in range(k+1,16):
   r=W[i][k]/W[k][k]
   for j in range(i,16):
    W[i][j]-=r*W[k][j]
    W[j][i]=W[i][j]
 a,b,c=W[14][14],2*W[14][15],W[15][15]
 t=G0/H
 ends=[t,F(1)]
 if a<0 and t< -b/(2*a)<1:ends.append(-b/(2*a))
 return max(a*z*z+b*z+c for z in ends)
def main():
 binary()
 counts=Counter()
 top=F(0)
 for d,w in orbits():
  if d==1 and any(all(not w[p[j]] for j in J if j not in K) for p in perms):
   counts['binary']+=1
   continue
  D=matrix(w);v=[F(x,d) for x in w]
  opt=[]
  for lam in map(F,['1/100','1/8','1/2','1','3/2','2','5/2','3','4','5','6']):
   r=certify(v,D,lam)
   if r is not None:opt.append((r,lam))
  r,lam=min(opt)
  assert r<28,(d,w,r)
  counts[str(lam)]+=1
  top=max(top,r)
  print("certificate",d,*w,"lambda",lam,"bound_ceil_1e6",-((-r*10**6)//1))
 print("multiplicities",sorted(counts.items()))
 print("max bound",top, "ceiling 1e-6",-((-top*10**6)//1))
 assert counts['binary']==3 and sum(counts.values())==56
if __name__=='__main__':main()
