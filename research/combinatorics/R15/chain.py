"""Continuation checks. All support rows have multiplicity one after the first addition."""
from joint import *
from math import prod
from functools import lru_cache
def lowrank(X):
 # row-reduction modulo 101, stop as soon as the columns span all 128 dimensions
 piv={}
 for k in range(4):
  for S in combinations(range(len(X)),k):
   z=term(X,S)
   for j,v in piv.items():
    if z[j]:
     h=z[j];z=[(x-h*y)%101 for x,y in zip(z,v)]
   if any(z):
    j=next(i for i,x in enumerate(z)if x)
    h=pow(z[j],-1,101);piv[j]=[(h*x)%101 for x in z]
    if len(piv)==128:return 128
 return len(piv)
def term(X,S):
 t=[1]*128
 for j in S:t=mul(t,X[j])
 return t
def pack(x):return sum((b<0)<<j for j,b in enumerate(x))
def check4(X):
 assert all(not sum(term(X,T))for k in range(1,5)for T in combinations(range(len(X)),k))
 assert len(set(trans(X)))==128
def value(X):
 a=sum(sum(term(X,S))**2 for S in combinations(range(len(X)),5))
 return divexact(4*a,128**2)
def next_block(X):
 rows=trans(X)
 assert all(Counter(dot(u,v)for v in rows)=={15:1,3:70,-1:15,-5:42}for u in rows)
 cells=sorted(set(tuple(j for j,v in enumerate(rows)if dot(u,v) in (15,-1)) for u in rows))
 assert len(cells)==8 and all(len(c)==16 for c in cells)
 assert sorted(sum(map(list,cells),[]))==list(range(128))
 for k in (1,2,3):
  W=[[sum(y[i]for i in c)for c in cells]for S in combinations(range(15),k)for y in [term(X,S)]]
  if k<=2:assert not any(map(any,W))
  else:
   assert all(dot(u,v)==10240*int(i==j)-1280 for i,u in enumerate(trans(W))for j,v in enumerate(trans(W)))
 return cells
def run():
 tabs=json.loads((Path(__file__).resolve().parent/'checks/joint.json').read_text())
 pairs=Counter()
 for r,a in zip(records,tabs,strict=True):
  B,O,U=read(r);L=J(B+B+O,1);axes=[]
  for i,j,w,b in a['edges']:
   X=L+[[1]*16+[-1]*16+U[i],b+[-t for t in b]+U[j]]
   check4(X)
   if a['kind']!=3:
    assert lowrank(X)==128 and value(X)==21+w
    pairs[a['kind'],w]+=1
  if a['kind']==3:
   V=[[1]*16]+[b for i,j,w,b in a['edges']if i==0]
   assert all(mul(V[i],V[j])==b for i,j,w,b in a['edges'])
   M=L+[b+[-t for t in b]+u for b,u in zip(V,U)]
 print('Terminal 11-column arrays, rooted multiplicities (type, 4 lambda):', sorted(pairs.items()))
 check4(M)
 cells=next_block(M)
 C=Counter()
 for m in range(2,7):
  for S in combinations(range(9,15),m):
   X=M[:9]+[M[i]for i in S]
   k=6-m
   U=[M[i]for i in range(9,15)if i not in S]
   assert lowrank(X)==128-k
   # orthogonal omitted signs annihilate all <=3 products as check4(M) holds
   feats=[term(X,s)for s in combinations(range(len(X)),4)]
   HU=[apply(feats,u)for u in U]
   assert all(not dot(a,b)for a,b in combinations(HU,2))
   inc=tuple(sorted(divexact(4*dot(a,a),128**2)for a in HU))
   C[m,value(X),inc]+=1
 for k,v in sorted(C.items()):print(k,'count',v)
 assert C=={(2,25,(19,19,19,19)):9,(2,28,(16,16,16,20)):6,(3,44,(28,28,28)):18,(3,48,(24,24,24)):2,
            (4,72,(40,40)):15,(5,112,(56,)):6,(6,168,()):1}
 return M,cells
if __name__=='__main__':
 M,cells=run()
 rows=trans(M)
 print('15-bit support grouped by orthogonal frames, 0-based decimal bitmasks')
 for c in cells:print(*[pack(rows[i])for i in c])

