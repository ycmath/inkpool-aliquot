"""Optional reproduction of the search. The verifier does not import this program."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from scipy.optimize import linprog
import numpy as np
from fractions import Fraction as Q
import csv,json
from math import factorial
def pairs(L):
 if len(L)<=1:
    if not L:yield ()
    return
 for j in range(1,len(L)):
    for r in pairs(L[1:j]+L[j+1:]):yield ((1<<L[0])+(1<<L[j]),)+r
def f(n,mix=False):
 global ev,em,allp
 ev=[s for s in range(1,1<<n) if s.bit_count()%2==0]
 allp=list(pairs(list(range(n))))
 if mix:
    for k in range(2,n,2):allp.extend(p for sub in combinations(range(n),k) for p in pairs(sub))
 em=np.array([[int(all(s&t in (0,t)for t in M) and (s&sum(M))==s) for M in allp]+[1] for s in ev])
def parts(n,m):
 if not n:yield ()
 for t in range(1,min(n,m)+1):
    for rest in parts(n-t,t):yield (t,)+rest
def key(a):
 return ''.join(str(i) for i in sorted(Counter(a).values(),reverse=True))
def requests(shape):
 n=sum(shape);L=sum(([i]*u for i,u in enumerate(shape)),[])
 data={};qs=0
 for t in range(1,1<<n):
    U=[L[i] for i in range(n) if t>>i&1]
    for j in range(n):
       if not (t>>j)&1:continue
       if len(U)==1:continue
       hi,odd=E[n,key(U),U.count(L[j])]
       if len(U)%2:qs=max(qs,odd)
       v=t if len(U)%2==0 else t^(1<<j)
       data[v]=max(data.get(v,0),hi)
 return qs,[data[v] for v in ev]
if __name__=='__main__':
 E={(int(a['n']),a['shape'],int(a['drop'])):(int(a['max_sum']),int(a['moment_max'])) for a in csv.DictReader(open('run/envelopes.csv'))}
 answers={}
 for n in [2,4,6,8]:
    f(n,True);scale=factorial(n)
    hi=[E[n,str(s.bit_count()),s.bit_count()][0] for s in ev]
    for sh in sorted(parts(n,n),reverse=True):
       if len(sh)>comb(n,n//2)//2:continue
       qs,low=requests(sh)
       L=sum(([i]*u for i,u in enumerate(sh)),[])
       groups=defaultdict(list)
       for j,M in enumerate(allp):
           sig=tuple(sorted(tuple(L[i] for i in range(n) if x>>i&1) for x in M))
           groups[(len(M),) if sh[0]==1 else sig].append(j)
       G=list(groups.values())+[[len(allp)]]
       A=np.stack([em[:,ii].sum(axis=1) for ii in G],axis=1)
       cost=[len(ii) for ii in G]
       r=linprog(cost,np.vstack([A,-A]),hi+[-x for x in low],bounds=[(0,None)]*(len(G)-1)+[(qs,None)],method='highs')
       sk=''.join(str(x) for x in sh)
       if not r.success or r.fun>scale+1e-7:
          print('FAIL',sk,r.fun,qs,max(x-y for x,y in zip(low,hi)),flush=True);continue
       vals=[Q(0)]*(len(allp)+1)
       for y,ii in zip(r.x,G):
           for i in ii:vals[i]=Q(float(y)).limit_denominator(1000000)
       A=em
       assert all(x>=0 for x in vals) and vals[-1]>=qs
       assert sum(vals)<=scale
       for a,b,c in zip(A,low,hi):
           s=sum(x for x,y in zip(vals,a) if y)
           assert b<=s<=c,(b,s,c)
       weights={' '.join(str(t) for t in sorted(m)):str(v/scale) for m,v in zip(allp,vals) if v>0}
       answers[sk]=dict(open=str(vals[-1]/scale),routing=dict(sorted(weights.items())))
 assert len(answers)==38
 print(json.dumps(answers,indent=1))
