"""Optional discovery of seven-coordinate projections and rational witnesses."""
from census import *
def raw(h,k,a,b):
 ee,_=edges(h,k)
 f=[i for i,x in enumerate(h) if x.bit_count()==5]
 g=[i for i,x in enumerate(k) if x.bit_count()==5]
 P=[set(zip(f,q))for q in permutations(g) if set(zip(f,q))<=set(ee)]
 S=set.union(*P)
 return [(s,t)for s,t in product(range(8),repeat=2) if all(sign(i,s)*(-1 if a and i==f[0]else 1)+sign(j,t)*(-1 if b and j==g[0]else 1)>=0 for i,j in S)]
def refine(h,k,pool):
 if not pool:return []
 A=Matrix([row(i,j,pool) for v,i,j in next(blocks(h,k))[1] if 0<v.bit_count()<=4])
 T=A.nullspace()
 if not T:return []
 U=Matrix.hstack(*T)
 R=rays(set(primitive(v) for v in U.tolist() if any(v)))
 W=[list(U*Matrix(v))for v in R]
 return [p for i,p in enumerate(pool) if any(w[i] for w in W)]
def space(h,k,pool):
 for c,data in blocks(h,k):
  A=Matrix([row(i,j,pool)for v,i,j in data if 0<v.bit_count()<=4])
  T=A.nullspace()
  if T:yield c,[primitive(v)for v in T],data
def find_proj(h,k,pool):
 supp=[]
 for c,T,data in space(h,k,pool):
  for a,i,j in data:
   if a.bit_count()<5:continue
   Z=row(i,j,pool)
   if any(sum(x*y for x,y in zip(Z,z))for z in T):supp.append(a)
 return [m for m in range(1024)if m.bit_count()==7 and all(a&~m for a in supp)]

import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
from itertools import chain
def locate(B):
    h,k=span(BASE),span(B)
    P=[set(find_proj(h,k,refine(h,k,raw(h,k,a,b))))for a,b in [(0,0),(1,0),(0,1)]]
    return B,min(set.intersection(*P))
D=list(product(range(8),repeat=2))
walsh=np.array([row(i,j,D)for i,j in D],dtype=np.int64)
def solve(T,z):
    R=linprog([1]+[0]*(len(T)-1),A_ub=-T.T,b_ub=-z,bounds=(None,None),method='highs-ds',
              options={'threads':1})
    assert R.success
    q=[Q(float(v)).limit_denominator(100000)for v in R.x]
    den=lcm(*(t.denominator for t in q))
    a=[int(den*t)for t in q]
    assert sum(map(abs,a))*20+den<2**62
    assert all(np.array(a)@T>=den*z)
    return [den,a[0],[[i,j]for i,j in enumerate(a[1:])if j]]
def fit(BJ):
    B,J=BJ
    h,k=span(BASE),span(B)
    S=[h[i]^k[j] for i,j in D]
    low=lambda q: [i for i,v in enumerate(S) if 0<(v^q).bit_count()<=4]
    res=[]
    for a,b in [(0,0),(0,1),(1,0),(1,1)]:
        d=4*walsh[0].copy()
        for l,r in [(h,a),(k,b)]:
            for i,v in enumerate(five(l)):
                d-=(1-2*int(i==0 and r))*walsh[S.index(v)]
        A=np.vstack([d,walsh[low(0)]])
        if a*b:
            res.append(solve(A,np.ones(64,dtype=np.int64)))
            continue
        ans=[]
        for q in range(1024):
            if q&~J or q.bit_count()<5:continue
            W=walsh[low(q)]
            ans.append(solve(np.block([[A,A],[W,-W]]),np.repeat([1,-1],64)))
        res.append(ans)
    return [B,J,res]
if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    args=[r['basis']for r in map(json.loads,open(sys.argv[1]))]
    with Pool(4)as p:
        for result in p.imap(fit,p.map(locate,args)):
            print(json.dumps(result,separators=(',',':')),flush=True)

