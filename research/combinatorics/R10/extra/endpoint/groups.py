import itertools
from functools import cache
from math import comb
@cache
def parts(n,b,h):
    if n==0:return [()]
    if n>b*h:return []
    return [(i,)+w for i in range(min(n,b),0,-1) for w in parts(n-i,i,h-1)]
def col(r,t):
 R=sum(r)
 e=sum(j*j for j in t)
 if any(sum(t[:k])>sum(min(i,k) for i in r) for k in range(1,r[0]+1)):return None
 score=0
 for k in range(1,r[0]+1):
    low=[i for i in r if i<k]
    l=0;ss=0;nc=0
    for j,d in enumerate(t,1):
      nc+=d
      c=min(nc,sum(min(i,j) for i in low))
      ss+=(c-l)*(c-l-1)
      l=c
    score+=e-R-ss
 return score
def run(m):
 N=m*m*(m-1)
 b=3*(m-2)
 def gap(q):return q*(b*N-4*q)
 lo,hi=0,2*N+1
 while m>=7 and lo+1<hi:
    q=(lo+hi)//2
    if gap(q)*4**m <= (4**m-comb(2*m,m))*b*N*N:lo=q
    else:hi=q
 qmax=min(lo if m>=7 else 2*N, N*(4**m-comb(2*m,m))*3*(m-1)//((2*m-3)*4**m))
 rmax=max(i for i in range(2*qmax//(m*m)+1) if m*m*i-2*i*i<=qmax)
 print("m",m,"Qmax numerator",qmax,"Rmax",rmax,flush=True)
 fset={}
 nrow=ncol=nt=0
 for R in range(2,rmax+1):
   for r in parts(R,m//2,m):
     if len(r)<2:continue
     U=sum(i*i for i in r)
     base=2*m*m*R-2*m*U+4*U-2*R*R
     emin=(base-qmax+m-1)//m
     if emin>min(m,2*len(r))*R:continue
     nrow+=1
     groups={}
     for t in parts(R,len(r),m):
       e=sum(i*i for i in t)
       if e+min(m-t[0],len(r))*R<emin:continue
       p=col(r,t)
       if p is None:continue
       k=(e,t[0]); groups[k]=min(p,groups.get(k,p)); ncol+=1
     for ((e,d),p),((f,j),u) in itertools.combinations_with_replacement(groups.items(),2):
       E=e+f
       if d+j>m or E<emin or (r[0]==1 and E==2*R*R):continue
       q=max(m*m*R-2*R*R,base-m*E+2*(p+u))
       if q>qmax:continue
       nt+=1
       fset.setdefault(r,[]).append(((e,d),(f,j),q))
 print("rows",nrow,"columns",ncol,"pairs",nt,flush=True)
 return fset
from collections import Counter
def matrices(r,t):
    # blocks of unchosen column degrees sharing the same initial bits, with mask
    loc=0;blocks=[]
    for d,n in sorted(Counter(t).items(),reverse=True):
       blocks.append((d,n,loc))
       loc+=n
    def visit(i,blocks,prefix):
       if i==len(r):
         if not blocks:yield prefix
         return
       def choose(z,left,nextblocks,row):
          if z==len(blocks):
            if left==0:yield from visit(i+1,nextblocks,prefix+(row,))
            return
          d,n,loc=blocks[z]
          for k in range(n if d==len(r)-i else 0,min(n,left)+1):
            rest=[]
            if d>=2 and k:rest.append((d-1,k,loc))
            if k<n:rest.append((d,n-k,loc+k))
            yield from choose(z+1,left-k,nextblocks+rest,row+(((1<<k)-1)<<loc))
       yield from choose(0,r[i],[],0)
    yield from visit(0,blocks,())
def generate(m):
   gg=run(m)
   count=0
   with open('groups%d.dat'%m,'w') as out:
     for r,V in gg.items():
       p={key:[] for i,j,q in V for key in (i,j)}
       for t in parts(sum(r),len(r),m):
          key=sum(d*d for d in t),t[0]
          if key in p:p[key].extend(matrices(r,t))
       for i,j,q in V:
          a,b=p[i],p[j]
          if not a or not b:continue
          count+=len(a)*len(b)
          print(*r,*([0]*(m-len(r))),len(a),len(b),file=out)
          for row in a+b:print(*row,file=out)
     print(-1,count,file=out)
   print("m",m,"pairs",count,flush=True)
if __name__=='__main__':
 for m in range(10,3,-1):generate(m)
