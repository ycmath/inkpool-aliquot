import itertools
from functools import cache
from math import comb
@cache
def parts(n,b,h):
    if n==0:return [()]
    if n>b*h:return []
    return [(i,)+w for i in range(min(n,b),0,-1) for w in parts(n-i,i,h-1)]
def valid(m,r):
   w=0;cost=[]
   for i,j in itertools.combinations(r,2):
      x=m-i;y=m-j
      a=9*(m-2)**2*m*m*(x-1)*(y-2)-96*(m-1)*(m-2)*x*y
      def H(i,j):return (m-i)*(m-j)-(m-i-j)
      def loss(k):return k*(4*H(i,j)*(m-k)+3*(m-i-(i==1))*H(j,k)+3*(m-j-(j==1))*H(i,k))
      a-=m*m*(sum(map(loss,r))-loss(i)-loss(j))
      w+=a*i*j*2
      cost.extend([a]*(2*j))
   l=[w]
   for j in sorted(cost,reverse=True):l.append(l[-1]-j)
   return l if min(l)<=0 else []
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
 D=6*m*(m-1)*(m-2)*(m-3)
 def gap(q):return q*(b*N-4*q)
 lo,hi=0,2*N+1
 while lo+1<hi:
    q=(lo+hi)//2
    if gap(q)*4**m <= (4**m-comb(2*m,m))*b*N*N:lo=q
    else:hi=q
 qmax=lo
 rmax=max(i for i in range(2*qmax//(m*m)+1) if m*m*i-2*i*i<=qmax)
 print("m",m,"Qmax numerator",qmax,"Rmax",rmax,flush=True)
 assert rmax<=m+1
 nrow=ncol=nt=fail=0
 for R in range(2,rmax+1):
   for r in parts(R,m//2,m):
     if len(r)<2:continue
     U=sum(i*i for i in r)
     base=2*m*m*R-2*m*U+4*U-2*R*R
     emin=(base-qmax+m-1)//m
     if emin>min(m,2*len(r))*R:continue
     w=valid(m,r)
     if not w:continue
     nrow+=1
     groups={}
     for t in parts(R,len(r),m):
       e=sum(i*i for i in t)
       if e+min(m-t[0],len(r))*R<emin:continue
       p=col(r,t)
       if p is None:continue
       B=R*R+R-U-e
       h=(m-R)*(D//m)+B*(3*(m-2)-R+2)*(m-3)
       g=0
       for d in t:
         n=R-d
         g+=d*max(0,6*(m-1-n)*(m-2)*(m-3)+max(0,B-2*d*n)*(3*(m-3)-n+2))
       h=max(0,h); k=(e,t[0])
       if k not in groups:groups[k]=[p,h,g]
       else:
         groups[k][0]=min(p,groups[k][0])
         groups[k][2]=min(g,groups[k][2])
       ncol+=1
     for ((e,d),(p,h,g)),((f,j),(u,v,y)) in itertools.combinations_with_replacement(groups.items(),2):
       E=e+f
       if d+j>m or E<emin or (r[0]==1 and E==2*R*R):continue
       if w[E//2-R]>0:continue
       q=max(m*m*R-2*R*R,base-m*E+2*(p+u))
       if q>qmax:continue
       nt+=1
       if gap(q)*D*D <= (D*D-h*v-g*y)*b*N*N:
         a=r[0]
         wmin=4*sum((a-i)*(m-a+i) for i in r[1:]+(0,)*(m-len(r)))
         # residual E2 <= (2*qmax-wmin)/m^2
         t2=max(0,2*qmax-wmin)
         if (q*D*D-N*(D*D-h*v-g*y))*6*(m-1)**3*(m-2)*m**3>D*D*N*t2*(3*(m-1)*m*m+2*t2):continue
         fail+=1
         if fail<=10:print("unresolved",r,(e,d),(f,j),q,flush=True)
 print("rows",nrow,"columns",ncol,"pairs",nt,"unresolved",fail,flush=True)
 return fail
if __name__=='__main__':
 print("Config m=11, exhaustive integer bounds, seed=None, output=eleven.log")
 assert sum(run(m) for m in range(11,12))==0
