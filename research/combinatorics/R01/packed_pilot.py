from functools import cache
from itertools import combinations
from math import comb
from collections import Counter
# own packed multiplication. Outputs 256 bit digits. Counts bounded by 2^160
s=180
t=1<<s
def coeff(A,c):
 return 0 if c<0 else (A>>(s*c))&(t-1)
def prefix(A,T):
 return sum(coeff(A,i) for i in range(0,T+1))
def glue(A,B):
 out=[0]*256
 for mask in range(1,256):
  v=(A[mask]+B[mask])<<s
  sub=(mask-1)&mask
  while sub:
   v+=A[sub]*B[mask^sub];sub=(sub-1)&mask
  out[mask]=v
 return out
def cell(order):
 ans=[0]*256
 for mask in range(1,256):
  Q=[8+i for i,x in enumerate(order) if mask>>x&1]
  anc={(j>>k) for j in Q for k in (1,2,3)}
  ans[mask]=t**(len(anc)-len(Q)+1)
 return ans
@cache
def P(H,k):
 if not H:return int(k==1)
 return 2*t*P(H-1,k)+sum(P(H-1,a)*P(H-1,k-a) for a in range(1,k))
@cache
def W(m,h,k):
 if h==m:
  return sum(a*(k-a)*P(h-1,a)*P(h-1,k-a) for a in range(1,k))//2**(2*h-2)
 return t*W(m-1,h,k)+sum(W(m-1,h,a)*P(m-1,k-a) for a in range(2,k))
def pilot(m=17):
 order=tuple(range(8)); order2=(1,4,5,7,0,6,3,2)
 A=cell(order)
 B=cell(order2)
 defect=B
 EA=A;EB=B
 for _ in range(m):
  C=glue(A,B)
  defect=glue(A,defect)
  A=glue(A,A)
  B=glue(B,B)
 assert A[-1]==B[-1]
 K=Counter()
 for i,j in combinations(range(8),2):
  a,b=EA[2**i+2**j],EB[2**i+2**j]
  a,b=(a.bit_length()-1)//s,(b.bit_length()-1)//s
  K[2*a]+=12;K[2*b]+=12;K[a+b]-=24
 Wroot=W(m,m,6)*2**(2*m-2)
 Wdefect=sum(2**(h-1)*W(m,h,6) for h in range(1,m+1))
 Wsum=sum(2**(m+h-2)*W(m,h,6) for h in range(1,m+1))
 assert Wsum==15*P(m,6)
 print('K',K)
 for T in range(85,120):
  def predict(W):return sum(n*prefix(W,T-12-k) for k,n in K.items())
  p,q=predict(Wroot),predict(Wdefect)
  a,b,d=prefix(A[-1],T),prefix(C[-1],T),prefix(defect[-1],T)
  print(T,a,a-b,p,a-d,q)
  if T>=91: assert (p,q)==(a-b,a-d)
if __name__=='__main__':pilot()
