"""Exact seven-coordinate certificate. Python >=3.10, no seed, stdout only."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt,prod
Q=1000*420*9*(1<<40)
assert __debug__, "Use plain python3 without -O"
assert Q%3000==0 
def whole(v):
    assert v==int(v)
    return int(v)
def phi(c,l):
    J,E=whole(Q*c),whole(Q*l)
    assert (J+E)%2==0
    B=(J+E)//2
    T=Q-B
    assert 0<J<Q and abs(E)<Q and Q//2<=T<Q and 3*J+E<=2*Q
    @cache
    def lower(S):
        assert 0<=S<=3*Q
        if S<=T:return S*(J*(Q-S)-B*B)
        best=1000*Q**3
        for k in range(1,S//T+1):
            v=S*(k*Q-S)*(k*(Q-E)-S)//(k*k)
            best=min(best,v)
            # Interior light entry, larger derivative root only.
            A=2*Q-E+J*k
            D=A*A+3*(-B*B+J*(Q-2*S)-(Q-E)*Q)
            if D>=0:
                Z=(A+isqrt(D))//3
                X=S-k*Z
                if Z>=T-1 and 0<=X<=T+k:
                    v=X*(J*(Q-X)-B*B)+k*Z*(Q-Z)*(Q-Z-E)
                    best=min(best,v-200*k*Q**2)
        return best
    return lower
def params():
    for i in (-20,-17,-15,-12,-10,-8,-6,-4,-2,0,2,4,6,8,10,12,15,18,20):
        l=F(i,80)
        K=max((4-12*l)/2,4-12*l,(16-24*l)*3/10)
        c=min((2-l)/3,K/12)
        yield l,c,K,phi(c,l)
def box(n,topo,tau=F(19,100)):
 R=Q*41//50 if topo>0 else Q
 N0=16; C=6
 P=list(params())
 # include six-cell cusp at a collapsed row
 for i in [-43,-41,-39,-37,-35,-33,-31]:
  l=F(i,200)
  K=max((4-12*l)/2,4-12*l,(16-24*l)*3/10)
  c=min((2-l)/3,K/(2*C))
  P.append((l,c,K,phi(c,l)))
 X=[z+(topo*prod(z),)for z in product([-1,1],repeat=6)]
 cap=256
 assert n==9 and topo in (-1,1) and R<=Q
 starts=(1<<len(P))-1
 @cache
 def thresholds(N):
  assert R%N==0
  return [int(tau*768*K*Q**3/(C*C)+1792*(2-l)*Q*(R//N)**2)for l,c,K,f in P]
 @cache
 def point(a,N):
  W=thresholds(N)
  S=[4*(Q+(R//N)*sum(t*y for t,y in zip(a,x)))//3 for x in X]
  assert (R//N)%3==0
  return sum(1<<i for i,(_,_,_,f)in enumerate(P) if 9*sum(map(f,S))>W[i])
 def children(a,N):
  # increment corners unique and sorted
  valid=[j for j in range(7)if j==6 or a[j]!=a[j+1]]
  out=[a]
  for j in valid:
   k=j
   while k>0 and a[k-1]==a[j]:k-=1
   old=len(out)
   for idx in range(old):
    b=out[idx]
    for i in range(1,min(j-k+1,N-sum(b))+1):
     out.append(b[:j+1-i]+(a[j]+1,)*i+b[j+1:])
  return out
 def check(a,N):
  m=starts
  for b in children(a,N):
   m &= point(b,N)
   if not m:break
  return bool(m)
 def enum(N,lo=0,d=7):
  if d==0:yield ();return
  for i in range(lo,N//d+1):
   for a in enum(N-i,i,d-1):yield (i,)+a
 N=N0
 boxes=list(enum(N))
 while boxes:
  failed=[a for a in boxes if not check(a,N)]
  print(n,topo,N,len(boxes),len(failed),point.cache_info(),failed[:2],flush=True)
  if N>=cap:break
  boxes=[b for a in failed for b in children(tuple(2*x for x in a),2*N)]
  N*=2
 assert not failed
if __name__=='__main__':
 for p in (1,-1):box(9,p)
