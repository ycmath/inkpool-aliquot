"""Rational constants in the finite part and geometric tail of the uniform proof."""
from fractions import Fraction as Q
from math import prod,factorial as f,comb as C,perm
def parts(n,k=2):
 if n==0:
    yield ()
 for j in range(k,n+1):
    for ix in parts(n-j,j):yield (j,)+ix
def cycles(n,sh):
 return f(n)//prod(sh)//prod(f(sh.count(x)) for x in set(sh))
assert __debug__
M=2000
import json
E={int(t):v["max"] for t,v in json.load(open("spectral.json")).items()}
from functools import cache
@cache
def odd(u):
 val=0
 for sh in parts(2*u):
    odds=[x for x in sh if x%2]
    if not odds:continue
    a,b=odds[:2]
    val+=Q(cycles(2*u,sh)*8*(a-1)*(b-1),2**(u-len(sh))*M**(u-len(sh)-1)*2**u)
 return val*Q(M**u,perm(M,u))
def even(t):
 c=C(t,2)
 p=2*(t-1)**2*(t-2)**2*c
 q=Q(2*(t-2)*(t-3)*c**3,6*M)*Q(M,M-c)
 return (p+q)*E[t]*Q(M**t,perm(M,t))
def B(t):
 return sum(C(t,u)*abs(prod(Q(2*i-3,2) for i in range(t-u)))*odd(u) for u in range(3,t+1))+even(t)

if __name__=='__main__':
    all_b={t:B(t) for t in range(5,22)}
    finite=sum(b/Q(10**(t-5)*f(t-4)) for t,b in all_b.items())
    # Ratio for tail terms decreases with t.
    t=22
    first=12*perm(t,4)*t**4*Q(3,2)**t/10**(t-4)
    ratio=Q(3,20)*Q(t+1,t-3)*Q(t+1,t)**4
    tail=first/(1-ratio)
    base=Q(4,9)*(Q(1,2)-Q(2,M))*(Q(1,2)-Q(3,M))
    assert finite<131000 and ratio<Q(1,4) and tail<Q(1,200)
    assert base>Q(11,100)
    margin=Q(11,100)-Q(131000,1200**2)-Q(1,200)
    assert margin>Q(1,100)
    # The exponent in the absolute estimate, using 1/sqrt(10)<8/25.
    assert Q(2,3)*Q(8,17)+Q(1,18)<Q(2,5)
    # log(3/2)>2/5, by integrating 1/x and Jensen on [1,3/2].
    print(json.dumps(dict(M=M, B={t:dict(even=str(even(t)),odd=str(b-even(t)),total=str(b))
       for t,b in all_b.items()}, finite=str(finite),integer_part=int(finite),
       ratio=str(ratio),first=str(first),geometric_bound=str(tail),
       base=str(base),retained=str(margin)),indent=2))
