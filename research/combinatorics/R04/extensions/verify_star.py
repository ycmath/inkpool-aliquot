"""Deterministic integer checks, Python 3.10+. Run python3 verify_star.py > star_checks.json"""
from collections import defaultdict
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, factorial as fac, perm
import json

def parts(s,hi=None):
    if not s:
        yield ()
        return
    for i in range(min(s,hi or s),0,-1):
        for tail in parts(s-i,i):yield (i,)+tail

@lru_cache(None)
def edges(m,a):
    return tuple((1<<i)|(1<<j) for i in range(2*m) if (a>>i)&1
                 for j in range(2*m) if not (a>>j)&1)

def masks(m,cuts):
    state={0:1}
    for a in cuts:
        nxt=defaultdict(int)
        for used,w in state.items():
            for pair in edges(m,a):
                if not used&pair:nxt[used|pair]+=w
        state=nxt
    return state

@lru_cache(None)
def coeff(d,r):
    return sum((-1)**(r-j)*comb(r,j)*comb(2*d,d+1-j)
               for j in range(min(d+1,r)+1))

def star(m,profile,compare=False):
    s=sum(profile)
    assert 2<=s<=m
    d=m-s
    e=[1]+[0]*max(3,s)
    for x in profile:
        for j in range(s,0,-1):e[j]+=x*e[j-1]
    w=[fac(m+1-j)*e[j] for j in range(s+1)]
    c=[coeff(d,j) for j in range(max(s+1,4))]
    assert c[0]==d*c[1] and c[2]==-2*c[1] and (d+2)*c[3]==6*c[1]
    assert all(abs(c[j])<=2**(j-3)*c[3] for j in range(4,s+1))
    assert all((j+1)*w[j+1]<=w[j] for j in range(s))
    f=Q(fac(m-1)*sum(w[j]*c[j] for j in range(s+1)),fac(2*d))
    assert f.denominator==1
    if compare:
        g=(1<<(m-1))-1
        cuts=[g|(1<<(m-1+i)) for i,num in enumerate(profile) for _ in range(num)]
        assert f==sum(masks(m,cuts).values())
    z=f/perm(m,s)**2
    slack=z-1+Q(2*e[2],m*m*(d+1))
    margin=Q(e[3],m*m*(m-1)*(d+1)*(d+2))
    triple=Q(6*e[3],m*m*(m-1)**2*(d+1))
    assert slack>=max(margin,triple) and (slack==0)==(len(profile)<=2)
    return dict(m=m,profile=profile,F=str(f),slack=str(slack),triple_retention=str(triple))

def h(m,a,b):
    d=(a^b).bit_count()//2
    return 2*d*(m-d)

def g(m,cuts):
    s=len(cuts)
    f=sum(masks(m,cuts).values())
    return sum(h(m,a,b) for a,b in combinations(cuts,2))-m*m*(m-1)*(m-s+1)*(1-Q(f,perm(m,s)**2))

def mixed(m,R,A,B):
    M=m-len(R)
    assert M>=2
    total=diag=0
    for used,w in masks(m,R).items():
        avail=((1<<(2*m))-1)^used
        x=(A&avail).bit_count()-M
        y=(B&avail).bit_count()-M
        z=M-((A^B)&avail).bit_count()
        twice=M*M-z*z-(2*M-1)*(x*x+y*y)+4*x*y*z-2*x*x*y*y
        total+=twice*w
        diag+=x*x*(x*x-1)*w
    unit=Q(m*m*(m-1),perm(m,len(R))**2*M*M*(M-1))
    assert g(m,R+[A,B])-g(m,R+[A])-g(m,R+[B])+g(m,R)==h(m,A,B)-unit*total/2
    assert g(m,R+[A,A])-2*g(m,R+[A])+g(m,R)==unit*diag>=0
    return int(diag>0)

def main():
    first=second=0
    for m in range(2,19):
        for s in range(2,m+1):
            for profile in parts(s):
                star(m,profile,m<=6)
                first+=1
                second+=int(m<=6)
    tests=strict=0
    for m in range(3,7):
        allcuts=[sum(1<<i for i in side) for side in combinations(range(2*m),m) if 0 in side]
        for r in range(m-1):
            for j in range(4):
                R=[allcuts[(13*i+7*j)%len(allcuts)] for i in range(r)]
                A=allcuts[(11*j+1)%len(allcuts)]
                B=allcuts[(17*j+2)%len(allcuts)]
                strict+=mixed(m,R,A,B)
                tests+=1
                p=m-r
                assert g(m,R+[A]*p)>=p*g(m,R+[A])-(p-1)*g(m,R)
    assert strict
    examples=[star(m,profile) for m,profile in [(5,[3,1,1]),(8,[2]*4),(22,[8,5,4,3,2]),(40,[1]*40),(64,[14,13,12,11,10])]]
    print(json.dumps(dict(seed=None,star_profile_checks=first,independent_mask_counts=second,
                        mixed_and_convexity_checks=tests,strict_convexity_checks=strict,examples=examples),indent=2))

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    main()
