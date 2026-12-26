"""Finite checks on the two sequences of distinct rows. No limit inferred from the tests."""
import json
from math import factorial as fact, comb, prod
from functools import cache
from fractions import Fraction as Q
from distinct import C,end_count,exterior
assert __debug__

@cache
def derangements(n):
    # D_n = n D_(n-1) + (-1)^n. Generate only the needed prefix.
    if n<0: return 0
    while len(D)<=n:
        i=len(D)
        D.append(i*D[-1]+(-1)**i)
    return D[n]
D=[1]

@cache
def quick(b,q,p):
    if not 0<=p<=q<=b:return 0
    ans=C(q,p)*fact(b-p)*sum(C(b-q+p,i)*derangements(b-i) for i in range(b-q+p+1))
    if b<80: assert ans==end_count(b,q,p)
    return ans

def leading(k,d,a=6):
    def T(j):
        return sum(Q(comb(2*d,g),fact(2*d)*fact(j+k+1-a-d+g))
                   for g in range(2*d+1) if j+k+1-a-d+g>=0)
    left=C(a,2)*(T(a)+T(a+2))-a*a*T(a+1)
    right=-a*sum(C(2*a-2,i)*T(2+i) for i in range(2*a-1))/2**(2*a-2)
    assert left>0>right
    return str(left),str(right)

def count(k,m,r,h):
    d=(k+1)%2
    a=6;b=m-a-k-d
    assert m%2 and b%2==0 and r%2==0 and r>=2**k and m-r-1>=2**k+a
    u,v,w,z=r-k+h,m-1-r,m-1-r-k-h,r+2
    # All A flags on w outside the moving set. C flags first fill v then z.
    cv=min(v,b); cz=b-cv
    assert 0<=cz<=z and cv%2==cz%2==0
    @cache
    def finish(j,L):
        P=u+w-j; N=v+z-2*a+j; q=b-L
        assert N>=q and P>=0
        return sum(C(P,g)*C(q,i)*C(N-q,2*d-g-i)*quick(b,q-i,b-P+g)
            for g in range(2*d+1) for i in range(2*d-g+1) if i<=q)
    ans=0
    for p in range(a+1):
        for i in range(p+1):
            f,g=a-i,a-p+i
            pref=(-1)**(p-i)*C(a,p)*C(p,i)*fact(f)*fact(g)
            for x in range(f+1):
                for y in range(g+1):
                    for l in range(f-x+1):
                        base=pref*C(u,x)*C(w-p,y)*C(cv,l)*C(v-cv,f-x-l)
                        if not base:continue
                        for L in range(g-y+1):
                            num=base*C(cz,L)*C(z-cz,g-y-L)
                            if num:ans+=num*finish(p+x+y,l+L)
    if d==0 and cz==0:
        assert ans==exterior(a,b,u,v,w,z,a,cv)
    assert ans>=0
    return ans

def main():
    data=[]
    for k in range(2,8):
        d=(k+1)%2; lo,hi=leading(k,d)
        for m in [4*(2**k)+17,8*(2**k)+33,16*(2**k)+65]:
            for r in [2**k,(m-1)//2]:
                w=[count(k,m,r,h) for h in [-k,0,k]]
                D=w[0]+w[2]-2*w[1]
                ratio=Q(D*m*m,2*k*k*fact(m-6-k-d)**2*m**(12+2*d))
                data.append(dict(k=k,d=d,m=m,r=r,sign=(D>0)-(D<0),
                    scaled_floor_at_1e15=(ratio*10**15).__floor__(),limit_times_e=lo if r==2**k else hi))
    print(json.dumps(data,indent=1))
if __name__=='__main__':main()
