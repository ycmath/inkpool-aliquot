"""Verify bounds on an entire parity block via one row per cardinality."""
from fractions import Fraction as Q
from math import comb, prod
from functools import cache
import json

@cache
def rising(l,j):
    return prod(range(l,l+j))

def estimates(t,r,n):
    @cache
    def signed(q,b):
        if q==0: return Q(1)
        if q==1: return Q(b,n)
        return ((q-1)*signed(q-2,b+1)+b*signed(q-1,b))/n
    @cache
    def diag(h):
        k=r-h
        out=Q(0)
        for p in range(k+1):
            for a in range(k-p+1):
                j=2*k-2*p-a
                mult=comb(k,p)*comb(k-p,a)*2**a
                if j%2:
                    bound=prod((1-Q(a+2*i,n))**2 for i in range(p))
                else:
                    bound=prod(1-Q(2*i,n) for i in range(a))
                    bound*=prod(1-Q(2*(a+2*i),n) for i in range(p))
                c=k-p-a
                coef=2**c*sum(comb(a,i)*rising(t+h,c+i)*rising(t+h,c+a-i) for i in range(a+1))
                out+=(-1)**j*mult*Q(coef,n**j)*bound
        return out
    @cache
    def off(q,b,l):
        return 2**(q//2)*sum(comb(b,j)*Q(rising(l,j),n**j)*signed(q,b-j) for j in range(b+1))
    def weight(h): return Q(3,2) if (t,r,h)==(2,3,0) else Q(1)
    out=[]
    for h in range(r+1):
        a=Q(0)
        for u in range(h%2,r+1,2):
            for i in range(max(0,h+u-r), min(h,u)+1):
                q=h+u-2*i
                if q:
                    a+=weight(u)/weight(h)*comb(h,i)*comb(r-h,u-i)*off(q,2*(r-h-u+i),2*t+h+u)
        out.append((diag(h),a))
    return out
if __name__=='__main__':
    out=[]
    for s in range(3,10):
        for t in range(2,s):
            r=s-t
            gaps=[(lo-up,h,n) for n in range(2**s,10*r*s,2)
                  for h,(lo,up) in enumerate(estimates(t,r,n))]
            if gaps:
                a,h,n=min(gaps)
                assert a>0
                out.append(dict(t=t,r=r,count=len(gaps)//(r+1),rows=len(gaps),least_gap=str(a),at_h=h,at_n=n))
    print(json.dumps(dict(parameters=sum(i["count"] for i in out),rows=sum(i["rows"] for i in out),data=out),indent=1))
