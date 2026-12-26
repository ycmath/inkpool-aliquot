"""Exact checks for JOINT.md. Python 3.10+ without -O."""
from itertools import combinations
import json
assert __debug__

# Taylor coefficients after putting x=1/m. mul and div act on 1-a x.
from fractions import Fraction as Q
from math import comb,prod,factorial as f
def mul(p,a):
 return [p[i]-(p[i-1]*a if i else 0) for i in range(len(p))]
def div(p,a):
 q=[]
 for i in range(len(p)): q.append(p[i]+(q[-1]*a if i else 0))
 return q
def T(a,B,s,n=7):
 r=a+2*B; h=s-r
 v=[0]*(n+1)
 for j in range(h+1):
  u=1-2*a-3*B
  k=j-u
  if k>n:break
  p=[Q(0)]*(n+1)
  p[k]=(-1)**(a+B)*Q(f(2*B),f(B)*2**r)*comb(h,j)*prod(B+Q(1,2)+i for i in range(j))
  for i in [s-1,*range(B+j),*[r+k+Q(1,2) for k in range(j,h)]]:p=mul(p,i)
  for i in [*range(s),*range(r+j)]: p=div(p,i)
  v=[a+b for a,b in zip(p,v)]
 return v

# Private-color correction expansion for the double star.
from math import comb, factorial as fac
from functools import cache
from fractions import Fraction as Q
from collections import Counter,defaultdict
@cache
def ff(a,b):
 return (fac(a)//fac(a-b) if a>=b else 0)
def F(t,s,m,z):
 P,Q=m+2*z,m-2*z; a,b=t+z,t-z
 opts={(0,0,0):1,(1,0,0):a,(1,0,1):-a,(1,1,0):-b,(1,1,1):b,(2,0,1):-a*(a-1),(2,1,1):2*a*b,(2,2,1):-b*(b-1)}
 D={(0,0,0):1}
 for i in range(s):
  R=defaultdict(int)
  for k,l,h in D:
   for (u,v,w),c in opts.items():
    R[k+u,l+v,h+w]+=D[k,l,h]*c
  D=R
 return sum(c*ff(P-k+l,s-h)*ff(Q-l,s-k+h) for (k,l,h),c in D.items() if k-l<=P and l<=Q)
def gap(t,s,m,z):
 c=m-4*t
 M=m**2*(m-1)**2*(m-2)
 y=Q(2*2*t*(m-2*t)*comb(s,2),m**2*(m-1)) - (m-s+1)*(1-Q(F(t,s,m,z),ff(m,s)**2)) - Q(comb(s,3)*((m-c)**2*(m+2*c)//2-16*z**2), M)
 return y

def cert():
    ds=[]
    for (a,b,n,coef) in [(0,1,3,Q(-3,2)),(2,0,2,Q(0)),(1,1,1,Q(0)),(3,0,1,Q(1,8))]:
        r=a+2*b
        e=2*a+3*b-1
        for h in range(2*n+1):
            cur=T(a,b,r+h,n+e)
            zero=T(a,b,r,n+e)
            one=T(a,b,r+1,n+e)
            rem=[x-y-(h*(z-y) if r==2 else 0) for x,y,z in zip(cur,zero,one)]
            assert rem==[0]*(n+e)+[coef*(comb(h,2) if r==2 else h)]
            ds.append([a,b,h,[str(v) for v in rem]])
    return ds


def fall(x,n):
    return prod(x-j for j in range(n))


def kernel(a,b,s,m):
    r=a+2*b
    h=s-r
    return Q((-1)**(a+b)*fac(2*b),2**r*fac(b))*(m-s+1)*sum(
        comb(h,j)*prod(b+Q(1,2)+u for u in range(j))*fall(m,b+j)*
        fall(Q(m-r-j)-Q(1,2),h-j)/Q(fall(m,s)*fall(m,r+j)) for j in range(h+1))


def k_gap(a,b,s,m):
    r=a+2*b
    ans=kernel(a,b,s,m)
    if r==2:
        ans+=(s-3)*kernel(a,b,2,m)-(s-2)*kernel(a,b,3,m)
    if r==3:
        ans-=kernel(a,b,3,m)
    return ans


def profile(words,s):
    # Negative signs are set bits. The first mask is the support,
    # the second is the doubly used subset.
    dp=Counter({(0,0):1})
    for mask in range(1,1<<s):
        t=mask.bit_count()
        if t<2:continue
        c=sum(v*((-1)**((w&mask).bit_count())-(1-t%2)) for w,v in words.items())
        c*=(-1)**(t-1)*fac(t-1)
        if not c:continue
        extra=((1<<s)-1)^mask
        J=extra
        while True:
            j=J.bit_count()
            coef=c*prod(t+u for u in range(2*j))//(2**j)
            new=dp.copy()
            for (used,two),n in dp.items():
                if mask&two or J&used:continue
                new[used|mask|J,two|(mask&used)|J]+=n*coef
                if not mask&used and not J:
                    assert c%2==0
                    new[used|mask,two|mask]+=n*(c*c//2)
            dp=new
            if J==0:break
            J=(J-1)&extra
    out=Counter()
    for (used,two),n in dp.items():
        if not used:continue
        q=(used^two).bit_count()
        if q%2==0:out[two.bit_count(),q//2]+=n
    return out


def table(s,m,z):
    full=(1<<s)-1
    w=Counter({0:m-s-(s-2)*z,full:m-s+(s-2)*z})
    for i in range(s):
        w[1<<i]=1+z
        w[full^(1<<i)]=1-z
    assert min(w.values())>=0
    return w


def directF(words,J):
    dp={0:1}
    for w,n in words.items():
        allowed=sum(1<<(2*i+((w>>j)&1)) for i,j in enumerate(J))
        for _ in range(n):
            nxt=defaultdict(int,dp)
            for k,c in dp.items():
                a=allowed&~k
                while a:
                    bit=a&-a
                    a-=bit
                    nxt[k|bit]+=c
            dp=nxt
    return dp.get((1<<(2*len(J)))-1,0)


def delta(words,i,j):
    return sum(n for w,n in words.items() if not w>>i&1 and w>>j&1)


def directG(words,s):
    m=sum(words.values())//2
    assert m>=s
    I=range(s)
    for i in I:assert sum(n for w,n in words.items() if w>>i&1)==m
    def H(J):
        return sum(Q(2*d*(m-d),m*m*(m-1)) for i,j in combinations(J,2)
              for d in [delta(words,i,j)])-(m-len(J)+1)*(1-Q(directF(words,J),fall(m,len(J))**2))
    return H(I)-sum(H(T) for T in combinations(I,3))


def expected(words,s):
    ans=0
    for i,j,k,l in combinations(range(s),4):
        d=lambda a,b:delta(words,a,b)
        q=sum(v for w,v in words.items() if sum(w>>r&1 for r in (i,j,k,l))==2)
        y=d(i,j)*d(k,l)+d(i,k)*d(j,l)+d(i,l)*d(j,k)-q
        assert y>=0 and (not y or 3*y>=q)
        ans+=12*y
    return ans


def indirect(words,s,m):
    p=profile(words,s)
    assert expected(words,s)==-Q(3,2)*comb(s-2,2)*p[0,1]+Q(3,4)*p[0,2]
    return sum(v*k_gap(a,b,s,m) for (a,b),v in p.items())


def compare():
    rows=[]
    for s in range(4,7):
        for m in (s,s+1,s+2):
            for k in (1,2,3,4):
                w=Counter(sum(int(((j+i*k+i*i)*(-1)**(i%3))%(2*m)<m)<<i for i in range(s))
                          for j in range(2*m))
                D=directG(w,s)
                assert D==indirect(w,s,m)
                rows.append([s,m,k,str(D),expected(w,s)])
    return rows


def star_checks():
    records=[]
    for s in range(4,13):
        for m in [2*s-2,2*s-1,2*s,4*s,8*s,20*s]:
            A,B=[gap(1,s,m,z) for z in (0,1)]
            change=B-A
            if s<=6 and m<=2*s:
                y=[table(s,m,z) for z in (-1,0,1)]
                gr=[directG(w,s) for w in y]
                assert gr==[B,A,B]
                assert all(g==indirect(w,s,m) for g,w in zip(gr,y))
            assert (change>0)==(s==4 and m==6) and change
            records.append(dict(s=s,m=m,center=str(A),neighbor=str(B),
                change=str(change),scaled=str(m**6*change),prediction=-128*comb(s,4)))
    return records


if __name__=='__main__':
    print(json.dumps(dict(seed=None,certificate=cert(),checks=compare(),
                          stars=star_checks()),indent=2))
