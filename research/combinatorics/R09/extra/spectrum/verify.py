"""Deterministic exact checks for all orders. Requires Python 3.10+."""
from math import comb, factorial, prod
from fractions import Fraction as Q
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

CUTOFF=42
TAIL=4096
SCALE=1<<90

def shapes(n, upper):
    if n==0:
        yield ()
    for a in range(min(n,upper),0,-1):
        for tail in shapes(n-a,a):
            yield (a,)+tail

def down(lam):
    for i,a in enumerate(lam):
        if i+1==len(lam) or lam[i+1]<a:
            yield lam[:i]+((a-1,) if a>1 else ())+lam[i+1:]

def b(n):
    return Q(comb(2*n,n), (4**n)*(2*n-1))

def a(n):
    return 3*b(n)/(2*n-3)

def small():
    # Entries through k are traces of restrictions, multiplied by 2**k.
    prev={():[1]}
    rows=[]
    for n in range(1,CUTOFF):
        curr={}
        weights=[comb(n,k)*prod(2*j-3 for j in range(n-k)) for k in range(n+1)]
        facts=factorial(n)
        square=0
        peak=0
        trace=0
        triple=0
        threshold=1
        for lam in shapes(n,n):
            v=list(map(sum,zip(*(prev[mu] for mu in down(lam)))))
            d=v[0]
            v.append(d*prod(2*(j-i)+1 for i,s in enumerate(lam) for j in range(s)))
            curr[lam]=v
            square+=d*d
            if n<5:
                continue
            # The restriction trace at 3 together with 2 determines the
            # sign multiplicity h. At 2 the two factors are 3 and -1.
            # At 3 the three products are 15, -3, 3.
            # Writing x,y,h for multiplicities, d=x+2y+h,
            # v[2]=3x+2y-h, v[3]=15x-6y+3h.
            h,rem=divmod(v[3]-9*v[2]+12*d,24)
            assert rem==0 and 0<=h<=d
            triple+=h*d
            t=sum(x*w for x,w in zip(v,weights))
            trace+=d*t
            eig=Q(t,d*facts*(1<<n))
            peak=max(peak,eig)
            if len(lam)==n:
                assert eig==(-1 if n%2==0 else 1)*b(n//2)
                continue
            if len(lam)==n-1:
                expect=0 if n%2 else (b(n//2)+b(n//2-1)/2)/(n-1)
                assert eig==expect
            if lam[0]>=n-1:
                assert eig==0
            if lam[0]==n-2:
                assert eig*d==Q(3,8)
            assert eig>=0
            if n>=6 and lam[0]<=n-2 and (n%2==0 or len(lam)!=n-1):
                assert eig>0
            if n%2==0 and h:
                threshold=min(threshold,eig*d/h)
        assert square==facts
        prev=curr
        if n<5:
            continue
        assert 6*triple==facts
        assert trace==facts*sum(weights)
        assert peak==(b(n//2) if n%2 else Q(3,4*n*(n-3)))
        row=dict(n=n,shapes=len(curr),peak=str(peak))
        if n%2==0:
            power=180 if n==6 else n**(n-3)
            assert 160*32*6<180**2
            ratio=Q(36*comb(n,3)*power,facts*facts)
            assert threshold>0 and ratio<=threshold/(threshold+b(n//2))
            row.update(ratio=str(ratio),allow=str(threshold/(threshold+b(n//2))))
        rows.append(row)
    return rows


def middle():
    # 1/SCALE is a dyadic unit, every floor is exact.
    A=[SCALE,3*SCALE//2]
    B=[0,SCALE//2]
    H=[0,0]
    central=2
    for k in range(2,TAIL):
        central=central*(4*k-2)//k
        val=central*SCALE
        den=(2*k-1)<<(2*k)
        B.append(val//den)
        A.append(3*val//(den*(2*k-3)))
        H.append(15*val//(den*(2*k-3)*(2*k-5)) if k>=3 else 0)
    U=[x+1 for x in A]
    V=[x+1 for x in B]
    W=[x+1 for x in H]
    choose2=[comb(i,2) for i in range(TAIL)]
    choose3=[comb(i,3) for i in range(TAIL)]
    records=[]
    smallest=10**9
    for n in range(CUTOFF-1,TAIL):
        d3=choose3[n]-choose2[n]
        d2=choose2[n]-n
        d=d3*d2
        loss=0
        for k in range(2,n+1):
            u=n-k
            cap=V[k]*d
            if k>=6:
                r=(choose3[u]+k*choose2[u])*d2+choose2[u]*d3
                q=choose2[k]*u*d2+k*u*d3
                cap=min(cap,W[k]*d+U[k]*q+V[k]*r)
            loss+=cap*U[u]
        lower=(2*A[n]+A[n-1])*d*SCALE-2*loss
        units=lower*10**6//(2*d*SCALE*(U[n] if lower>=0 else A[n]))
        if n<CUTOFF:
            assert units<0
        else:
            assert units>=4000
            smallest=min(smallest,units)
        if n in (CUTOFF-1,CUTOFF,64,128,256,512,1024,2048,TAIL-1):
            records.append(dict(n=n,bound_millionths=units))
    return dict(minimum_millionths=smallest,selected=records)

def endpoints():
    n=CUTOFF
    assert Q(36*comb(n,3)*n**(n-3),factorial(n)**2)<a(n)/500
    assert n*n*(2*a(n)+a(n-1))<Q(1,4)
    assert Q(3*n*(n-2),8*(n-1)*(n-5))<Q(1,2)
    assert n*n*(b(n//2)+b(n//2-1)/2)/(n-1)<Q(3,4)
    assert b(n//2)>Q(3,4*(n+1)*(n-2))
    assert Q(1,2)+Q(39,64)+Q(432,4096)<Q(3,2)-Q(1,250)

if __name__=='__main__':
    endpoints()
    result=dict(config=dict(cutoff=CUTOFF,tail=TAIL,scale=SCALE,seed=None),middle=middle(),small=small())
    print(json.dumps(result,indent=2))
