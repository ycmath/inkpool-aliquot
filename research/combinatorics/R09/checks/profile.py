"""Spectral and distinct-sampling tests, standard Python. No RNG."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import factorial
from itertools import permutations, product
import json

def parts(n,k):
    if not n:yield ();return
    for j in range(min(k,n),0,-1):
        for p in parts(n-j,j):
            yield (j,)+p

def spectral_tests(N):
    stats=Counter()
    for n in range(1,N+1):
        for p in parts(n,n):
            e=[1]
            for i in p:
                e.append(0)
                for j in range(len(e)-1,0,-1):
                    e[j]+=i*e[j-1]
            r=[F(t*factorial(j),n**j) for j,t in enumerate(e)]+[F(0)]*(N+4-len(e))
            y=r[2]
            assert y==1-F(sum(i*i for i in p),n*n)
            stats["spectra"]+=1
            for j in range(1,N+2):
                assert r[j]**2>=r[j-1]*r[j+1]
                stats["newton"]+=1
            for a in [1,2]:
                for j in range(a+2,N+2):
                    delta=y**a-r[j]
                    assert 0<=r[j]-r[j+1]<=j*y**a*(1-y)<=j*delta
                    stats["collision"]+=1
    return dict(stats)

def cycles(p):
    seen=set()
    for i in range(len(p)):
        if i in seen:continue
        j=i
        while j not in seen:
            seen.add(j)
            j=p[j]
        yield i

def series():
    # Exact row sampling via cyclic edge products for the 3x3 Gram matrix
    # of two equal rows and an orthogonal row. Spectrum 2/3,1/3,0.
    c=[F(1)]
    a=[F(1)]
    for j in range(1,7):
        c.append(sum((F(2,3)**k+F(1,3)**k)*c[j-k] for k in range(1,j+1))/(2*j))
        a.append(a[-1]*F(2*j-5,2*j))
    vals=[]
    for t in range(1,7):
        s=0
        labels=list(product([0,0,1],repeat=t))
        for p in permutations(range(t)):
            n=sum(1 for l in labels if all(l[i]==l[p[i]] for i in range(t)))
            s+=F(n,2**len(list(cycles(p))))
        assert s/(3**t*factorial(t))==c[t]
        vals.append(str(sum(a[j]*c[t-j] for j in range(t+1))))
    v=[F(1)]
    for n in range(1,65):
        v.append(((n-2)*v[n-1]-(v[n-2]/2 if n>=2 else 0))/n)
    assert v[:6]==[1,-1,F(-1,4),F(1,12),F(7,96),F(17,480)]
    assert all(0<=v[j]<=v[4] for j in range(4,65))
    return dict(cycle_averages=vals,nonnegative_profile_orders=[4,64])

def show(x):
    if not x:return Decimal(7)/3
    if x==1:return Decimal(16)/3
    return 32*((1-x)*(1-x).sqrt()*(x/2).exp()-1+x+x*x/4-x**3/12)/x**4

def profile():
    with localcontext() as ctx:
        ctx.prec=70
        data=[]
        for i in range(101):
            x=Decimal(i)/100
            v=show(x)
            assert v<=Decimal(7)/3+3*x+Decimal('1e-54')
            if i:assert prev<v
            prev=v
            data.append(dict(x=str(x),phi=format(v,'.14f')))
        return data
if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(seed=None,partitions_through=18,arithmetic="Fractions for spectra and series; Decimal(70) sampled curve",
        role="exploratory",exact=spectral_tests(18),series=series(),display=profile()),indent=2))

