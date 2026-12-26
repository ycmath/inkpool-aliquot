"""Exact six-coordinate certificate. Python >=3.10, no seed, stdout only."""
from fractions import Fraction as Q
from itertools import product
R=range(4)
vmax=Q(31,200)
assert 42*vmax**2>1
def parameters(n,v):
    ell=(20*v-2)/9 + (Q(3,200) if n==9 else 0)
    c=Q(7,10)-(Q(11,5) if n==9 else Q(4,5))*v
    return ell,c
def pressure(n,v):
    ell,c=parameters(n,v)
    if n==9:
        return [12*c,(4-12*ell)/2,4-12*ell,(16-24*ell)/3]
    return [24*c,(Q(1920,29)-48*ell)/3,(45-48*ell)/2,(64-96*ell)/5,(64-96*ell)/4]
def F(n,v,u,k,sign,i,goal):
    ell,c=parameters(n,v)
    b=(c+ell)/2
    x=u*(1-b)
    S=Q(8,3)*(1+sign*v)
    e=1-(S-x)/k
    z=(1-8*v)/9
    p=Q(8,3)*(1+v)*z*(z-ell)
    target=p if sign>0 else Q(16,3)*goal*pressure(n,v)[i]/(36 if n==9 else 144)-p
    return x*(c*(1-x)-b*b)+(S-x)*e*(e-ell)-target
def bern(row):
    p,q,r,s=row
    h,j=27*q-8*p-s,27*r-p-8*s
    return p,(2*h-j)/18,(2*j-h)/18,s
def check(n,goal):
    for v in [Q(0),vmax]:
        ell,c=parameters(n,v)
        assert 0<(c+ell)/2<1 and 3*c+ell<2 and c>0
        assert 5*(1-(c+ell)/2)>Q(8,3)*(1+v)
    # Dyadic partition on the unit square.
    count=depth=z=0
    stack=[(k,s,i,0,0,1) for k in range(1,5) for s in [-1,1] for i in range(1 if s==1 else len(pressure(n,Q(0))))]
    while stack:
        k,s,i,a,b,d=stack.pop()
        rows=[bern([F(n,vmax*Q(3*a+h,3*d),Q(3*b+j,3*d),k,s,i,goal) for j in R]) for h in R]
        B=[b0 for col in zip(*rows) for b0 in bern(col)]
        if (min(B)>=0 if s==1 else min(B)>0):
            count+=1;z+=B.count(0);depth=max(depth,d.bit_length()-1)
        else:
            assert d<1024,(k,s,i,a,b,d,min(B))
            stack.extend((k,s,i,2*a+r,2*b+t,2*d) for r,t in product(range(2),repeat=2))
    print(n,goal,'leaves',count,'maxdepth',depth,'coefficients',16*count,'zeros',z)
if __name__=='__main__':
    check(9,Q(97,1000))
    check(10,Q(27,250))
