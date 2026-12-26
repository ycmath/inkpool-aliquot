"""A constructive version of pp. 11-12. Rational feasible direction.
There is no optimization over all directions unless the kernel is one-dimensional."""
from fractions import Fraction as Q
from sympy.polys.matrices import DomainMatrix
from observe import fwht,dot,mix,moments,span,V,H
if not __debug__:raise RuntimeError("Enable assertions")
def split(prob):
    law=list(map(Q,prob))
    n=len(law)
    assert n>=32 and n&(n-1)==0 and min(law)>=0 and sum(law)==1
    w=fwht(law)
    assert all(v==0 for a,v in enumerate(w) if 0<a.bit_count()<=4)
    I=[x for x,p in enumerate(law)if p]
    B=[[1-2*dot(a,x)for x in I] for a in range(n)if a.bit_count()<=4]
    kernel=DomainMatrix.from_list_sympy(len(B),len(I),B).nullspace()
    if not kernel.shape[0]:return None
    for row in kernel.to_list():
        d=[0]*n
        for x,y in zip(I,row):d[x]=int(y)
        v=fwht(d)
        assert all(not v[a]for a in range(n)if a.bit_count()<=4)
        if not V(v):continue
        r=min(law[x]/d[x] for x in I if d[x]>0)
        s=min(-law[x]/d[x] for x in I if d[x]<0)
        minus=[p-r*z for p,z in zip(law,d)]
        plus=[p+s*z for p,z in zip(law,d)]
        p=r/(r+s)
        assert min(plus)==min(minus)==0
        assert all(t==p*a+(1-p)*b for t,a,b in zip(law,plus,minus))
        assert all(sum(t>0 for t in a)<len(I) for a in (minus,plus))
        gain=r*s*V(v)
        assert gain>0 and p*V(fwht(plus))+(1-p)*V(fwht(minus))==V(w)+gain
        f=[p*plus[x]/t if t else Q(0) for x,t in enumerate(law)]
        assert min(f)>=0 and max(f)<=1
        rho=sum(t*(z-p)**2 for t,z in zip(law,f))/(p*(1-p))
        return dict(p=p,yes=plus,no=minus,conditional=f,gain=gain,rho=rho,dimension=kernel.shape[0])
    raise ArithmeticError("Nonzero kernel failed to move any order-five moment.")
if __name__=='__main__':
    for t in [Q(1,2),Q(2,5)]:
        law=mix(H,span((31,229,866)),t)
        a=split(law)
        assert a['dimension']==1 and a['gain']==8*t*(1-t) and a['rho']==Q(7,8)
        assert all(V(moments(a[key]))==4 for key in ['yes','no'])
        assert all(split(a[key]) is None for key in ['yes','no'])
        print('t',t,'dimension',a['dimension'],'gain',a['gain'],'rho',a['rho'],'extreme children')
    law=[Q(1,64)]*64
    a=split(law)
    assert a['dimension']==7 and a['gain']>0
    print('uniform n=6 dimension',a['dimension'],'gain',a['gain'],'rho',a['rho'])

