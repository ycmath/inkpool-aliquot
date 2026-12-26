"""Exact spectrum certificate for Z_t, t = 5,...,21. Standard library only."""
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial as fact, prod
import json

assert __debug__


def shapes(n, ceiling):
    if not n:
        yield ()
    for first in range(min(n, ceiling), 0, -1):
        for tail in shapes(n-first, first):
            yield (first,)+tail


def down(lam):
    for i,a in enumerate(lam):
        if i+1<len(lam) and lam[i+1]==a:
            continue
        yield lam[:i]+((a-1,) if a>1 else ())+lam[i+1:]


@cache
def dim(lam):
    return sum(dim(mu) for mu in down(lam)) if lam else 1


@cache
def sign3(lam):
    if sum(lam)==3:
        return int(lam==(1,1,1))
    return sum(sign3(mu) for mu in down(lam))


def rising(a,j):
    return prod(a+i for i in range(j))


@cache
def trace_restriction(lam,u):
    """Trace of the weighted sum on the first u letters."""
    if sum(lam)>u:
        return sum(trace_restriction(mu,u) for mu in down(lam))
    return dim(lam)*prod(Q(1,2)+c-r for r,row in enumerate(lam) for c in range(row))


def scalar(lam):
    t=sum(lam)
    tr=sum(comb(t,u)*rising(Q(-3,2),t-u)*trace_restriction(lam,u)
           for u in range(t+1))
    return Q(tr,dim(lam))


def certificate(t):
    eig={lam:scalar(lam) for lam in shapes(t,t)}
    sign=(1,)*t
    total=sum(dim(lam)**2 for lam in eig)
    assert total==fact(t)
    assert eig[(t,)]==eig[(t-1,1)]==0
    # Regular representation traces from the coefficient of the identity.
    assert sum(z*dim(lam)**2 for lam,z in eig.items())==fact(t)*sum(
        comb(t,u)*rising(Q(-3,2),t-u)*Q(1,2)**u for u in range(t+1))
    assert 6*sum(dim(lam)*sign3(lam) for lam in eig)==fact(t)
    hi=max(eig.values())
    assert hi.denominator==1
    record=dict(max=int(hi),minimum=str(min(eig.values())),shapes=len(eig),
                dimension_sum_squares=total,sign_eigenvalue=str(eig[sign]))
    if t%2:
        assert min(eig.values())>=0
    else:
        charge=-eig[sign]
        assert charge>0 and all(z>=0 for lam,z in eig.items() if lam!=sign)
        L=min(Q(z*dim(lam),sign3(lam)) for lam,z in eig.items()
              if lam!=sign and sign3(lam))
        assert L>0
        assert all(z*dim(lam)>=L*sign3(lam) for lam,z in eig.items() if lam!=sign)
        allow=L/(L+charge)
        power=180 if t==6 else t**(t-3)
        if t==6:
            assert 160*32*6 < 180**2
        ratio=Q(36*comb(t,3)*power,fact(t)**2)
        assert ratio<=allow
        record.update(lam=str(L),ratio_ceiling=str(allow),ratio_bound=str(ratio))
    record['components']=[dict(shape=lam,dimension=dim(lam),P3_rank=sign3(lam),Z=str(z))
                           for lam,z in eig.items()]
    return record


if __name__=='__main__':
    print(json.dumps({str(t):certificate(t) for t in range(5,22)},indent=2))
