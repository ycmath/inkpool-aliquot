"""Exact two-sided descent at the smallest six-row support for a half-sum move."""
from verify import stats,sgn
from math import factorial
import json
def check(parity,extra):
    s=6; i,j=0,1
    words=[w for w in range(64) if sgn(w,i)*sgn(w,j)==parity]
    common=([0,63]*extra)
    v=[(-1)**w.bit_count()*sgn(w,i) for w in words]
    for mask in range(64):
        if mask.bit_count()<=4 or mask==63:
            assert sum(t*(-1)**(mask&w).bit_count() for t,w in zip(v,words))==0
    tables=[tuple(common+[w for t,w in zip(v,words) for _ in range(1+d*t)]) for d in (-1,0,1)]
    for p in tables:
        assert all(sum(sgn(w,k) for w in p)==0 for k in range(s))
    a,b,c=[stats(s,p)[0] for p in tables]
    n=len(tables[1]); lam=n+25-2*(n//2-5)**2
    gij=sum(sgn(w,i)*sgn(w,j) for w in tables[1])
    second=2**(s-2)*factorial(s-2)**2*(2*(lam-n)-2*parity*gij)
    assert a+c-2*b==second<0 and min(a,c)<b
    return dict(parity=parity,n=n,counts=[a,b,c],second=second,pair_inner_product=gij)
if __name__=='__main__':
    print(json.dumps([check(p,c) for p in (1,-1) for c in (0,1,3)],indent=2))
