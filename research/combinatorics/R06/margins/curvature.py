"""Exact finite differences along feasible integer directions of fixed margins."""
import json
from math import factorial
from verify import stats,sgn
from itertools import combinations_with_replacement

def test(s,background):
    words=tuple(range(1<<s)); n=len(words)+len(background)
    assert all(sum(sgn(w,i) for w in background)==0 for i in range(s))
    G=[[sum(sgn(w,i)*sgn(w,j) for w in words+background) for j in range(s)] for i in range(s)]
    m=s-1; lam=n+m*m-2*(n//2-m)**2
    masks=[(1<<s)-1]+[((1<<s)-1)^(1<<i) for i in range(s)]
    def matrix(i,j):
        if min(i,j)==0: return m*m if i==j else 0
        return (lam if i==j else 0)-G[i-1][j-1]
    center=stats(s,words+background)[0]
    probes=[]
    for i,j in combinations_with_replacement(range(s+1),2):
        z=[(-1)**((w&masks[i]).bit_count())+(-1)**((w&masks[j]).bit_count()) for w in words]
        assert all(sum(v*(-1)**((w&r).bit_count()) for w,v in zip(words,z))==0
                   for r in words if r.bit_count()<=s-2)
        a,b=[stats(s,background+tuple(w for w,v in zip(words,z) for _ in range(1+side*v//2)))[0]
             for side in (1,-1)]
        pred=(-1)**s*factorial(s-2)**2*2**(s-2)*(matrix(i,i)+2*matrix(i,j)+matrix(j,j))
        assert a+b-2*center==pred
        probes.append([i,j,a,b,pred])
    return dict(s=s,n=n,gram=G,lam=lam,F=center,probes=probes)

if __name__=='__main__':
    results=[test(s,bg) for s in [4,5,6] for bg in ((),(0,(1<<s)-1)*2,(0,3,((1<<s)-1)^1,((1<<s)-1)^2))]
    print(json.dumps(results,indent=1))
