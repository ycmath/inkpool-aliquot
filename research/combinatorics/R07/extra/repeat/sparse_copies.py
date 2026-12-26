"""Deterministic balanced Examples for arbitrarily many copies, no random sampling."""
from fractions import Fraction as Q
import json
from repeated import scalar, balance

def test(rows,r):
    B=2**(r+1)-2*r
    n=max(B,12*rows)
    x=n-B
    # Pair each word with its complement except for blocks of four consecutive
    # colors that use the even triple and repeat its first row cyclically.
    W=[sum(((w>>(i%3))&1)<<i for i in range(rows)) for w in (0,3,5,6)]
    X=W*(x//4)
    if x%4: X+=[1,2**rows-2]
    assert balance(rows,X)
    values=[scalar(rows,X+[0]*p+[2**rows-1]*(B-p)) for p in (B//2-r,B//2,B//2+r)]
    S=values[0]+values[2]-2*values[1]
    assert S<0
    return dict(rows=rows,r=r,n=n,masks=X,values=values,bracket=S)

def coefficients(rows):
    n=12*rows
    M=Q(7*n,4)
    a=[Q(1),Q(0)]
    for k in range(2,2*rows):
        a.append(((k-1)*a[-1]+M*a[-2])/k)
    p=Q(1)
    for j in range(rows):
        if j: p*=Q(5*n,4*j)
        assert a[2*j]<=p and a[2*j+1]<=Q(10,3)*p
    return dict(rows=rows,n=n,last_power=2*rows-1)

if __name__=='__main__':
    print(json.dumps(dict(seed=None,slot_checks=[test(d,r) for d,r in [(4,2),(4,4),(4,5),(5,3),(5,5),(6,4),(6,6)]],
                          bounds=[coefficients(d) for d in (4,6,24,100,250)]),indent=1))

