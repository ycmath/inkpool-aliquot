"""Checks for pages 11-12 with integer arithmetic. No root approximation."""
import json
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import factorial as fact, comb, prod

assert __debug__

def slots(word):
    return sum(1 << (2*i + b) for i,b in enumerate(word))

def injection(colors, r):
    # Fill real slots only, allowing a color to be skipped.
    dp = Counter({0:1})
    for w in colors:
        nxt = dp.copy()
        for used,c in dp.items():
            avail = slots(w) & ~used
            while avail:
                bit=avail & -avail
                nxt[used+bit]+=c
                avail-=bit
        dp=nxt
    return dp[(1<<(2*r))-1]

def polynomial(X,y,z,k):
    # All slots including dummy slots must be used. Every color of X
    # differentiates one variable. New colors are still unlabeled.
    r=len(y)
    D=len(X)+2*k
    dummy=(1<<D)-(1<<(2*r))
    dp=Counter({(1<<D)-1:1})
    for w in X:
        nxt=Counter()
        for left,c in dp.items():
            avail = (slots(w)|dummy) & left
            while avail:
                bit=avail & -avail
                nxt[left-bit]+=c
                avail-=bit
        dp=nxt
    coeff=Counter()
    for left,c in dp.items():
        poly=Counter({0:c})
        while left:
            bit=left & -left
            nxt=Counter()
            for j,count in poly.items():
                if bit & (slots(y)|dummy): nxt[j+1]+=count
                if bit & (slots(z)|dummy): nxt[j]+=count
            poly=nxt
            left-=bit
        coeff.update(poly)
    return [coeff[i] for i in range(2*k+1)]

def sample(k,r,d,h):
    # Fixed exterior X plus 2k new colors. An even number d of dummy slots.
    y=(0,)*r
    z=(1,)*h+(0,)*(r-h)
    X=[tuple((i+j+(i>>j))%2 for j in range(r)) for i in range(2*r+d-2*k)]
    coeff=polynomial(X,y,z,k)
    W=[injection(X+[y]*j+[z]*(2*k-j),r) for j in range(2*k+1)]
    for i,c in enumerate(coeff):
        assert fact(i)*fact(2*k-i)*c==fact(d)*W[i]
    for i in range(1,2*k):
        assert W[i]**2>=W[i-1]*W[i+1]
    assert W[k]**2>=W[0]*W[-1]
    return dict(k=k,r=r,d=d,h=h,coeff=coeff,W=W)

def spread(k):
    # Exact lists of logarithms in {-2,-1,0,1,2}. Compare second moments
    # without evaluating exponentials. Z below is scaled by 2k.
    subs=list(combinations(range(2*k),k))
    total=eq=0
    for a in combinations_with_replacement(range(-2,3),2*k):
        total+=1
        b=[2*k*t-sum(a) for t in a]
        z2=[sum(b[i] for i in S)**2 for S in subs]
        assert 2*(2*k-1)*sum(z2)==k*len(z2)*sum(x*x for x in b)
        sharp=(min(z2)==max(z2))
        assert sharp==(max(Counter(a).values())>=2*k-1)
        eq+=sharp
    return dict(k=k,lists=total,equalities=eq)

def main():
    rows=[sample(k,r,d,h) for k in (2,3) for r in range(k,k+3)
          for d in (0,2) for h in range(1,r+1)]
    check=[spread(k) for k in range(2,6)]
    ratios=[]
    for row in json.loads(Path(__file__).with_name('same_size.json').read_text()):
        a,b,c=row['W']
        assert b*b>a*c
        ratio=Q((a-c)**2,4*(b*b-a*c))
        assert (ratio>1)==(row['endpoint_change']<0)
        ratios.append(dict(r=row['r'],exact=str(ratio),floor_at_1e8=ratio*10**8//1))
    print(json.dumps(dict(coefficients_checked=sum(len(r['W']) for r in rows),
          examples=rows,spread=check,ratios=ratios),indent=2))

if __name__=='__main__':main()
