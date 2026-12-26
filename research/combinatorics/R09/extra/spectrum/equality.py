"""Check rank obstructions in degree five by sign normalization and Walsh inversion."""
from itertools import permutations, combinations
from math import comb, prod
from collections import Counter
import json
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def sign_masks(n):
    # Normalize first row and column to +1. Remaining bits denote negative signs.
    def bit(i,j):
        return 1<<((i-1)*(n-1)+j-1) if i and j else 0
    def assignment(p):
        return sum(bit(i,j) for j,i in enumerate(p))
    def weight(p):
        # Return 2**n times the coefficient of p in Z_n.
        fixed=sum(i==j for i,j in enumerate(p))
        seen=set()
        cycles=0
        for i in p:
            if i in seen:continue
            cycles+=1
            while i not in seen:
                seen.add(i)
                i=p[i]
        return (1<<(n-cycles))*sum(comb(fixed,r)*prod(2*j-3 for j in range(r)) for r in range(fixed+1))
    index=list(range(n))
    group={p:(assignment(p),weight(p)) for p in permutations(index)}
    L=1<<((n-1)**2)
    values=[0]*L
    for p,(mask,w) in group.items():
        for q,(_,z) in group.items():
            values[mask^group[tuple(p[j] for j in q)][0]]+=z
    h=1
    while h<L:
        for i in range(0,L,2*h):
            for j in range(i,i+h):
                x,y=values[j],values[j+h]
                values[j]=x+y
                values[j+h]=x-y
        h*=2
    pairs=list(combinations(index,2))
    rectangles={(a,b):sum(bit(i,j) for i in a for j in b) for a in pairs for b in pairs}
    found=Counter()
    witnesses={}
    for mat,z in enumerate(values):
        assert z>=0
        good=[(a,b) for (a,b),m in rectangles.items() if (mat&m).bit_count()%2]
        double=any(not(set(a)&set(c)) and not(set(b)&set(d)) for a,b in good for c,d in good)
        key=f"double={double} zero={z==0}"
        found[key]+=1
        witnesses.setdefault(key,mat)
    assert all((key=="double=False zero=True" or key=="double=True zero=False") for key in found)
    return dict(n=n,seed=None,cases=L,counts=found,witnesses=witnesses)

print(json.dumps(sign_masks(5),indent=2))
