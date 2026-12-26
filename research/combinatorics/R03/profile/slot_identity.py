"""Verify the compact moment polynomial used in sweep.cpp. Integer arithmetic only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial

def sign(x):
    return (-1)**x.bit_count()

def block(b):
    """For nonempty slot subset b, return the 2^size-scaled polynomial for one
    block of a partition and its Möbius factor. At most one slot per cut."""
    coords = neg = 0
    for i in range(8):
        if (b >> i) & 1:
            bit = 1 << (i//2)
            if coords & bit:
                return {}
            coords |= bit
            if i % 2:
                neg |= bit
    size = b.bit_count()
    mob = (-1)**(size-1) * factorial(size-1)
    # p[J] is half the sum over the colors of the product of signs in J.
    # Variables for singleton moments vanish by balance. p[0] is m.
    return {j: 2*mob*sign(j & neg)
            for j in range(16) if (j & coords) == j and j.bit_count() != 1}

@lru_cache(None)
def partitions(mask):
    if not mask:
        return {(): 1}
    out = Counter()
    p = mask
    while p:
        if p & (mask & -mask):
            for j, a in block(p).items():
                for w, c in partitions(mask ^ p).items():
                    out[tuple(sorted((j,) + w))] += a*c
        p = (p-1) & mask
    return {w: c for w, c in out.items() if c}

def mul(a,b):
    out=Counter()
    for p,x in a.items():
        for q,y in b.items():
            out[tuple(sorted(p+q))]+=x*y
    return out

def powers(*roots):
    out={():1}
    for r in roots:
        out=mul(out,{(0,):1,():-r})
    return out

def exact():
    # Construct four times the slack from 256 F, the aligned count, and B.
    out=Counter()
    for w,c in partitions(255).items():
        assert c%64==0
        out[w]+=c//64
    for w,c in powers(0,1,2,3,0,1,2,3).items():
        out[w]-=4*c
    for w,c in powers(1,2,2,3).items():
        for j in (3,5,6,9,10,12):
            out[tuple(sorted(w+(0,0)))]+=2*c
            out[tuple(sorted(w+(j,j)))]-=2*c
    return {w:c for w,c in out.items()if c}

def compact():
    # Terms correspond in order to the return expression in slack4.
    out=Counter()
    def add(k, *j):
        out[tuple(sorted(j))]+=k
    for z,k in enumerate((18,12,-33,8)):
        add(k,*([0]*(2+z)))
    for i,j in combinations((1,2,4,8),2):
        for z,k in enumerate((-6,-12,19,-4)):
            add(k,i|j,i|j,*([0]*z))
        add(-8,i|j,15^i,15^j)
    for i in (1,2,4,8):
        for z,k in enumerate((24,-24,4)):
            add(k,*(15^i^j for j in (1,2,4,8) if i!=j),*([0]*z))
        for z,k in enumerate((-18,24,-4)):
            add(k,15^i,15^i,*([0]*z))
    products=((3,12),(5,10),(9,6))
    for x in products:
        add(1,*x,*x)
        add(-12,15,*x)
    for x,y in combinations(products,2):
        add(4,*x,*y)
    add(18,15,15)
    return {w:c for w,c in out.items()if c}

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Use ordinary assertions.')
    x=exact()
    assert x==compact()
    print('monomials',len(x),'total degree',max(map(len,x)))
