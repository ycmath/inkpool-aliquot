"""512 mutually distinct cuts without opposite columns. Bound only, not F_I."""
from math import comb,perm
from itertools import combinations,product
from fractions import Fraction as Q
from functools import cache
import json
assert __debug__
n=2**16;m=n//2;s=512
A={1<<i for i in range(16)}
for u in range(1,n):
    if len(A)==s:break
    A.add(u)
assert len(A)==s and {1,2,3}<=A and m>=10*s and m*m>=1440000*s
basis=[int.from_bytes(bytes(sum(((8*q+i)>>j&1)<<i for i in range(8)) for q in range(n//8)),'little') for j in range(16)]
def row(u):
    mask=0
    for i in range(16):
        if u>>i&1: mask^=basis[i]
    return mask
masks={u:row(u) for u in sorted(A)}
assert all(v.bit_count()==m for v in masks.values())
assert all((x^y).bit_count()==m for x,y in combinations(masks.values(),2))
assert masks[1]^masks[2]==masks[3]
def triple(dep):
    words=[i for i in range(8) if not dep or i.bit_count()%2==0]
    @cache
    def visit(k,c):
        if k==6:return 1
        total=0
        for i,w in enumerate(words):
            if ((w>>(k//2))&1)==(k&1):
                num=n//len(words)-c[i]
                total+=num*visit(k+1,c[:i]+(c[i]+1,)+c[i+1:])
        return total
    return visit(0,(0,)*len(words))
cnt=sum((a^b) in A for a,b in combinations(sorted(A),2))
assert cnt%3==0
cnt//=3
pair=Q(1,2*(m-1))
fs=[triple(i) for i in (0,1)]
hs=[3*pair-(m-2)*(1-Q(x,perm(m,3)**2)) for x in fs]
triple_sum=hs[1]*cnt+hs[0]*(comb(s,3)-cnt)
base=1-(comb(s,2)*pair-triple_sum)/(m-s+1)
margin=Q(3*comb(s,4),400*perm(m,3))
assert margin>Q(603,10**9)
lower=base+margin/(m-s+1)
assert 0<base<lower<1
print(json.dumps(dict(s=s,n=n,forms=sorted(A),pairs=comb(s,2),dependent_triples=cnt,
 independent_triples=comb(s,3)-cnt,F3=fs,H3=list(map(str,hs)),gap_lower_bound=str(margin),
 normalized_F_lower_bound=str(lower),normalized_F_floor_at_1e15=lower*10**15//1),indent=2))
