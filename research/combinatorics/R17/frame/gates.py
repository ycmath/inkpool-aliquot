"""Verify the minimum supports described in GATES.md. Python 3.10+, deterministic."""
from itertools import product,combinations
from math import prod
from collections import Counter
if not __debug__:raise RuntimeError("assertions required")
words=[(1,)+z for z in product((1,-1), repeat=5)]
def chi(y,t):
    return prod(y[i] for i in t)
def masks(k):return list(combinations(range(6),k))
even=sum((masks(k) for k in (0,2,4,6)),[])
seen=set()
stats=Counter()
gram=[ [0]*16 for i in range(16)]
for label in product(range(4), repeat=6):
    if set(label)!=set(range(4)) or sorted(range(4),key=label.index)!=list(range(4)):continue
    basis=list(map(label.index,range(4)))
    shape=tuple(sorted([label.count(k) for k in range(4)],reverse=True))
    for sign in words:
        if any(sign[i]!=1 for i in basis):continue
        f={tuple(sign[j]*u[label[j]] for j in range(6)):prod(u) for v in product((1,-1),repeat=3) for u in [(1,)+v]}
        assert len(f)==8 and frozenset(f) not in seen
        seen.add(frozenset(f))
        freq=[sum(a*chi(y,t)for y,a in f.items()) for t in even]
        assert not any(freq[:16])
        h=freq[16:]
        assert sum(x*x for x in h)==256
        m=sum(x!=0 for x in h[:15])
        for i in range(16):
            for j in range(16):gram[i][j]+=m*h[i]*h[j]
        stats[(shape,sum(x!=0 for x in h[:15]),int(h[-1]!=0))]+=1
assert len(seen)==260
assert all(gram[i][i]==480*32 for i in range(16))
assert all((gram[i][j]>0 if i==j else gram[i][j]==0) for i in range(16)for j in range(16))
print("sizes, quartet count, parity present, supports")
for k,n in sorted(stats.items()):print(*k,n)
print("total",len(seen))
print("Gram off-diagonal 0, diagonal",*(gram[j][j] for j in range(16)))
