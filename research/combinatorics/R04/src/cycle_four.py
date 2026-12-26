"""Exact 4-cycle inequality. First row and column are +1 after gauge flips."""
from itertools import permutations,combinations
from csv import writer
import sys

def sign(p):
    return (-1)**sum(p[i]>p[j] for i,j in combinations(range(len(p)),2))

def permute(p,q):
    return tuple(p[i] for i in q)

def swap(p,i,j):
    q=list(p)
    q[i],q[j]=q[j],q[i]
    return tuple(q)

P=list(permutations(range(4)))
cycles=[p for p in P if all(i!=p[i] and i!=p[p[i]] for i in range(4))]
matchings=[((0,i),tuple(j for j in range(1,4) if j!=i)) for i in range(1,4)]
assert len(cycles)==6

def check(r):
    f={p:(-1)**sum((r>>((i-1)*3+j-1))&1 for i,j in enumerate(p) if i*j) for p in P}
    T=sum(f[p]!=f[swap(p,i,j)] for i,j in combinations(range(4),2) for p in P)
    C=sum(f[p]!=f[permute(p,q)] for q in cycles for p in P)
    W=sum(f[p]!=f[swap(p,*a)] and f[p]!=f[swap(p,*b)] for a,b in matchings for p in P)
    M=sum(sum(f[q]*sign(q) for q in P if q[i]==v)**2 for i in range(4) for v in range(4))
    # D = 2*T/144 - C/144 - 2*M/576. Joint failure probability is W/72.
    assert M%4==0
    D=2*T-C-M//2
    assert 3*D+2*W>=0
    return T,C,M,W,D,3*D+2*W

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    out=writer(sys.stdout,lineterminator='\n')
    out.writerow(['mask','transposition_fail','cycle_fail','minor_squares','double_fail','144_gap','432_repaired_gap'])
    for r in range(512):out.writerow([r,*check(r)])

