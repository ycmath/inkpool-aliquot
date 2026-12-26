"""Exact colored ancestor-set DP. Python 3.10+, standard library."""
import itertools as it
import csv, json, sys
from pathlib import Path
from functools import lru_cache

K, R = 17, 8
A='01234567'
B='01452367'
C='01243567'
ROOTS=(B,'02134567',C,'14570632')
BITS=K*R+1
Z=1<<BITS
TOTAL=2**(K*R)
FULL=(1<<R)-1
subsets=[tuple(b for b in range(m+1) if (b&m)==b) for m in range(256)]
@lru_cache(10000)
def times(x,y): return x*y
def coef(l,r,m):
    if not m: return 1
    s=0
    for j in subsets[m]:
        x,y=l[j],r[m-j]
        if x and y: s+=times(x,y) if x<=y else times(y,x)
    return s<<BITS
def combine(l,r):
    return [coef(l,r,m) for m in range(256)]
def build(seq):
    if len(seq)==1:
        ans=[0]*256
        ans[0]=ans[1<<int(seq[0])]=1
        return ans
    return combine(build(seq[:len(seq)//2]),build(seq[len(seq)//2:]))
def idx(order):
    ind=[0]*256
    for m in range(1,256):
        b=m&-m
        ind[m]=ind[m-b]|(1<<order.index(str(b.bit_length()-1)))
    return ind
def perm(l,order):
    return [l[m] for m in idx(order)]
def prefix(v):
    assert v&((1<<(7*BITS))-1)==0
    v>>=7*BITS
    out=[]
    for c in range(137):
        out.append((out[-1] if out else 0)+(v&(Z-1)))
        v>>=BITS
    assert out[-1]==TOTAL and v==0
    return out
def canon(s):
    if len(s)==1:return s
    return ''.join(sorted((canon(s[:len(s)//2]),canon(s[len(s)//2:]))))
def run(p):
    p.mkdir(exist_ok=False,parents=True)
    V=[build(A)]
    for i in range(K): V.append(combine(V[-1],V[-1]))
    base=prefix(V[K][FULL])
    print('aligned',base[95],flush=True)
    rows=[]
    def record(name,v):
        y=prefix(v)
        rows.append((name,[a-b for a,b in zip(y,base)]))
        return y
    # One half changes all cells. 8! / 2^7 = 315 orbits under child swaps.
    reps=sorted(set(canon(''.join(seq)) for seq in it.permutations(A)))
    assert len(reps)==315
    for r in reps:
        record('root_'+r,coef(V[-2],perm(V[-2],r),FULL))
    print('root',len(rows),flush=True)
    # Repeat opposite orders below every level-h node.
    for r in ROOTS:
        for h in range(1,K):
            f=combine(V[h-1],perm(V[h-1],r))
            for j in range(K-h-1): f=combine(f,f)
            record(f'repeat_{r}_{h}',coef(f,f,FULL))
        print('repeat',r,len(rows),flush=True)
    # All eight switch descriptions on three prescribed depth-3 prefixes
    # (000,010,100) with order changes B,B,C. An isolated change is at
    # remaining bits zero. A group change is uniform in the whole prefix.
    summaries={}
    for group in (0,1):
        label=('single','group')[group]
        def bead(r):
            if group:return perm(V[K-3],r)
            f=build(r)
            for h in range(K-3):f=combine(f,V[h])
            return f
        U=[V[K-2],combine(bead(B),V[K-3])]
        L=[V[K-2],combine(bead(C),V[K-3])]
        left={(i,j):combine(U[i],U[j]) for i in range(2) for j in range(i,2)}
        right=[combine(v,V[K-2]) for v in L]
        mixed=[0]*len(base)
        for i,j,k in it.product((0,1),repeat=3):
            y=record(f'{label}_{i}{j}{k}',coef(left[min(i,j),max(i,j)],right[k],FULL))
            mixed=[a+(-1)**(3-i-j-k)*b for a,b in zip(mixed,y)]
        assert mixed[90]==120259084288*(1<<(3*(K-3)*group))
        assert not any(mixed[91:])
        rows.append(('mixed_'+label,mixed))
        summaries[label]=mixed[90]
        print(label,mixed[90],flush=True)
    with (p/'full_counts.csv').open('w',newline='') as f:
        wr=csv.writer(f,lineterminator='\n')
        wr.writerow(['layout']+list(range(len(base))))
        wr.writerow(['aligned']+base)
        wr.writerows([[name]+y for name,y in rows])
    W=[(n,y)for n,y in rows if not n.startswith('mixed_')]
    def gains(y): return [t for t in range(91) if y[t]>0]
    summaries.update(seed=None,sign='candidate minus aligned; aligned row contains absolute counts, mixed rows are alternating sums',orbits=len(reps),layouts=len(W),positive_T_le_90={n:gains(y) for n,y in W if gains(y)},positive_count_by_T=[sum(y[t]>0 for n,y in W) for t in range(137)])
    (p/'summary.json').write_text(json.dumps(summaries,indent=2)+'\n')
    print('winners',len(summaries['positive_T_le_90']),list(summaries['positive_T_le_90'].items())[:6])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    run(Path(sys.argv[1] if len(sys.argv)>1 else 'out'))
