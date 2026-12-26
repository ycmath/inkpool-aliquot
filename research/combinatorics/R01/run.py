"""Rebuild the finite arithmetic of the R1 note with exact integers."""
from pathlib import Path
from math import comb
import csv, json, sys
from itertools import product, combinations
from fractions import Fraction
from tree import cell,power,join_dp,W,qs,forced
from marked import marked
from collections import Counter
from contextlib import redirect_stdout
from packed_pilot import pilot

def table(path,heads,rows):
    with path.open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(heads.split())
        w.writerows(rows)

def cdf(P,t): return sum(v for c,v in P.items() if c<=t)
def spectrum(w):
    return [(1<<h)*x+sum((1<<j)*v for j,v in enumerate(w) if j>=h)
            for h,x in enumerate(w,1)]
def close(x,y):
    return (x^y).bit_length()

def direct(s):
    n=len(s)
    box=[[i+n for i,a in enumerate(s) if a==str(j)] for j in range(4)]
    return Counter(len({x>>a for x in S for a in range(1,n.bit_length())})-3
                   for S in product(*box))
def four(path):
    layouts=['0123012301230123','3210312032103120','3210302132103120','3120312032103021']
    C=[direct(s) for s in layouts]
    table(path/'four_rows.csv','order '+' '.join(f'T{t}' for t in range(9)),
          [[s]+[cdf(d,t) for t in range(9)] for s,d in zip(layouts,C)])
    assert [cdf(d,3) for d in C]==[8,4,4,6]
    # quotient by child swaps within a cell. Exhaust all 3^8 matching assignments.
    reps=[cell(u) for u in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]]
    from functools import lru_cache
    @lru_cache(None)
    def assemble(inds):
        if len(inds)==1:return reps[inds[0]]
        h=len(inds)//2
        return join_dp(assemble(inds[:h]),assemble(inds[h:]))
    checks=0
    for k in [1,2,3]:
        n=2**k
        ref=assemble((0,)*n)[15]
        for inds in product(range(3),repeat=n):
            b=assemble(inds)[15]
            dh=Counter(close(i,j) for i,j in combinations(range(n),2) if inds[i]!=inds[j])
            for t in range(4*k+3):
                gain=cdf(b,t)-cdf(ref,t)
                assert gain==2*(dh[t-k-1]-dh[t-k])
                if t<=2*k:assert gain<=0
            checks+=1
        assemble.cache_clear()
    return checks

def weights(path):
    rows=[]
    sums=[]
    # m=6, each of its 15 pairs gets marked once.
    for h in range(1,18):
        assert sum(W(17,h).values())==comb(2**17-2,4)
    for (i,c),v in forced(17).items():
        if i==6:assert sum(2**(17+h-2)*W(17,h).get(c,0) for h in range(1,18))==15*v
    for t in range(91,107):
        M=[qs(17,h,t) for h in range(1,18)]
        lo=spectrum(list(map(min,M)))
        hi=spectrum(list(map(max,M)))
        for h in range(17):
            rows.append([t,h+1,*M[h],lo[h],hi[h]])
        if t<=100: assert min(lo)>0
        elif t<=102: assert M[-1][0]<0<M[-1][1]
        elif t==103: assert max(hi)<0
        elif t<=105:
            assert all(x==0 and y<=0 and z<=0 for x,y,z in M)
            assert all(v<0 for v in M[-1][1:])
        else:assert not any(map(any,M))
        if t<=100: assert min(lo)%2**60==0
        sums.append([t,Fraction(min(lo),2**60),Fraction(max(hi),2**60),*M[-1]])
    table(path/'spectrum.csv','T h Q23 Q34 Q24 lambda_lower lambda_upper',rows)
    table(path/'summary.csv','T min_lower_div_2pow60 max_upper_div_2pow60 root23 root34 root24',sums)
    # finite checks of the depth scaling rule, in addition to the general proof
    for t in range(91,107):
        for k in (18,19,20):
            for h in range(1,k+1):
                old=h-(k-17)
                b=qs(17,old,t) if old>0 else [0,0,0]
                assert qs(k,h,t+6*(k-17))==[x*2**(4*(k-17)) for x in b]
    return sums

def root_test(path):
    # independent, sparse-polynomial counting. Skip 0+0 covers in join_dp.
    a=power(cell(tuple(range(8))),16)
    R=join_dp(a,a)[255]
    assert sum(R.values())==2**136
    split=[(0,2,1,3,4,5,6,7),(0,1,4,5,2,3,6,7)]
    D=[]
    # Relabel the whole right half using each permutation.
    mismatch=[]
    for pi in split:
        costs=cell(pi)
        ref=cell(range(8))
        edges=[s for s in ref if s.bit_count()==2]
        diff=Counter(tuple(sorted([next(iter(ref[s])),next(iter(costs[s]))]))
                     for s in edges if ref[s]!=costs[s])
        print('edge shifts',diff,flush=True)
        assert len(diff)==1
        mismatch.append(sum(diff.values()))
        b={sum(1<<pi[i] for i in range(8) if s>>i&1):d for s,d in a.items()}
        x=join_dp(a,b)[255]
        assert sum(x.values())==2**136
        D.append(x)
    assert mismatch==[4,16]
    rows=[]
    for t in range(90,107):
        base=cdf(R,t)
        losses=[base-cdf(x,t) for x in D]
        if t>=91:
            assert losses==[12*j*2**32*q for j,q in zip(mismatch,qs(17,17,t))]
        rows.append([t,base,*losses])
    table(path/'cap_counts.csv','T aligned loss_23 loss_34',rows)
    a95,a96=cdf(R,95),cdf(R,96)
    assert a95<2**111<=a96
    U=marked(20,8,95,Fraction(11,20))
    b=int(U)
    deficit=2**111-a95
    assert 527*b<deficit<=528*b
    return dict(A95=a95,A96=a96,required=2**111,shortfall=deficit,
                conditional_bound=str(U),integer_bound=b,minimum_edits=528,
                mean_penalty_lower=str(Fraction(528*(2**17-8)**6,2**136)))

def main(p):
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    p.mkdir(exist_ok=False,parents=True)
    n=four(p)
    print('four-color checks:',n,flush=True)
    weights(p)
    print('spectral certificate passed',flush=True)
    d=root_test(p)
    print('root split checks passed',d['minimum_edits'],flush=True)
    with (p/'packed_pilot.txt').open('w') as f,redirect_stdout(f):
        pilot()
    pilotrows={int(row[0]):list(map(int,row[1:])) for line in (p/'packed_pilot.txt').read_text().splitlines()[1:] if (row:=line.split())}
    assert pilotrows[90][1]!=pilotrows[90][2]
    assert pilotrows[95][0]==d['A95'] and pilotrows[96][0]==d['A96']
    d['matching_assignments_checked']=n
    d['seed']=None
    (p/'result.json').write_text(json.dumps(d,sort_keys=True,indent=2)+'\n')
    print('All assertions passed.')
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('replay'))
