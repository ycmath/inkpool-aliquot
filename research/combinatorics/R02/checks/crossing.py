"""Finite checks for the crossing lemma. Python 3.10+ standard library, deterministic.
Usage: python crossing.py new_output_directory
"""
from collections import Counter
from itertools import permutations
from pathlib import Path
import csv, json, sys

def normalize(order):
    if len(order)==1:return order
    k=len(order)//2
    return ''.join(sorted([normalize(order[:k]),normalize(order[k:])]))

def blocks(order,width):
    return frozenset(sum(1<<int(i) for i in order[h:h+width]) for h in range(0,8,width))

def cost(order,m):
    seen=set()
    for i,c in enumerate(order,8):
        if m>>int(c)&1:
            seen.update([i>>1,i>>2,i>>3])
    return len(seen)+1-m.bit_count()

def run(p):
    p.mkdir(exist_ok=False,parents=True)
    seq=sorted({normalize(''.join(t)) for t in permutations('01234567')})
    assert len(seq)==315 and seq[0]=='01234567'
    B=[blocks(r,2) for r in seq]
    A=[{x|y for x in b for y in b if x!=y} for b in B]
    H=[blocks(r,4) for r in seq]
    C=[[cost(r,m)for m in range(256)] for r in seq]
    def gain(i,j):
        if H[i]!=H[j] or B[i]&B[j]:return 0
        return 4
    hist=Counter()
    with (p/'pair.csv').open('x',newline='')as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow('type Mshared I b c n17 n26 n35 n44 local2 local3 local4'.split())
        for i,r in enumerate(seq):
            a=len(B[0]&B[i])
            I=len(A[0]&A[i])
            b=sum(all(e&t for t in H[i])for e in B[0])
            c=sum(all(e&t for t in H[0])for e in B[i])
            bins=[0]*4
            hist_local=Counter()
            for m in range(1,255):
                L=C[0][m]+C[i][255^m]
                hist_local[L]+=1
                if L<=4:bins[min(m.bit_count(),8-m.bit_count())-1]+=1
            assert bins==[16,16-2*a-b-c,16-2*(b+c),I+2*(b==2)+2*(c==2)]
            counts=[sum(hist_local[u]for u in range(t+1))for t in (2,3,4)]
            hist[tuple(counts)]+=1
            assert max(0,counts[-1]-46)==gain(0,i)
            assert (counts[1]>10)==(counts[1]==12 and B[0]==B[i] and H[0]!=H[i])
            out.writerow([r,a,I,b,c,*bins,*counts])
    # List all masks with local costs (1,2,2), using the computed cost tables.
    one=[[m for m in range(1,255) if m.bit_count()==4 and v[m]==1]for v in C]
    two=[[m for m in range(1,255) if m.bit_count()==2 and v[m]==2]for v in C]
    def J(i,j,k):
        return sum(1 for x in one[i]for y in two[j]if not x&y and (255^x^y)in two[k])
    trip=Counter()
    for i in range(len(seq)):
        for j in range(len(seq)):
            L=12-J(0,i,j)-J(i,0,j)-J(j,0,i)
            s=gain(0,i)+gain(0,j)+gain(i,j)
            assert L>=s
            assert (L==0)==(B[0]==B[i]==B[j])
            trip[s//4,L]+=1
    out={'seed':None,'r':8,'reference':seq[0],
         'pair_counts_by_cumulative_passes_at_caps_2_3_4':[[*k,v]for k,v in sorted(hist.items())],
         'triple_counts_by_positive_pairs_and_triple_loss':[[*k,v]for k,v in sorted(trip.items())],
         'pair_checks':sum(hist.values()),'triple_checks':sum(trip.values())}
    (p/'summary.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable assertions')
    run(Path(sys.argv[1] if len(sys.argv)>1 else 'crossing_checks'))
