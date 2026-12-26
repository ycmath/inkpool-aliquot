"""Exact integer certificate on crossing pairs and triples for offsets 3..8."""
import csv,json,sys
from pathlib import Path
from itertools import permutations
from crossing import blocks,normalize,cost
ab={5:(1,0),6:(1,8),7:(10,-8),8:(-3,12),9:(-14,0),10:(-56,-6),11:(-20,-88)}
def run(p):
    p.mkdir(exist_ok=False,parents=True)
    seq=sorted({normalize(''.join(t)) for t in permutations('01234567')})
    assert len(seq)==315 and seq[0]=='01234567'
    B=[blocks(r,2) for r in seq]
    H=[blocks(r,4) for r in seq]
    C=[[cost(r,m)for m in range(256)] for r in seq]
    a=[4-len(b&B[0]) for b in B]
    b=[int(h!=H[0]) for h in H]
    pair=[[sum(C[0][m]+v[255^m]<=s for m in range(1,255))for s in range(11)]for v in C]
    # For each pair (0,i), accumulate costs of disjoint assignments by the
    # remaining mask. Each 13-bit digit can hold all 3^8-3*2^8+3=5796 terms.
    z=[[1<<(13*s) for s in v] for v in C]
    I=range(315); J=range(1,255)
    checks=0
    minima={}
    for i in I:
        u=[0]*256
        for m in J:
            r=(m-1)&m
            while r:
                u[255^m]+=z[0][r]*z[i][m^r]
                r=(r-1)&m
        for j in I:
            w=sum(s*t for s,t in zip(u,z[j]))
            v=[];total=0
            for h in range(13):
                total+=w&8191
                v.append(total)
                w>>=13
            assert total==5796 and w==0
            if not i and not j:base=v
            c,e=a[i]+a[j],b[i]+b[j]
            for s,(x,y) in ab.items():
                loss=base[s]-v[s]
                assert loss>=x*c+y*e
                key=s,c,e
                if key not in minima or loss<minima[key][0]:minima[key]=(loss,seq[i],seq[j])
            checks+=1
    with (p/'triples.csv').open('x',newline='')as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['s','a_sum','b_sum','bound','minimum_loss','y','z'])
        for (s,c,e),v in sorted(minima.items()):
            x,y=ab[s]
            writer.writerow([s,c,e,x*c+y*e,*v])
    cert={}
    for d in range(3,9):
        u,v=[sum((1<<(d+4-s))*xy[t] for s,xy in ab.items() if s<d+4)for t in range(2)]
        loss=[pair[0][d+2]-pair[i][d+2]+u*a[i]+v*b[i]for i in I]
        assert loss[0]==0 and min(loss[1:])>0
        cert[d]=[u,v,min(loss[1:])]
    out={'seed':None,'pairs':len(pair),'triples':checks,'a_b':ab,'aligned_pairs':pair[0],
        'aligned_triples':base,'offset_to_u_v_min_loss':cert}
    (p/'summary.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable assertions')
    run(Path(sys.argv[1]if len(sys.argv)>1 else 'higher_checks'))
