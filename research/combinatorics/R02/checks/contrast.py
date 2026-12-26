"""Exact consistency checks on the proposed conclusions. No imports beyond stdlib."""
import csv,itertools as it,sys,json
from pathlib import Path
from math import prod
from fractions import Fraction as F

def run(p):
    with (p/'out/full_counts.csv').open() as f:
        rows=csv.reader(f);next(rows)
        data={k:list(map(int,v)) for k,*v in rows}
    base=data.pop("aligned")
    assert base[34:37]==[16360375582720,42025640525824,106944540966912]
    assert data["root_01452367"][34:37]==[-2**33,2**33,0]
    assert data["mixed_single"][90]==120259084288
    panels={k:v for k,v in data.items() if not k.startswith('mixed')}
    for v in panels.values():
        assert sum(v)==0
        assert not any(v[:18]+v[106:])
        assert max(v[18:35]+v[36:101])<=0 and v[35]<=2**33
        assert min(v[103:106])>=0
    for t in (101,102):
        assert data["root_02134567"][t]>0>data["root_01452367"][t]
    E=lambda a:{(1<<i)|(1<<j)for i in a for j in range(8)if j not in a}
    labels=[[int(i) for i in a]for a in ['0124','0236','0234','0124']]
    A,B,C,T=map(E,labels)
    count=loss=0
    for x,y,z in it.product(A,B,C):
        if (x|y|z).bit_count()!=6:continue
        count+=1
        loss+=((255^(x|y|z))not in T)
    bound=F(24**2,16*3)*sum(len(U-T) for U in (A,B,C))
    assert count==472 and loss==192 and bound==168
    trials=0
    for m in range(2,13):
        from math import comb,perm
        for d in range(1,m//2+1):
            for u in range(1,m):
                for v in range(1,m-u+1):
                    # The first u pairs use one uniform u-subset of each A side.
                    total=0
                    for i,j in it.product(range(u+1),repeat=2):
                        w=comb(m-d,i)*comb(d,u-i)*comb(d,j)*comb(m-d,u-j)
                        if not w:continue
                        z=i+j-u
                        total+=w*perm(m-u+z,v)*perm(m-u-z,v)
                    delta=1-F(total,comb(m,u)**2*perm(m-u,v)**2)
                    rhs=F(u*v*2*d*(m-d),m*m*(m-1)*(m-u-v+1))
                    assert 0<=delta<=rhs
                    if min(u,v)==1:assert delta==rhs
                    trials+=1
    out=dict(seed=None,structured_rows=len(panels),optimal_T35=base[35]+2**33,
             variance_counterexample=dict(prefix=count,actual=loss,proposed=int(bound)),
             two_cut_checks_2_to_12=trials)
    print(json.dumps(out,indent=2))
if __name__=='__main__':
    if not __debug__:raise ValueError('Run without -O')
    run(Path(sys.argv[1]))

