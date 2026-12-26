"""Exact verification for the independent-pair comparison. Run beside four.py and four.json."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json
from four import A,canonical
assert __debug__
data=json.loads(Path(__file__).with_name('four.json').read_text())['certificate']
D={tuple(t):(c,u) for t,n,c,u in data['2222']['rows']}

def expected(t):
    positions=[i for i,h in enumerate(t) for j in range(len(A[h])//2)]
    E=Q(0);U=Q(0)
    for S in combinations(positions,4):
        if len(set(S))<len(t):
            continue
        weights=[Counter(min(a,15-a) for a in A[t[i]]) for i in S]
        denom=prod(len(A[t[i]]) for i in S)
        for combo in product(*weights):
            mass=Q(prod(w[a] for w,a in zip(weights,combo)),denom)
            c,u=D[canonical(tuple(sorted(combo)))]
            E+=mass*c
            U+=mass*u
    return E,U

if __name__=='__main__':
    out={}
    for shape,v in data.items():
        if len(shape)>=4:
            continue
        rows=[]
        for t,_,c,_ in v['rows']:
            e,u=expected(t)
            assert 11*c>=8*e and 3*c>=4*u
            rows.append([t,c,str(e),str(u)])
        ratios=[Q(c)/Q(e) for _,c,e,u in rows if Q(e)]
        out[shape]=dict(min_ratio=str(min(ratios)) if ratios else None,rows=rows)
    assert out['44']['min_ratio']=='8/11'
    print(json.dumps(dict(seed=None,certificate=out),indent=1))
