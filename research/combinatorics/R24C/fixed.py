"""Exact nonadaptive follow-up comparisons after the blind graph.
Import adaptive.py in this directory. No randomness or third-party packages.
"""
from itertools import combinations
from functools import cache
from adaptive import (instances,quantize,response,table,answer,addtarget,
                      energy,universal_swaps,check,tree)

if not __debug__:
    raise RuntimeError('enable assertions')


def fixed(R,queries,W):
    n=len(W)
    full=(1<<n)-1
    columns={}
    for j,q in enumerate(queries):
        m=sum(1<<i for i,w in enumerate(W) if w[0][j])
        a=min(m,full^m)
        if a: columns.setdefault(a,q)
    masks=tuple(columns)
    signatures=sorted({sum((1<<j) for j,m in enumerate(masks) if m>>i&1)
                       for i in range(n)})
    assert len(signatures)==len({w[0] for w in W})
    # To recover every signature, separate every distinct pair.
    differences=sorted({s^t for s,t in combinations(signatures,2)},
                       key=lambda x:(x.bit_count(),x))
    minimal=[]
    for d in differences:
        if all((c&d)!=c for c in minimal):
            minimal.append(d)
    @cache
    def suitable(cell):
        worlds=[w for j,w in enumerate(W) if cell>>j&1]
        if not frozenset.intersection(*(w[1] for w in worlds)):
            return 0
        if not set.intersection(*(addtarget(w) for w in worlds)):
            return 1
        return 2
    def cells(ix):
        pieces=[full]
        for k in ix:
            m=masks[k]
            pieces=[a for p in pieces for a in (p&m,p&~m) if a]
        return pieces
    best={}
    def record(kind,ix):
        best[kind]=(len(ix),tuple(columns[masks[k]] for k in ix),cells(ix))
    for r in range(len(masks)+1):
        for ix in combinations(range(len(masks)),r):
            if 'route' not in best:
                score=min(map(suitable,cells(ix)))
                if score and 'first' not in best:
                    record('first',ix)
                if score==2:
                    record('route',ix)
            if 'signature' not in best:
                sel=sum(1<<j for j in ix)
                if all(d&sel for d in minimal):
                    record('signature',ix)
            if len(best)==3:
                break
        else:
            continue
        break
    assert len(best)==3
    # Recompute every partition with actual probes, without column merging.
    for kind,(r,questions,parts) in best.items():
        bins={}
        for i,w in enumerate(W):
            obs=tuple(w[0][queries.index(q)] for q in questions)
            bins[obs]=bins.get(obs,0)|(1<<i)
        assert sorted(bins.values())==sorted(parts)
        if kind=='signature':
            assert len(bins)==len(signatures)
        else:
            assert all(suitable(p)>=(1 if kind=='first' else 2) for p in parts)
    return best,len(masks)


def main():
    reps=tuple(R for R,m in instances()[0])
    colors=tuple(quantize(response(R),(8,))for R in reps)
    kinds=('first','route','signature')
    leaves=0
    totals=0
    print('index models informative | adaptive first,route,signature | fixed first,route,signature | route leaves')
    for i in range(len(reps)):
        R,Q,W=table(reps,colors,i)
        best,count=fixed(R,Q,W)
        ds=tuple(tree(R,Q,W,a)[0] for a in kinds)
        fs=tuple(best[a][0] for a in kinds)
        assert all(d<=f for d,f in zip(ds,fs))
        parts=best['route'][2]
        print(i,len(W),count,*ds,*fs,len(parts),flush=True)
        k,e,_=answer(R)
        cap=energy(R)+e
        for label in kinds:
            if best[label][0]:
                print(' ',label,best[label][1])
        for part in parts:
            models=[p for j,(_,_,p) in enumerate(W) if part>>j&1]
            path=universal_swaps(R,models,cap) if k==2 else answer(R)[2]
            assert path, ('no path',i,len(models))
            for p in models:
                M=tuple(tuple(sorted(p[x] for x in t))for t in R)
                check(M,k,cap,[tuple(p[x] for x in v) for v in path])
            if fs[1]:
                print('  cell',part,'path',path)
            leaves+=1
            totals+=len(models)
    print('replayed leaves',leaves,'models',totals)
    print('PASS')


if __name__=='__main__':
    main()
