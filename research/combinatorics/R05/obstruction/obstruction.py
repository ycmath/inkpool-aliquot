"""Exact counts for the two four-color blocks with three parallel labels.
The main computation enumerates real lists and uniform paired-vertex injections
separately. An independent binary-state check verifies every weight.
No random sampling or external packages. Python 3.10+.
"""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from fractions import Fraction as Q
import json

A=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
NEG=tuple(tuple(-z for z in x) for x in A)
def paired(V,bad):
    return tuple(tuple(k for k,v in enumerate(V) if v[bad]==s) for s in (1,-1))
def graph(x,y):
    return tuple(tuple(sorted(e)) for e in zip(x,y))
def sample(s,m):
    for x,y in product(permutations(range(m),s),repeat=2):
        if all((u<2)!=(v<2) for u,v in zip(x[:3],y[:3])) and (s==3 or x[3]==y[3]==4):
            yield x,y
def classes(V,p):
    cls={v:u for u,pair in enumerate(p) for v in pair}
    return tuple(cls[v] for v in range(len(V)))
def real(V,p,s):
    # Ordered endpoint by block. At the optional loop use the only unordered pair.
    c=classes(V,p)
    out=Counter()
    for x,y in product(permutations(range(4),3),permutations(range(4,8),3)):
        if all(V[u][k]!=V[v][k] for k,(u,v) in enumerate(zip(x,y))):
            g=tuple((c[u],c[v]) for u,v in zip(x,y))
            if s==4:
                assert V[8][3]!=V[9][3]
                g+=((4,4),)
            out[g]+=1
    return out
def by_states(V,p,x,y,ways):
    # Each nontrivial undirected component has two orientations. Loops
    # have one orientation and two states where they cross.
    live=sorted(set(x)|set(y))
    ok=0
    for bits in product(range(2),repeat=len(live)):
        w=dict(zip(live,bits))
        ok+=all(V[p[u][w[u]]][i]!=V[p[v][1-w[v]]][i] for i,(u,v) in enumerate(zip(x,y)))
    return Q(ok,ways * (2**sum(u==v for u,v in zip(x,y))))
def describe(V,b1,b2):
    s=len(V[0])
    p=paired(V[:4],b1)+tuple(tuple(z+4 for z in e) for e in paired(V[4:8],b2))
    if s==4:p+=((8,9),)
    F=real(V,p,s)
    inp=list(sample(s,len(V)//2))
    ways=Counter(graph(x,y) for x,y in inp)
    assert set(F)<=set(ways)
    hist=Counter()
    dirs=defaultdict(Counter)
    witness=None
    for x,y in inp:
        g=graph(x,y)
        w=Q(F[g],ways[g])
        assert w==by_states(V,p,x,y,ways[g])
        hist[w]+=1
        dirs[''.join('A' if u<2 else 'B' for u in x[:3])][w]+=1
        if w>1 and witness is None:
            witness=dict(alpha=x,beta=y,edge_lists=F[g],orientation_count=ways[g],W=str(w))
    N=sum(hist.values())
    assert N==96
    Sw=sum(w*n for w,n in hist.items())
    assert Sw==sum(F.values())
    D=sum(max(0,1-w)*n for w,n in hist.items())
    X=sum(max(0,w-1)*n for w,n in hist.items())
    assert D-X==N-Sw
    return dict(mark_A=b1,mark_B=b2,pairs=p,N=N,F=int(Sw),loss=str(D-X),
        deficit=str(D),excess=str(X),histogram={str(w):n for w,n in sorted(hist.items())},
        max_weight=str(max(hist)),witness=witness,directions={t:dict(F=str(sum(w*n for w,n in d.items())),N=sum(d.values()),max_weight=str(max(d))) for t,d in sorted(dirs.items())})
def analyze(V):
    rows=[describe(V,i,j) for i,j in product(range(3),repeat=2)]
    anti=Counter(V)==Counter(tuple(-u for u in v) for v in V)
    return dict(words=[''.join('+' if u==1 else '-' for u in v) for v in V],
        admits_common_pairing=anti,rows=rows)
def main():
    assert __debug__
    V=A+NEG
    W=tuple(v+(v[0] if i<4 else -v[0],) for i,v in enumerate(V))+((1,1,1,1),(-1,-1,-1,-1))
    for t in (V,W,A+A):
        for j in range(len(t[0])):assert sum(v[j] for v in t)==0
    data={k:analyze(t) for k,t in [('antipodal',V),('extended',W),('same_parity',A+A)]}
    assert data['antipodal']['admits_common_pairing'] and not data['extended']['admits_common_pairing']
    assert all(z['max_weight']=='2' for k in ('antipodal','extended') for z in data[k]['rows'])
    assert all((z['max_weight']=='2')==(z['mark_A']==z['mark_B']) for z in data['same_parity']['rows'])
    # Even the finer choice using only source-block directions fails here.
    for key in ('antipodal','extended'):
        rows=data[key]['rows']
        for record in rows:
            common=record['mark_A']==record['mark_B']
            assert record['N']==96 and record['F']==80
            assert record['histogram']==({'0':48,'1':16,'2':32} if common else {'1/2':48,'1':40,'2':8})
        assert len(rows[0]['directions'])==6
        for t in rows[0]['directions']:
            possible=[r['directions'][t] for r in rows if Q(r['directions'][t]['max_weight'])<=1]
            assert possible and all(r['N']==16 and r['F']=='12' for r in possible)
    for r in data['same_parity']['rows']:
        assert r['N']==96 and r['F']==64
        assert r['histogram']==({'0':56,'1':16,'2':24} if r['mark_A']==r['mark_B'] else {'0':8,'1/2':48,'1':40})
    print(json.dumps(data,indent=2))
if __name__=='__main__':main()
