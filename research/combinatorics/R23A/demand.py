"""Check the directed girth rule on all 28 orbits of four.py.
Run python3 -B demand.py in this directory. Deterministic, no seed.
The graph is built before computing any quadratic cost ratios.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from four import A, B, Z, cost, cycles, levels, orbits, score, turn

def graph(R):
    # Edge i->j with label x means that row i wants to receive x from row j.
    own = [min(score(t)[x] for x in t) for t in R]
    ext = [max(score(t)[x] for x in Z if x not in t) for t in R]
    return [[(j,x) for j,t in enumerate(R) if i!=j for x in t
             if score(t)[x]==own[j] and score(s)[x]==ext[i]]
            for i,s in enumerate(R)]

def girth(edges):
    for k in range(2,len(edges)+1):
        for p in permutations(range(len(edges)),k):
            if all(any(j==b for j,x in edges[a]) for a,b in zip(p,p[1:]+p[:1])):
                return k
    return None

def synthesize(edges):
    # On the girth-four class every row has exactly one labelled demand.
    assert all(len(out)==1 for out in edges)
    incoming = {j:x for ((j,x),) in edges}
    assert len(incoming)==4
    i = 0
    v = []
    for _ in range(4):
        v.append(incoming[i])
        i = edges[i][0][0]
    assert i==0 and len(set(v))==4
    return tuple(v)

def main():
    counts = Counter()
    missed = 0
    for R,m in orbits():
        edges = graph(R)
        k = girth(edges)
        counts[k] += m
        predicted = 4 if k==4 else 2
        operation = synthesize(edges) if predicted==4 else None
        lev = levels(R)
        e = min(val for val,opts in lev)
        actual = next(j for j,(val,opts) in enumerate(lev,2) if val==e)
        assert predicted==actual
        if k==4:
            assert R in (A,B) and lev[2][1]==[(8,32,operation)]
            assert cost(turn(R,operation))==0
            print('A' if R==A else 'B', 'point requests by row',
                  [x for ((j,x),) in edges], 'outgoing cycle', operation)
        elif k==2:
            # A shortest directed cycle need not minimize the ratio itself.
            pairs = {(x,y) for i,row in enumerate(edges) for j,y in row
                     for h,x in edges[j] if h==i}
            best = min(F(d*d,4*g) for d,g,v in cycles(R,2) if v in pairs)
            if best>e:
                missed += m
    assert counts=={2:4000,4:288,None:240}
    assert missed==816
    print('Directed girth 2, 4, acyclic',counts[2],counts[4],counts[None])
    print('Girth 2 but all graph swaps strictly suboptimal',missed)
    print('PASS')

if __name__=='__main__':
    main()
