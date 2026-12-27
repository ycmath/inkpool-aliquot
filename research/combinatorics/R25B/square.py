"""Turn the 27th (zero-based) signature geometry into an exact movement metric.
R24C's modules are loaded from source24. online.py re-evaluates the edge costs.
"""
from collections import Counter,defaultdict
from itertools import combinations,product,permutations
from fractions import Fraction as F
from functools import cache
from adaptive import templates,table,addtarget,energy,answer
from online import rot,edge,replay,val

if not __debug__:
    raise RuntimeError('enable assertions')


def swaps(M):
    return [tuple(sorted(v)) for t,u in combinations(M,2) for v in product(t,u)]


def norm(M):
    return tuple(sorted(M))


def step(a,b):
    return tuple(sorted(set(a)^set(b)))


def edges_after(M):
    return [(v,norm(rot(M,v))) for v in swaps(M)]


def process():
    R,queries,W=table(*templates(),27)
    cap=4*(energy(R)+answer(R)[1])
    assert cap==17
    worlds=defaultdict(list)
    targets=defaultdict(set)
    for w in W:
        s=frozenset(q for q,b in zip(queries,w[0]) if b)
        assert s==w[1]
        worlds[s].append(w[2])
        targets[s].update(addtarget(w))
    S=sorted(worlds,key=sorted)
    assert len(S)==16 and all(len(s)==4 and len(worlds[s])==16 for s in S)
    qs=sorted(set().union(*S))
    assert len(qs)==16
    cells={q:frozenset(i for i,s in enumerate(S)if q in s) for q in qs}
    adjacent=lambda i,j:len(S[i]&S[j])==2
    assert all(sum(adjacent(i,j) for j in range(16))==4 for i in range(16))
    section={}
    for q,U in cells.items():
        assert len(U)==4 and all(sum(adjacent(i,j) for j in U)==2 for i in U)
        M=rot(R,q)
        models=[p for i in sorted(U) for p in worlds[S[i]]]
        assert len(models)==64 and all(edge(R,M,q,p)==(16,8,16,17) for p in models)
        region={}
        for i in sorted(U):
            assert len(targets[S[i]])==167
            for T in targets[S[i]]:
                assert T not in region
                region[T]=i
        assert len(region)==668
        # Exhaust every neighbour of every possible goal. The quotient graph
        # has four vertices, with no diagonal, even without the height bound.
        frequencies=Counter()
        for T,i in region.items():
            for _,V in edges_after(T):
                if V in region and region[V]!=i:
                    j=region[V]
                    frequencies[i,j]+=1
        assert set(frequencies)=={(i,j) for i in U for j in U if adjacent(i,j)}
        assert sum(frequencies.values())==2648
        # Select universal representatives one exchange away, then lift edges.
        options={i:[] for i in U}
        for v,T in edges_after(M):
            if T not in region:
                continue
            i=region[T]
            if (all(val(T,p)==0 for p in worlds[S[i]]) and
                max(edge(M,T,v,p)[-1] for p in models)<=cap):
                options[i].append(v)
        def valid(A):
            for i,j in frequencies:
                v=step(A[i],A[j])
                T=rot(M,A[i])
                if v not in swaps(T) or norm(rot(T,v))!=norm(rot(M,A[j])):
                    return False
                if max(edge(T,rot(T,v),v,p)[-1] for p in models)>cap:
                    return False
            return True
        A=next(d for vv in product(*(options[i] for i in sorted(U)))
               for d in [dict(zip(sorted(U),vv))] if valid(d))
        section[q]=A
        spoke=max(edge(M,rot(M,v),v,p)[-1] for v in A.values() for p in models)
        rim=max(edge(rot(M,A[i]),rot(M,A[j]),step(A[i],A[j]),p)[-1]
                for i,j in frequencies for p in models)
        assert spoke==12 and rim==F(122,9)
        if q==(2,3):
            print('initial',q,'regions',len(region),'crossing directed transitions',
                  sum(frequencies.values()),'representatives',A)
            print('worst spoke and rim in C units',F(spoke,4),F(rim,4))
    print('all 16 first swaps verified, all 64 worlds per swap including stopped worlds')

    @cache
    def shared(U):
        return frozenset.intersection(*(S[i] for i in U))

    @cache
    def program(U):
        if not shared(U):
            return None
        q=min(shared(U))
        A=section[q]
        # One vertex, an edge, a diagonal, a three-vertex path or a full square.
        visits=next(v for k in range(len(U),5)for v in permutations(sorted(A),k)
                    if U<=set(v) and all(adjacent(a,b)for a,b in zip(v,v[1:])))
        path=(q,A[visits[0]])+tuple(step(A[i],A[j]) for i,j in zip(visits,visits[1:]))
        diagonal=len(U)==2 and len(shared(U))==1
        lower=1+len(U)+int(diagonal)
        assert len(path)==lower
        group=[p for i in U for p in worlds[S[i]]]
        ends=replay(R,group,path,2,cap)
        assert max(ends)==lower
        return path

    family=sorted({frozenset(s) for B in cells.values() for k in range(1,5)
                   for s in combinations(sorted(B),k)},key=lambda s:(len(s),sorted(s)))
    stats=Counter((len(U),len(shared(U)),len(program(U))) for U in family)
    print('remaining signatures, shared first swaps, exact movements',sorted(stats.items()))
    assert stats=={(1,4,2):16,(2,2,3):32,(2,1,4):32,(3,1,4):64,(4,1,5):16}
    allsig=frozenset(range(16))
    def valset(U):
        return len(program(U)) if shared(U) else 100

    @cache
    def adaptive(U,b):
        value=valset(U)
        if b:
            for C in cells.values():
                a,d=U&C,U-C
                if a and d:
                    value=min(value,max(adaptive(a,b-1),adaptive(d,b-1)))
        return value

    # Adding a free question can never make execution harder. Hence a fixed
    # budget b <= 16 can use exactly b different questions.
    for b in range(7):
        hist=Counter()
        best={}
        for J in combinations(qs,b):
            pieces=[allsig]
            for q in J:
                C=cells[q]
                pieces=[v for U in pieces for v in (U&C,U-C) if v]
            m=max(map(valset,pieces))
            hist[m]+=1
            best.setdefault(m,J)
        result=adaptive(allsig,b),min(hist)
        assert result==([(100,100)]*3+[(5,5),(3,4),(2,3),(2,2)])[b]
        print(b,'adaptive, fixed',result,'optimal fixed sets',hist[result[1]],
              'example',best[result[1]],'hist (100=impossible)',sorted(hist.items()))
    print('PASS')


if __name__=='__main__':
    process()
