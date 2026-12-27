"""From an unlabelled binary incidence table to a certified representation.
Input rows are distinct possible worlds, columns are events, with no scopes.
The code never receives hidden domains or a list of allowed coordinate sizes.
"""
from collections import Counter,deque
from fractions import Fraction
from itertools import combinations,product,permutations
from math import prod,factorial,isqrt
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('enable assertions')


def powerset(T):
    T=tuple(sorted(T))
    for k in range(len(T)+1):
        yield from map(frozenset,combinations(T,k))


def components(graph):
    left=set(range(len(graph)))
    while left:
        todo=[min(left)]
        seen=set(todo)
        while todo:
            i=todo.pop()
            for j in graph[i]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        left-=seen
        yield tuple(sorted(seen))


def dist(graph,i):
    d={i:0}
    todo=deque([i])
    while todo:
        x=todo.popleft()
        for y in graph[x]:
            if y not in d:
                d[y]=d[x]+1
                todo.append(y)
    return d


def positives(T):
    return [frozenset(j for j,v in enumerate(t) if v) for t in T]


def quotients(P,x):
    """Multiplicative inversion of local fibre cardinalities."""
    r={}
    for A in powerset(P[x]):
        count=sum(P[x]-A<=p for p in P)
        r[A]=Fraction(count,1)/prod(v for B,v in r.items() if B<A)
    return {A:v for A,v in r.items() if v!=1}


def loss_graph(P):
    adj=[]
    for x,s in enumerate(P):
        losses=[s-u for u in P]
        if losses.count(frozenset())!=1:
            raise ValueError('positive records must form an antichain')
        minimal={v for v in losses if v and not any(u and u<v for u in losses)}
        adj.append({i for i,v in enumerate(losses) if v in minimal})
    if any(i not in adj[j] for i,N in enumerate(adj)for j in N):
        raise ValueError('asymmetric minimal losses')
    return adj


def recognize(T):
    """Returns a product certificate on the identifiable class.
    It rejects a disconnected minimal-loss graph as unresolved.
    """
    P=positives(T)
    adj=loss_graph(P)
    if len(list(components(adj)))!=1:
        raise ValueError('context needed')
    lines={}
    for j in sorted(adj[0]):
        lines.setdefault(P[0]-P[j],[0]).append(j)
    D=[dist(adj,i) for i in range(len(T))]
    axes=list(lines.values())
    sizes=tuple(map(len,axes))
    if prod(sizes)!=len(T):
        raise ValueError('bad volume')
    def project(i,line):
        a=[D[i][k] for k in line]
        if a.count(min(a))>1:
            raise ValueError('projection tie')
        return a.index(min(a))
    words=[tuple(project(i,line) for line in axes) for i in range(len(T))]
    if len(set(words))!=len(T):
        raise ValueError('not bijective')
    # A final comparison is essential: local integer counts need not glue.
    by_scope={}
    for j in range(len(T[0])):
        hit=[w for w,p in zip(words,P) if j in p]
        if not hit:
            raise ValueError('dead event')
        J=tuple(i for i in range(len(axes))if len({v[i] for v in hit})==1)
        value=tuple(hit[0][i] for i in J)
        if any((j in p)!=(tuple(v[i] for i in J)==value) for v,p in zip(words,P)):
            raise ValueError('not an exact cylinder')
        by_scope.setdefault(J,Counter())[value]+=1
    for J,cnt in by_scope.items():
        if len(cnt)!=prod(sizes[i] for i in J) or len(set(cnt.values()))!=1:
            raise ValueError('not a full menu')
    stars=[{J for J in by_scope if i in J} for i in range(len(axes))]
    if any(s<=t or t<=s for s,t in combinations(stars,2)):
        raise ValueError('incidence nested')
    return sizes,{J:next(iter(cnt.values())) for J,cnt in by_scope.items()},words


def separate(T):
    """Only split columns at a certified Cartesian product.
    For arbitrary data, higher-order dependencies may join distinct components.
    """
    C=[{i for i,t in enumerate(T)if t[j]}for j in range(len(T[0]))]
    graph=[{j for j,Y in enumerate(C)if len(X&Y)*len(T)!=len(X)*len(Y)}for X in C]
    parts=[sorted(set(tuple(t[j] for j in B) for t in T))for B in components(graph)]
    if prod(map(len,parts))!=len(T):
        raise ValueError('pairwise independence did not give a product')
    return parts


def board(T):
    """Recognize an unlabelled complete permutation menu of order k>=3."""
    k=isqrt(len(T[0]))
    if k<3 or k*k!=len(T[0]) or factorial(k)!=len(T):
        raise ValueError('board sizes')
    X=[{i for i,t in enumerate(T) if t[j]} for j in range(k*k)]
    N=[{j for j,w in enumerate(X) if j==i or not w&v}for i,v in enumerate(X)]
    lines=sorted({tuple(sorted(v&N[j])) for i,v in enumerate(N)for j in v if i!=j})
    if len(lines)!=2*k or set(map(len,lines))!={k}:
        raise ValueError('not a board')
    sides=list(components([{i for i,u in enumerate(lines) if not set(u)&set(v)}
                           for v in lines]))
    if sorted(map(len,sides))!=[k,k]:
        raise ValueError('board orientations')
    r,c=([lines[i] for i in s] for s in sides)
    symbols=[next(iter(set(a)&set(b))) for a,b in product(r,c) if len(set(a)&set(b))==1]
    if sorted(symbols)!=list(range(k*k)):
        raise ValueError('not cells')
    if {tuple(t[j] for j in symbols)for t in T}!={
        tuple(p[i]==j for i in range(k)for j in range(k)) for p in permutations(range(k))}:
        raise ValueError('not all permutations')
    return k


def classify(T):
    result=[]
    for U in separate(T):
        coeffs=[quotients(positives(U),i) for i in range(len(U))]
        if any(q.denominator!=1 for r in coeffs for q in r.values()):
            k=board(U)
            if k==3:
                assert all(list(r.values()).count(Fraction(3,4))==1 for r in coeffs)
            result.append(('permutation',k))
        else:
            sizes,scopes,words=recognize(U)
            if sizes==(2,)*4:
                assert len(scopes)==4 and all(len(J)==2 for J in scopes)
                assert all(sum(i in J for J in scopes)==2 for i in range(4))
            result.append(('axes',tuple(sorted(sizes)),tuple(sorted((len(J),v) for J,v in scopes.items()))))
    return sorted(result)


def main():
    cases=json.loads(Path(__file__).with_name('cases.json').read_text())
    print('Only varying response columns are used. Model input = unordered Boolean rows.')
    for case in cases:
        T=[tuple(x=='1' for x in s) for s in case['replies']]
        assert len(T)==len(set(T))
        out=classify(T)
        assert classify([t[::-1] for t in T[::-1]])==out
        i=case['id']
        if out:
            print(i,len(T),len(T[0]),out)
        if i==0:
            assert out==[('permutation',3)]*2
        if i==27:
            assert out==[('axes',(2,)*4,((2,1),)*4)]
            sizes,scopes,words=recognize(T)
            print('27 unnamed scopes',sorted(scopes))
            print('27 row codes',words)
    print('constant records',sum(len(c['replies'])==1 for c in cases))
    print('PASS')


if __name__=='__main__':
    main()
