"""Graphs of common admissible motions and transport along paths."""
from model import *

def moves(A,U,width=2,bound=F(17)):
    a = [energy(A,p) for p in U]
    n,m = bound.numerator,bound.denominator
    for k in range(2,width+1):
        for v in cycles(A,k):
            N = move(A,v)
            for c,p in zip(a,U):
                b = energy(N,p)
                if b*m>n:
                    break
                d,g = curve(v,p,c,b)
                if 0<d<2*g and d*d*m>4*g*(n-c*m):
                    break
            else:
                yield v,N

def explore(U,width=2,bound=F(17)):
    M = models(U)
    tree = {R:I}
    paths = {R:()}
    queue = [R]
    loops = {I:()}
    arcs = 0
    for A in queue:
        for v,N in moves(A,M,width,bound):
            arcs += 1
            p = comp(turn(v),tree[A])
            if N not in tree:
                tree[N] = p
                queue.append(N)
                paths[N] = paths[A]+(v,)
            else:
                g = comp(inv(tree[N]),p)
                word = paths[A]+(v,)+tuple(reverse(u) for u in paths[N][::-1])
                if g not in loops or len(word)<len(loops[g]):
                    loops[g] = word
    assert arcs%2==0
    return paths,arcs//2,loops

def run(word,M):
    t = I
    A = R
    h = F(16)
    for v in word:
        assert len({next(i for i,u in enumerate(A) if x in u) for x in v})==len(v)
        N = move(A,v)
        for p in M:
            a = energy(A,p)
            h = max(h,peak(a,*curve(v,p,a,energy(N,p))))
        t = comp(turn(v),t)
        A = N
        assert A==image(t,R)
    return A,t,h

def blockmap(g):
    s = tuple(block[g[t[0]]] for t in R)
    assert sorted(s)==list(range(4)) and all(s[block[x]]==block[g[x]] for x in I)
    return s

def closure(gens,base):
    seen = {base}
    todo = [base]
    for g in todo:
        for f in gens:
            h = comp(f,g)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return seen

def projected(loops):
    return sorted(map(tuple,closure({bytes(blockmap(g)) for g in loops},bytes(range(4)))))
