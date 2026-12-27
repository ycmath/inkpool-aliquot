"""Memory, conflict order and maximal future promises on permutation products."""
from itertools import permutations,combinations,product
from math import prod
from obstruction import blockers,maximal

if not __debug__:
    raise RuntimeError("enable assertions")


def subsets(n):
    return tuple(frozenset(S) for m in range(1,n+1) for S in combinations(range(n),m))


def contracts(n):
    """The upward closed families represented by their minimal survivors."""
    A=subsets(n)
    def visit(S,pool):
        if S:
            yield S
        for i,a in enumerate(pool):
            yield from visit(S+(a,),[p for p in pool[i+1:] if not a<=p])
    yield from visit((),A)


def bounds(shape,D):
    hits=[A for A in subsets(len(shape)) if all(A&S for S in D)]
    val=min(prod(shape[i] for i in A) for A in hits)
    order=max(sum(shape[i]-1 for i in S) for S in D)
    return val,order


def lift(shape,D):
    return frozenset(U for U in subsets(len(shape)) if any(S<=U for S in D))


def inverse(shape):
    n=len(shape)
    choices={lift(shape,d):bounds(shape,d) for d in contracts(n)}
    assert len(choices)==[0,1,4,18,166][n]
    count=0
    costs={prod(shape[i] for i in A) for A in subsets(n)}
    for M,h in product(sorted(costs),range(1,sum(shape)+1)):
        feasible=[p for p,(a,b) in choices.items() if a<=M and b<=h]
        actual={p for p in feasible if not any(p<q for q in feasible)}
        G=[A for A in subsets(n) if prod(shape[i] for i in A)<=M
           and max(shape[i]-1 for i in A)<=h]
        predicted={frozenset(U for U in subsets(n) if A&U)
                   for A in G if not any(A<B for B in G)}
        assert actual==predicted
        count+=1
    print('shape',shape,'all nonempty upward contracts',len(choices),'budgets',count)


def direct(shape):
    n=len(shape)
    perms=[list(permutations(range(k))) for k in shape]
    X=list(product(*perms))
    # Each fixed answer covers a cylinder of worlds. An encoder cell has
    # to admit at least one fixed answer for each allowed future request.
    answers=[]
    for i,k in enumerate(shape):
        answers.append([sum(1<<j for j,x in enumerate(X) if x[i][a]==b)
                        for a,b in product(range(k),repeat=2)])
    for D in contracts(n):
        masks=[(1<<len(X))-1]
        for request in D:
            masks=maximal(u&v for u in masks for i in request for v in answers[i])
        # Lower bound + a partition of that size.
        M,h=bounds(shape,D)
        assert max(s.bit_count() for s in masks)*M==len(X)
        H=next(U for U in subsets(n) if all(U&S for S in D) and prod(shape[i] for i in U)==M)
        groups={}
        for i,x in enumerate(X):
            k=tuple(x[j][0]for j in sorted(H))
            groups[k]=groups.get(k,0)|(1<<i)
        assert len(groups)==M and all(t in masks for t in groups.values())
        failures=blockers(masks,len(X))
        assert max(u.bit_count() for u in failures)==h
        print('direct',shape,'minimum survivors',[tuple(sorted(a)) for a in D],
              'messages',M,'largest minimal failure',h,'failure count',len(failures))


def witness(shape):
    """Failure is witnessed by transpositions, independently for each minimal S."""
    n=len(shape)
    for S in subsets(n):
        chosen=[]
        for i in sorted(S):
            for x in range(shape[i]-1):
                w=[list(range(k)) for k in shape]
                w[i][x],w[i][-1]=w[i][-1],w[i][x]
                chosen.append(w)
        def good(U):
            return {i for i in range(n) if any(len({w[i][a] for w in U})==1 for a in range(shape[i]))}
        assert good(chosen)==set(range(n))-S
        for i in range(len(chosen)):
            assert good(chosen[:i]+chosen[i+1:])>good(chosen)
    print('all extremal witnesses checked',shape)


if __name__=='__main__':
    for shape in [(3,),(4,),(3,3)]:
        direct(shape)
    for shape in [(3,),(3,3),(3,4,5),(3,4,5,6),(3,3,3,3)]:
        inverse(shape)
        witness(shape)
    print('PASS')
