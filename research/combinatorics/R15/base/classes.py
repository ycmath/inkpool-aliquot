"""Exact classification up to original sign changes and coordinate permutations."""
from itertools import combinations, permutations
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")


def generate(E):
    # The nine non-reference labels are the edges of a cubic graph.
    S=list(combinations(range(9),2))
    C=[frozenset(b) for b in combinations(range(9),4)
       if all(sum(v in E[i] for i in b) in (1,2) for v in range(6))]
    I=[frozenset(k for k,(i,j) in enumerate(S) if i in b and j in b) for b in C]
    R=[1 if set(E[i])&set(E[j]) else 2 for i,j in S]

    def dfs(choice,left,rem):
        if not rem:
            assert not any(R)
            yield tuple(sorted(choice))
            return
        w=min((sum(k in I[i] for i in left),k) for k in range(36) if R[k]>0)[1]
        L=set(left)
        for i in sorted(left):
            if w not in I[i]: continue
            L.remove(i)
            for j in I[i]: R[j]-=1
            sub=[j for j in L if all(R[k]>0 for k in I[j]) and 1<=len(C[i]&C[j])<=2]
            yield from dfs(choice+[i],sub,rem-1)
            for j in I[i]: R[j]+=1

    out=set(dfs([],range(len(C)),9))
    for z in sorted(out):
        B=[0]+[512+sum(1<<i for i,e in enumerate(E) if v in e) for v in range(6)]
        B+=[sum(1<<i for i in C[j])for j in z]
        assert len(set(B))==16
        assert all((x^y).bit_count() in (4,6) for x,y in combinations(B,2))
        yield tuple(sorted(B))


def norm(x):return x if x.bit_count()<=4 else x^1023


def canonical(B):
    best=None
    for b in B:
        D=[norm(x^b) for x in B if x!=b]
        star=[x for x in D if x&512]
        assert len(star)==6
        pairs=[tuple(v for v,x in enumerate(star) if x>>i&1) for i in range(9)]
        assert len(set(pairs))==9 and all(len(e)==2 for e in pairs)
        for p in permutations(range(6)):
            E=[tuple(sorted(p[v] for v in e)) for e in pairs]
            A=tuple(sorted(E))
            if best is not None and A>best[0]:continue
            coords=[A.index(e) for e in E]
            Z=tuple(sorted(sum(1<<coords[i] for i in range(9) if x>>i&1) for x in D if x<512))
            item=(A,Z)
            if best is None or item<best:best=item
    return best


def run():
    graphs=[[(i,j)for i in range(3)for j in range(3,6)],
            [*combinations(range(3),2),*combinations(range(3,6),2),*((i,i+3)for i in range(3))]]
    D={}
    for E,expected in zip(graphs,(22,4)):
        solutions=list(generate(E))
        assert len(solutions)==expected
        print('ordered graph edge set',E,'completions',len(solutions))
        for B in solutions:
            K=canonical(B)
            D.setdefault(K,[]).append(B)
    assert len(D)==5
    print('number of types',len(D))
    for K,Bs in D.items():
        B=Bs[0]
        V=Counter(abs(sum(1-2*((x&(t+512)).bit_count()%2)for x in B))
                  for t in range(512) if t.bit_count()==5)
        assert set(V)<={0,8,16} and V[8]+4*V[16]==36
        print('completions',len(Bs),'counts at 0, 1/4, 1/2',V[0],V[8],V[16],'B',B)
    return D


if __name__=='__main__':run()
