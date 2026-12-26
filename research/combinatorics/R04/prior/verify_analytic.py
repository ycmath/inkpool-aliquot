"""Formal integer polynomials for the four-cut identity, Python 3.10+."""
from itertools import combinations
from math import factorial, prod
from collections import Counter
from functools import reduce
from operator import xor
import json

# Each monomial is a sorted tuple of variable names, with repetitions.
class Poly(dict):
    def __init__(self,x):
        if isinstance(x,int):x={():x} if x else {}
        if isinstance(x,str):x={(x,):1}
        super().__init__(x)

    def __add__(self,b):
        d=Counter(self)
        d.update(Poly(b))
        return Poly({key:v for key,v in d.items() if v})

    __radd__=__add__

    def __neg__(self):
        return Poly({key:-v for key,v in self.items()})

    def __sub__(self,b):
        return self+(-Poly(b))

    def __rsub__(self,b):
        return -self+b

    def __mul__(self,b):
        d=Counter()
        b=Poly(b)
        for key,v in self.items():
            for h,w in b.items():
                d[tuple(sorted(key+h))]+=v*w
        return Poly({key:v for key,v in d.items() if v})

    __rmul__=__mul__

    def __pow__(self,e):
        assert isinstance(e,int) and e>=0
        return prod([self]*e,start=Poly(1))

def partitions(index):
    """Each labeled set partition once, by insertion of its last element."""
    if not index:
        yield []
        return
    for blocks in partitions(index[:-1]):
        yield blocks+[[index[-1]]]
        for i,v in enumerate(blocks):
            yield blocks[:i]+[v+[index[-1]]]+blocks[i+1:]

def inversion_count(L,stats):
    # Labels i have two oriented endpoints indexed by 2*i, 2*i+1.
    hit=Counter()
    t=len(L)
    count=0
    for partition in partitions([j for i in L for j in (2*i,2*i+1)]):
        count+=1
        weights=(-1)**t
        monomial=['n']*len(partition)
        for block in partition:
            k=len(block)
            u=reduce(xor,(1<<(j//2) for j in block),0)
            if u.bit_count()==1:break
            weights*=(-1)**(k-1)*factorial(k-1)
            if u:monomial.append('s'+str(u))
        else:
            hit[tuple(sorted(monomial))]+=weights
    assert count==[1,2,15,203,4140][t]
    stats[t]+=count
    return Poly({k:v for k,v in hit.items() if v})

def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    n=Poly('n')
    labels=tuple(range(4))
    I=list(combinations(labels,2))
    x={(i,j):Poly('s'+str((1<<i)|(1<<j)))for i,j in I}
    y=[Poly('s'+str(15^(1<<i)))for i in labels]
    z=Poly('s15')
    D=lambda L:sum((1-x[e]**2 for e in combinations(L,2)),Poly(0))
    triangles=lambda L:prod(x[e]for e in combinations(L,2))
    G=lambda L:1-sum(x[e]**2 for e in combinations(L,2))+2*triangles(L)
    H=sum(G(L)for L in combinations(labels,3))
    Y=sum(t**2 for t in y)
    X=sum(x[i,j]*y[i]*y[j]for i,j in I)
    opp=[(x[I[i]],x[I[-1-i]])for i in range(3)]
    U=[r*s for r,s in opp]
    R=sum((1-r**2)*(1-s**2)for r,s in opp)
    P=D(labels)-3+sum(u*v for u,v in combinations(U,2))
    Z=sum(1-r**2-s**2+r*s*z for r,s in opp)
    B=sum(1-r**2-s**2+z**2 for r,s in opp)
    Q=n**2-12*n+24
    from itertools import permutations
    def entry(i,j):return x[min(i,j),max(i,j)] if i!=j else 1
    det=sum((-1)**sum(a>b for a,b in combinations(p,2))*
            prod(entry(i,p[i]) for i in labels)for p in permutations(labels))
    assert 2*P==H+R-det
    stats=Counter()
    terms=[]
    all_assignments=Poly(0)
    for t in range(5):
        for L in combinations(labels,t):
            v=inversion_count(L,stats)
            aligned=prod(range(1,2*t,2))*prod(n-2*i for i in range(t))
            diff=v-aligned
            if t<=1:expected=0
            if t==2:expected=-2*n**2*D(L)
            if t==3:
                i=next(i for i in labels if i not in L)
                expected=-6*n**2*(n-4)*D(L)+4*n**2*(n*G(L)-4*y[i]**2)
            if t==4:
                T=n**2*(R+4*P)+n*(n-18)*H-4*(n-24)*Y-16*n*X-24*(n*Z-B)
                expected=-30*n**2*(n-4)*(n-6)*D(L)+4*n**2*T
            assert not diff-expected
            terms.append(len(v))
            all_assignments+=v*prod(n-i for i in range(2*t,8))
    target=prod(n-2*i for i in labels)**2-2*n**2*(n-2)*(n-4)**2*(n-6)*D(labels)
    slack=n**2*(R+4*P)+n*Q*H-4*(Q-6)*Y-16*n*X-24*(n*Z-B)
    assert not all_assignments-target-4*n**2*slack
    c=n**3*2-29*n**2+96*n+48
    assert c==2*n*Q+3*n**2-8*(Q-6)-48*(n-4)
    w=n-10
    assert c==108+116*w+31*w**2+2*w**3
    print(json.dumps(dict(seed=None,partitions_by_order=stats,
        labeled_subsets=len(terms),monomial_counts=terms,
        final_difference_terms=len(all_assignments-target-4*n**2*slack),
        gram_identity=True),indent=2))

if __name__=='__main__':main()
