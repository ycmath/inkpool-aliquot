"""Exhaustion of ambiguity patterns and construction of common optimal paths.
Inputs normalized under signed permutations of the six coordinates.
"""
from itertools import combinations,product,permutations
from fractions import Fraction as F
from collections import Counter
from ternary import folded,observe,solve
from blind import fixture

if not __debug__:
    raise RuntimeError("enable assertions")

L=[x for x in range(32)if x.bit_count()%2==0]
R=[x for x in range(32)if x not in L]
def S(x,y):
 return int((x^y).bit_count()!=3)
def all_switches():
 for x,X in combinations(L,2):
  for y,Y in product(R,R):
   if S(x,y)==S(X,Y)==1 and S(x,Y)==S(X,y)==0:yield x,X,y,Y
def compatible(a,b):
 if set(a)&set(b):return False
 x,X,y,Y=a
 z,Z,w,W=b
 # compare all 4 dot changes
 for s,t in product(range(2),repeat=2):
  if S(b[t],a[3-s])-S(b[t],a[2+s])+S(a[s],b[3-t])-S(a[s],b[2+t]):return False
 return True
def needs(a):
 x,X,y,Y=a
 return set(x for x in L if S(x,y)!=S(x,Y)) | set(y for y in R if S(x,y)!=S(X,y))
def explore(chosen,pool):
 covered=set().union(*map(set,chosen))
 req=set().union(*(needs(a)for a in chosen)) - covered
 if not req:
  yield chosen
  for i,b in enumerate(pool):yield from explore(chosen+[b],[c for c in pool[i+1:] if compatible(b,c)])
  return
 i=min(req,key=lambda v:sum(v in b for b in pool))
 for b in pool:
  if i in b:yield from explore(chosen+[b],[c for c in pool if compatible(b,c)])

K=[[15-2*(x^y).bit_count()*(6-(x^y).bit_count()) for y in range(32)]for x in range(32)]


def flip(pat):
    H=[r[:] for r in K]
    for x,X,y,Y in pat:
        for u,v in product((x,X),(y,Y)):
            H[u][v]=H[v][u]=2-H[u][v]
    return H


def alternatives():
    P=list(all_switches())
    assert len(P)==1920
    # At the first switched block put the even pair at 0,3. Nearest
    # neighbors are obtained by flipping coordinates outside {1,2}.
    for a in [(0,3,4,7),(0,3,4,11)]:
        stats=Counter()
        seen=set()
        for pat in explore([a],[b for b in P if compatible(a,b)]):
            key=frozenset(pat)
            if key in seen:
                continue
            seen.add(key)
            H=flip(pat)
            assert all(sum(H[x][z]==H[y][z]==5 for z in R)==2 for x,y in combinations(L,2))
            ok=folded(H)
            stats[len(pat),ok]+=1
            if ok:
                assert len(pat)==8
                yield pat,H
        print('normalized row',a,'completed switches',sorted(stats.items()))
        if a[-1]==7:
            assert stats=={(4,False):2,(8,False):8,(8,True):8}
        else:
            assert not stats


def lower(M,H):
    """All length 2 and 3 cycles. All longer cycles cost at least j/9."""
    score=[[sum(H[p][q] for p in r)//4 for q in range(32)] for r in M]
    for i,r in enumerate(M):
        for q in range(32):
            assert 4*score[i][q]==sum(H[p][q] for p in r)
            assert score[i][q]==4 if q in r else score[i][q]<=2
    best=F(4,9)
    for k in (2,3):
        for a in combinations(range(8),k):
            for tail in permutations(a[1:]):
                I=a[:1]+tail
                for v in product(*(M[i] for i in I)):
                    d=sum(4-score[i][y] for i,y in zip(I,v[1:]+v[:1]))
                    g=sum((15-H[x][y])//2 for x,y in zip(v,v[1:]+v[:1]))
                    best=min(best,F(d*d,4*g))
    assert best in (F(1,4),F(2,5))
    return best


def audit(M,G,steps,cap,base=48):
    """Replay a named schedule, in both candidate worlds."""
    A=list(M)
    def cost():
        return base-F(sum(H[x][y] for t in A for x in t for y in t),16)
    for H in G:
        A=list(M)
        current=cost()
        peak=current
        for x,y in steps:
            i,= [j for j,r in enumerate(A) if x in r]
            k,= [j for j,r in enumerate(A) if y in r]
            if i==k:
                return False
            A[i]=tuple((set(A[i])-{x})|{y})
            A[k]=tuple((set(A[k])-{y})|{x})
            finish=cost()
            q=F(15-H[x][y],4)
            t=max(0,min(1,(finish-current+q)/(2*q)))
            peak=max(peak,current*(1-t)+finish*t+q*t*(1-t))
            if peak>cap:
                return False
            current=finish
        if current or peak!=cap:
            return False
    return True


def shared(M,models):
    """Use only the decoded partition and unordered pair of Gram completions."""
    U,V=models
    cap=16+lower(M,U)
    assert cap==16+lower(M,V)
    # A parity class is recognized by the -1 entries. Match the two odd
    # labels of one row to the pair of even neighbors in another row.
    def blocks(anchor):
        P={x for x in range(32) if x==anchor or U[anchor][x]==-1}
        halves=[(tuple(sorted(set(r)&P)),tuple(sorted(set(r)-P))) for r in M]
        assert all(len(x)==len(y)==2 for x,y in halves)
        pi=[]
        for i,(_,q) in enumerate(halves):
            j,=[j for j,(p,_) in enumerate(halves) if j!=i and
                all(U[x][y]==V[x][y]==5 for x,y in product(q,p))]
            pi.append(j)
        assert sorted(pi)==list(range(8))
        unseen=set(range(8))
        while unseen:
            path=[min(unseen)]
            while pi[path[-1]]!=path[0]:
                path.append(pi[path[-1]])
            unseen-=set(path)
            yield [halves[i] for i in path]
    def solve_group(group):
        n=len(group)
        assert n in (2,4)
        # The group is audited with other rows already filled, equivalently
        # subtract 16-2*n from all starting, intermediate and target costs.
        for j in range(n):
            order=group[j:]+group[:j]
            for p in product((0,1),repeat=2*n):
                name=[]
                for i,pair in enumerate(order):
                    for z,s in enumerate(pair):
                        name.extend(s[::-1] if p[2*i+z] else s)
                rule=[(0,4),(1,5)] if n==2 else [(0,14),(10,0),(2,0),(6,2),(3,7),(7,11),(11,15)]
                route=[(name[x],name[y]) for x,y in rule]
                start=[tuple(name[i:i+4]) for i in range(0,4*n,4)]
                if audit(start,models,route,cap-16+2*n,base=6*n):
                    return route
        return None
    for anchor in (0,next(i for i in range(32) if U[0][i] in (5,-3))):
        groups=list(blocks(anchor))
        legs=[solve_group(t) for t in groups]
        if all(legs):
            path=sum(legs,[])
            assert audit(M,models,path,cap)
            return cap,path
    raise AssertionError('no joint plan')

if __name__=='__main__':
    out=Counter()
    for i,(M,H) in enumerate(alternatives()):
        read,truth,_,_=fixture(M,20261227+i)
        R0,models,E,S0,tries=solve(*observe(read,len(truth)))
        assert len(models)==2 and tries==256
        perm=[]
        for e in S0:
            x,=set.intersection(*(set(truth[j]) for j in e))
            perm.append(x)
        assert {tuple(t[x][y] for x,y in product(perm,repeat=2)) for t in (K,H)}=={
            tuple(y for r in t for y in r)for t in models}
        cap,path=shared(R0,models)
        out[cap,len(path)]+=1
        print(i,'peak',cap,'width 2','swaps',len(path),'reference-frame schedule',path)
    assert out=={(F(65,4),8):2,(F(82,5),14):6}
    print('PASS')
