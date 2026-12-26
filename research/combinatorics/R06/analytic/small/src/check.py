"""Run from archive root. No optimisation or floating point comparisons."""
import csv,json
from math import factorial,comb
from fractions import Fraction as Q
from collections import Counter, defaultdict
from functools import cache
assert __debug__
def shapes(n,k):
    if not n:yield ()
    for i in range(min(n,k),0,-1):
        for t in shapes(n-i,i):yield (i,)+t
def contents(U):
    return ''.join(map(str,sorted(Counter(U).values(),reverse=True)))
def rho(n,d):
    return Q(comb(n//2,d//2),comb(n,d)) if d%2==0 else Q(0)
def multiset_orbits(n):
    # Independent Burnside count from cycles on unordered splits.
    split=[x for x in range(1<<(n-1)) if x.bit_count()==n//2]
    fs=[Q(0)]*(n+1)
    for lengths in shapes(n,n):
        p=[];i=0
        for j in lengths:p.extend([*range(i+1,i+j),i]);i+=j
        weight=Q(1)
        for d,t in Counter(lengths).items():weight/=d**t*factorial(t)
        unused=set(split);a=[1]+[0]*n
        while unused:
            x=min(unused);d=0
            while x in unused:
                unused.remove(x);d+=1
                x=sum(1<<p[i] for i in range(n) if x>>i&1);x=min(x,(1<<n)-1-x)
            for j in range(d,n+1):a[j]+=a[j-d]
        fs=[f+v*weight for f,v in zip(fs,a)]
    assert all(x.denominator==1 for x in fs)
    return [int(x) for x in fs]
@cache
def exact(n,T):
    # Inject slots successively, independently of Ryser's formula.
    h={0:1}
    for row in T:
        nxt=Counter()
        for mask,c in h.items():
            for i in range(n):
                if not (mask>>i)&1:
                    nxt[mask|(1<<i)]+=c*(1-2*((row>>i)&1))
        h=nxt
    return abs(sum(h.values()))*factorial(n-len(T))
def read():
    D={}
    with open('run/envelopes.csv') as f:
        for row in csv.DictReader(f):
            n,k,orb,sh,drop,mx,hi,lo,r,d,umax=map(int,row.values())
            assert orbits[n][k]==orb
            axes=[x for x in range(1<<(n-1)) if x.bit_count()==n//2]
            inp=tuple((r//100**j)%100 for j in reversed(range(k)))
            T=tuple(axes[q] for q in inp)
            assert contents(T)==str(sh) and inp.count(d)==drop
            t=list(T);t.remove(axes[d])
            assert exact(n,T)==hi and (not t or exact(n,tuple(t))==lo)
            assert hi+lo==mx and 0<=hi<=umax<=mx
            key=n,str(sh),drop
            assert key not in D
            D[key]=Q(mx,factorial(n)),Q(umax,factorial(n))
    return D
def verify(sh,D,solution):
    L=[i for i,m in enumerate(sh) for j in range(m)]
    n=len(L)
    q=Q(solution['open']);assert q>=0
    total=q;cap=defaultdict(lambda:q)
    for key,ss in solution['routing'].items():
        p=Q(ss);assert p>0
        total+=p
        subsets=[0];used=0
        for cell in map(int,key.split()):
            assert 0<cell<1<<n and cell.bit_count()==2 and not cell&used
            subsets+=[x|cell for x in subsets]
            used|=cell
        for a in subsets[1:]:cap[a]+=p
    assert total<=1
    comparisons=odd=even=0
    for t in range(1,1<<n):
        U=[L[i] for i in range(n) if t>>i&1]
        if len(U)%2==0:
            assert cap[t]<=rho(n,len(U));even+=1
        else:odd+=1
        if len(U)==1:continue
        for i in range(n):
            if not t>>i&1:continue
            a,b=D[n,contents(U),U.count(L[i])]
            v=t
            if len(U)%2:
                assert b<=q
                v=t^(1<<i)
            assert a<=cap[v],(sh,t,v,i,a,cap[v])
            comparisons+=1
    return dict(q=str(q),p_used=str(total),partial_matchings=len(solution['routing']),
                even=even,odd=odd,adjacent=comparisons)
orbits={n:multiset_orbits(n) for n in (2,4,6,8)}
D=read()
sol=json.load(open('run/certificates.json'))
res={}
for n in orbits:
    for sh in shapes(n,n):
        if len(sh)>comb(n,n//2)//2:continue
        name=''.join(map(str,sh))
        res[name]=verify(sh,D,sol[name])
assert set(sol)==set(res)
print(json.dumps(dict(multi_orbits=orbits,envelopes=len(D),patterns=len(res),
        totals={k:sum(r[k] for r in res.values()) for k in ['partial_matchings','even','odd','adjacent']},
        checked=res),indent=2))
