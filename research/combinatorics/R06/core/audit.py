"""Independent orbit counts and direct checks of equality for small m."""
from itertools import combinations,combinations_with_replacement,permutations,product
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import cache
from math import perm
from csv import DictReader
import json

def burnside(b):
    A=[sum(1<<x for x in s) for s in combinations(range(8),b)]
    total=[0]*8; acts=[]
    for p,q,j in product(permutations(range(b)),permutations(range(8-b)),range(1+(b==4))):
        C=[1<<(i+4*j) for i in p]+[1<<(i+b*(1-j)) for i in q]
        g={x:(255*j)^sum(C[i] for i in range(8) if x>>i&1) for x in A}
        assert g[(1<<b)-1]==(1<<b)-1
        acts.append(g)
        seen=set();h=[1]+[0]*7
        for x in A:
            if x in seen:continue
            c=0
            while x not in seen:seen.add(x);x=g[x];c+=1
            for k in range(c,8):h[k]+=h[k-c]
        total=[a+v for a,v in zip(total,h)]
    assert len(acts)==perm(b,b)*perm(8-b,8-b)*(1+(b==4))
    assert not any(x%len(acts) for x in total)
    tab={int(r['size']):r for r in DictReader(open(f'core{b}.csv'))}
    assert all(int(tab[t]['anchored_orbits'])==total[t-1]//len(acts) for t in range(4,9))
    return A,acts,total

def main():
    counts={}
    for b in (2,3,4):
        A,acts,total=burnside(b)
        counts[b]=[x//len(acts) for x in total]
    @cache
    def classes(t):
        if t==1:return {(15,)}
        J=set()
        for T in classes(t-1):
            for x in A:
                J.add(tuple(sorted(T+(x,))))
        reps=[]
        while J:
            T=J.pop()
            reps.append(T)
            for g in acts:J.discard(tuple(sorted(g[x] for x in T)))
        assert len(reps)==total[t-1]//1152
        return reps
    @cache
    def F(m,T):
        dp={0:1}
        for a in T:
            P=[1<<i for i in range(2*m) if a>>i&1]
            N=[1<<i for i in range(2*m) if not a>>i&1]
            assert len(P)==len(N)==m
            edges=[p|q for p in P for q in N];nxt=defaultdict(int)
            for x,w in dp.items():
                for e in edges:
                    if not x&e:nxt[x|e]+=w
            dp=nxt
        return sum(dp.values())
    @cache
    def H(m,T):
        # Distances use the two orientations identically.
        S=sum(2*d*(m-d) for a,b in combinations(T,2) for d in [(a&~b).bit_count()])
        return Q(S,m*m*(m-1))-(m-len(T)+1)*(1-Q(F(m,T),perm(m,len(T))**2))
    def eq(m,T):
        c=Counter(min(x,(1<<(2*m))-1-x) for x in T)
        if max(c.values())>=len(T)-1:return True
        if len(c)!=2:return False
        x,y=c;d=(x^y).bit_count()//2
        return min(d,m-d)==1
    tests={}
    for m,t in [(4,4),(5,4),(5,5)]:
        z=0
        for R in classes(t):
            T=tuple(x+256*(m-4) for x in R)
            gap=H(m,T)-sum(H(m,U) for U in combinations(T,3))
            assert gap>=0 and (gap==0)==eq(m,T),(m,T,gap)
            z+=int(gap==0)
        tests[str((m,t))]=dict(orbits=len(classes(t)),equal=z)
    print(json.dumps(dict(anchored_orbits=counts,direct_tests=tests),indent=2))
if __name__=='__main__':
    assert __debug__
    main()
