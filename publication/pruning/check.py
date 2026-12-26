"""Exact arithmetic for the note. Python 3.10+, standard library, no random draws."""
from math import comb, factorial, log2
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction as Q
import json

def upper(H,r,T,a,b):
    assert b <= 2*a and 0 < a <= b
    R=[1]*(r+1)
    for _ in range(H):
        R=[1]+[a*b**(j-1)*sum(comb(j,i)*R[i]*R[j-i] for i in range(j+1))
               for j in range(1,r+1)]
    d=T+r-1
    return Q(R[r]*b**d,r**r*a**d*b**(H*r))

def uncolored(H,r,T):
    # Exact count, indexed by (positive number of marked leaves, cover size).
    row=[{} for _ in range(r+1)]
    row[1][0]=1
    for _ in range(H):
        nxt=[{} for _ in row]
        for j in range(1,r+1):
            v=nxt[j]
            for c,n in row[j].items():
                if c<T: v[c+1]=2*n
            for i in range(1,j):
                for c,n in row[i].items():
                    for d,m in row[j-i].items():
                        if c+d<=T: v[c+d]=v.get(c+d,0)+n*m
        row=nxt
    return sum(row[r].values())

def uniform(r,K,T):
    # Polynomial value at base 2^s, modulo base^(T+1). Each nonempty
    # coefficient counts at most L^r choices. No coefficient can carry.
    L=r*2**K
    s=(L**r).bit_length()
    mask=(1<<((T+1)*s))-1
    @lru_cache(None)
    def dp(n,start,S):
        if n==1: return int(S==1<<start)
        u=1<<(n.bit_length()-2)
        l=min(2*u,n-u)
        def left(A): return dp(l,start,A)
        def right(A): return dp(n-l,(start+l)%r,A)
        v=(left(S)+right(S))<<s
        A=(S-1)&S
        while A:
            v+=left(A)*right(S^A)
            A=(A-1)&S
        return v&mask
    v=dp(L,((1<<(L-1).bit_length())-L)%r,(1<<r)-1)
    ans=sum((v>>(s*j))&((1<<s)-1) for j in range(T+1))
    dp.cache_clear()
    return ans

def toy():
    # Direct subset enumeration on a perfect tree. Labels are 0-indexed.
    cases=0
    for H in (1,2,3):
        n=2**H
        for r in (1,2,3):
            for colors in product(range(r),repeat=n):
                C=[0]*(n+1)
                for S in combinations(range(n),r):
                    if len({colors[u] for u in S})<r: continue
                    P={(u+n)>>i for u in S for i in range(1,H+1)}
                    C[len(P)-r+1]+=1
                for T in range(n+1):
                    for a,b in [(1,2),(3,5),(1,1)]:
                        assert sum(C[:T+1])<=small_ub(H,r,T,a,b)
                        cases+=1
                if H==2 and r==2 and colors in [(0,0,1,1),(0,1,0,1)]:
                    assert sum(C[:2])==(0 if colors[1]==0 else 2)
    return cases
small_ub=lru_cache(None)(upper)

def run():
    rows=[]
    for H,r,T,a,b in [(20,7,94,3,5),(20,8,90,8,15),(24,5,102,4,5),
                      (24,6,93,6,11),(20,8,86,8,15)]:
        U=upper(H,r,T,a,b)
        assert U<2**(103+r)
        rows.append(dict(H=H,r=r,T=T,z=[a,b],U=str(U),log2U=log2(U),thresh_exp=103+r))
    M=uncolored(20,8,86)
    assert M==2744470056250970054305056175292416
    assert 1429*U<76*M and 2**5291*76**1250 < 1429**1250
    floors=[]
    for H,r0,T0,cut in [(20,7,95,9),(24,6,94,7)]:
        for w in [16,21,95,96,256]:
            F=52+(w+49)*r0+16*T0
            if H==24: F=min(F,52+5*(w+49)+16*103)
            for r in range(1,1+(F-53)//(49+w)):
                T=(F-53-r*(49+w))//16
                if r < (7 if H==20 else 5): u=Q(2**(H*r),r**r)
                elif r>=cut: u=Q(factorial(r)*(H+1)**(r-1)*2**T,r**r)
                else:
                    a,b={(20,7):(3,5),(20,8):(8,15),(24,5):(4,5),(24,6):(6,11)}[H,r]
                    u=upper(H,r,T,a,b)
                assert u<2**(103+r)
                floors.append(dict(H=H,w=w,F=F,r=r,T=T,upper=str(u)))
    fixed=[]
    for r,K,T in [(7,17,100),(6,21,99),(6,19,98),(6,20,98),(6,21,98),(7,18,94),(7,19,94)]:
        A=uniform(r,K,T)
        g=max(0,128+r-r*K)
        ok=g<=25 and 2**(r*K+g)<=A*2**25
        assert ok==((r,K,T) in [(7,17,100),(6,21,99)])
        fixed.append(dict(r=r,K=K,T=T,A=A,g=g,passes=ok,log2A=log2(A)))
    return dict(config={'seed':None,'arithmetic':'integer and rational, logs display only',
                        'output':'checks.json','scope':'finite comparisons, not a Lean build'},
                pruning=rows,M=M,log2M=log2(M),loss_lower_display=log2(M/U),
                toy_comparisons=toy(),uniform=fixed,floors=floors)
if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O so assertions are enabled.')
    print(json.dumps(run(),indent=2,sort_keys=True))
