"""Secondary check of every requested margin pair, with column labels restored."""
from itertools import combinations
from functools import cache
from math import factorial,prod
from collections import Counter
from groups import run, parts, matrices

@cache
def labeled(r,t):
    if not t:return int(not any(r))
    if t[0]>len(r):return 0
    ans=0
    for rows in combinations(range(len(r)),t[0]):
        rem=list(r)
        for i in rows:rem[i]-=1
        ans+=labeled(tuple(sorted((x for x in rem if x),reverse=True)),t[1:])
    return ans

def factor(c):
    return prod(factorial(x) for x in Counter(c).values())

def verify(m):
    nrep=ntot=ngrp=0
    for r,V in run(m).items():
        wanted={key for a,b,_ in V for key in (a,b)}
        for t in parts(sum(r),len(r),m):
            if (sum(x*x for x in t),t[0]) not in wanted:continue
            reps=set()
            count=0
            scale=factor(t)
            for A in matrices(r,t):
                assert tuple(x.bit_count() for x in A)==r
                C=tuple(sorted(sum(((mask>>j)&1)<<i for i,mask in enumerate(A)) for j in range(len(t))))
                assert tuple(sorted((x.bit_count() for x in C),reverse=True))==t
                assert C not in reps
                reps.add(C)
                count+=scale//factor(C)
            assert count==labeled(r,t),(r,t,count,labeled(r,t))
            nrep+=len(reps)
            ntot+=count
            ngrp+=1
    print("verified",m,"margin pairs",ngrp,"representatives",nrep,"labeled",ntot,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    print("Config m=4..10, exhaustive single-side orbit counts, seed=None, output=columns.log")
    for m in range(10,3,-1):verify(m)
