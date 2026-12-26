"""Anonymous nonempty union counts on up to four labelled rules. Exact replay."""
from itertools import combinations
from collections import Counter
import json
def subsets(s,limit):
    for k in range(min(len(s),limit)+1):yield from combinations(sorted(s),k)
def closure_length(cols,J):return sum((a&J).bit_count()%2 for a in cols)
def tests(n,m,cols):
    assert len(cols)==n and all(closure_length(cols,1<<j)==5 for j in range(m))
    seen={}
    def union(J):
        assert len(J)<=4
        mask=sum(1<<j for j in J)
        if mask not in seen:seen[mask]=sum(bool(mask&c)for c in cols)
        return seen[mask]
    def inter(J):
        return sum((-1)**(len(s)+1)*union(s)for s in subsets(J,4))
    result=Counter()
    for j in range(m):
        local=Counter()
        def count(P,N):
            all_count=sum((-1)**len(s)*inter(P|set(s))for s in subsets(N,2))
            a=sum(1<<i for i in P);b=sum(1<<i for i in N)
            return all_count-sum(nc for c,nc in local.items()if a&c==a and not b&c)
        while (size:=count({j},set()))>0:
            P,N={j},set()
            while True:
                v=[count(P|{i},N)if i not in N else 0 for i in range(m)]
                options=[k for k,s in enumerate(v) if 0<s<size]
                if not options:
                    local[sum(1<<i for i,s in enumerate(v) if s==size)]+=size
                    break
                k=options[0]
                if 2*v[k]<=size:
                    P.add(k);size=v[k]
                else:
                    N.add(k);size-=v[k]
                assert len(P)+len(N)<=3
        assert sum(local.values())==5
        for c,nc in local.items():
            if c not in result:result[c]=nc
            else:assert result[c]==nc
    result[0]=n-sum(result.values())
    assert result==Counter(cols)
    return len(seen)-1
def check(A,B,m):
    for s in subsets(range(m),m-1):
        mask=sum(1<<j for j in s)
        assert Counter(x&mask for x in A)==Counter(x&mask for x in B)
    return [closure_length(C,(1<<m)-1)for C in (A,B)]
if __name__=='__main__':
    assert __debug__
    a=[i for i in range(16) if i.bit_count()%2==0]+[1,2,4,8]
    b=[i for i in range(16) if i.bit_count()%2==1]+[1,2,4,8]
    def rows_to_cols(C):return [sum(1<<j for j,R in enumerate(C)if v in R)for v in range(1,11)]
    c,d=[rows_to_cols([{1,2,3,4,5},{1,2,6,7,8},X]) for X in ({3,4,6,7,9},{1,3,6,9,10})]
    assert check(a,b,4)==[4,12] and check(c,d,3)==[3,7]
    counts=[tests(len(k),m,k) for k,m in [(a,4),(b,4),(c,3),(d,3)]]
    for m in (8,16,32):
        cols=[sum(1<<((i+j)%m)for j in (0,1,3,4,7))for i in range(m)]
        counts.append(tests(m,m,cols))
    print(json.dumps(dict(proper_indistinguishable_four=check(a,b,4),proper_indistinguishable_three=check(c,d,3),query_counts=counts,seed=None)))

