"""Check structural recovery, the calibration theorem and its failure modes."""
from itertools import combinations,product
from collections import Counter
from math import prod
from anonymous import recognize,powerset,quotients,positives,loss_graph,components

if not __debug__:
    raise RuntimeError('enable assertions')


def record(sizes,scopes):
    columns=[(J,v) for J in scopes for v in product(*(range(sizes[i]) for i in J))]
    words=list(product(*map(range,sizes)))
    T=[tuple(tuple(x[i]for i in J)==v for J,v in columns) for x in words]
    return T,words


def stars(n,scopes):
    return tuple(frozenset(j for j,J in enumerate(scopes)if i in J) for i in range(n))


def can_recover(T):
    try:
        return recognize(T)
    except ValueError:
        return None


def columns(words):
    return {tuple(x[j] for x in words) for j in range(len(words[0]))}


def check_instance(sizes,scopes,check_frequency=True):
    S=stars(len(sizes),scopes)
    assert all(S)
    T,words=record(sizes,scopes)
    P=positives(T)
    local=Counter()
    for i,s in enumerate(S):
        a=frozenset(z for z in P[0] if z not in P[words.index(tuple(int(i==j) for j in range(len(S))))])
        local[a]=(local[a] or 1)*sizes[i]
    if check_frequency:
        assert local==quotients(P,0)
    reduced={s:prod(sizes[i] for i,t in enumerate(S)if t==s) for s in S}
    minimal=[s for s in reduced if not any(t<s for t in reduced)]
    count=prod(k for s,k in reduced.items() if s not in minimal)
    assert len(list(components(loss_graph(P))))==count
    cert=can_recover(T)
    assert bool(cert)==(count==1)
    if cert:
        d,menus,coords=cert
        assert sorted(d)==sorted(reduced.values())
        for root in [0,len(words)-1]:
            for x in range(len(words)):
                assert sum(a!=b for a,b in zip(coords[root],coords[x]))==sum(
                    any(words[root][i]!=words[x][i] for i,t in enumerate(S)if t==s) for s in reduced)
    return len(reduced),count==1


def calibration(sizes,scopes):
    S=stars(len(sizes),scopes)
    assert all(S) and len(set(S))==len(S)
    n=len(sizes)
    D=[(i,j) for i,j in product(range(n),repeat=2) if S[i]<S[j]]
    ranks={}
    for i in sorted(range(n),key=lambda k:len(S[k])):
        ranks[i]=1+max((ranks[j] for j in ranks if S[j]<S[i]),default=0)
    h=max(ranks.values())
    r=(h-1).bit_length()
    code=sorted(range(1<<r),key=lambda x:(-x.bit_count(),x))
    flags=[code[ranks[i]-1] for i in range(n)]
    assert all(flags[i]&~flags[j] for i,j in D)
    rows=sum(sizes[i] for i in {i for i,j in D})
    # Independent exact cover DP. An action is a subset of coordinates whose
    # complete truth menu is added. One objective counts devices and one flags.
    full=(1<<len(D))-1
    dp={0:(0,0)}
    for scope in powerset(range(n)):
        sep=sum(1<<l for l,(i,j) in enumerate(D) if i in scope and j not in scope)
        cost=prod(sizes[i] for i in scope)
        for v,(a,b) in list(dp.items()):
            s,t=dp.get(v|sep,(100000,100000))
            dp[v|sep]=(min(s,a+1),min(t,b+cost))
    assert dp[full]==(r,rows)
    return h,r,rows


def failures():
    # Each row of an edge-incidence table has two true entries.
    cube=list(product(range(3),range(3,6)))
    prism=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
    for j,E in enumerate((cube,prism)):
        T=[tuple(x in edge for x in range(6)) for edge in E]
        P=positives(T)
        assert all(sorted(quotients(P,i).values())==[3,3] for i in range(9))
        assert len(list(components(loss_graph(P))))==1
        assert bool(can_recover(T))==(j==0)
    print('identical local spectra [3,3], K3,3 accepted, triangular prism rejected')
    # i only occurs together with j, so i can be permuted conditional on j.
    T,X=record((2,2),[(0,1),(1,)])
    Y=[(a^b,b) for a,b in X]
    assert columns(X)!=columns(Y)
    for W in [X,Y]:
        assert set(zip(*T))=={tuple(x==v for x in W) for v in W}|{
            tuple(b==e for a,b in W) for e in range(2)}
    assert not can_recover(T)
    print('nested two-bit counterexample, alternative labelling x -> (x0 xor x1,x1)')
    # Pairwise independence alone must not silently infer a product.
    from anonymous import separate
    try:
        separate([(a,b,a^b) for a,b in product(range(2),repeat=2)])
    except ValueError:
        pass
    else:
        raise AssertionError
    print('three pairwise independent columns with parity rejected as a product')


def main():
    failures()
    for n in range(1,5):
        domain=[tuple(sorted(j)) for j in powerset(range(n)) if j]
        scans=Counter()
        for m in range(1,len(domain)+1):
            for F in combinations(domain,m):
                S=stars(n,F)
                if not all(S):
                    continue
                scans['covers']+=1
                if len(set(S))==n:
                    scans['reduced']+=1
                    calibration(tuple(2+(i%2) for i in range(n)),F)
                if n<=3 or m<=4:
                    for sizes in [(2,)*n,tuple(2+(i%2) for i in range(n))]:
                        _,good=check_instance(sizes,F)
                        scans['world tables']+=1
                        scans['connected']+=int(good)
        print('n',n,dict(scans))
    for n in (2,4,8,16,32):
        r=(n-1).bit_length()
        print('chain',n,'devices',r,'columns at minimum devices',r*2**(n//2),
              'minimum columns',2*(n-1))
    print('PASS')


if __name__=='__main__':
    main()
