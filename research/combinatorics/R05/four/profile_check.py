"""Exact check of the conditional block theorem. Python 3.11+, standard library.
Usage: python3 profile_check.py > profile_check.json
Configurations are generated without randomness. Holding vertex order fixed,
canonicalize edge lists, the names of the three local types and edge signs.
All counts include distinguishable edge labels, including parallel edges.
"""
from itertools import combinations_with_replacement, permutations, product
from collections import Counter
from functools import cache
from math import prod, perm
import json

def parity(x):
    return x.bit_count() & 1

def partitions(n, cap, w=()):
    if len(w)==n:
        yield w
        return
    for i in range(1, min(cap, 1+max(w,default=0))+1):
        yield from partitions(n,cap,w+(i,))

@cache
def local(n, slots):
    # Direct counts of injections to colors. Bit one denotes the negative sign.
    H=Counter(sum(parity(t&c)<<i for i,(c,t) in enumerate(zip(a,slots)))
              for a in permutations(range(n),len(slots)))
    # All moments, scaled by three for n=4. Match with the character table.
    scale=n-1
    T=[]
    for mask in range(1<<len(slots)):
        h=[t for i,t in enumerate(slots) if mask>>i&1]
        q=0
        if not h:q=scale
        elif len(h)==2 and h[0]==h[1]:q=-1
        elif len(h)==3 and len(set(h))==3:q=1
        elif len(h)==4 and len(set(h))==1:q=3
        elif len(h)==4 and sorted(Counter(h).values())==[2,2]:q=-1
        assert q*sum(H.values())==scale*sum((-1)**parity(mask&y)*f for y,f in H.items())
        T.append(q)
    return H,T

def calc(cap,edges,stats):
    s=len(edges)
    vnum=len(cap)
    slots=[[] for _ in cap]
    ends=[[] for _ in cap]
    loops=0
    for i,(a,b) in enumerate(edges):
        slots[a].append(i); slots[b].append(i)
        ends[a].append(0); ends[b].append(1)
        loops+=a==b
    if any(len(r)>n or len(r)==0 for r,n in zip(slots,cap)):return
    stats['graphs']+=1
    base=prod(perm(n,len(r)) for n,r in zip(cap,slots))
    denom=prod(n-1 for n in cap)
    common=(1<<s)-1
    allsets=range(1<<s)
    # M is the mask of endpoint slots in edge subset x.
    M=[[sum(((x>>e)&1)<<i for i,e in enumerate(r)) for x in allsets] for r in slots]
    # At the second endpoint reverse the sign choice. Its orientation can be varied.
    R=[sum(b<<j for j,b in enumerate(r)) for r in ends]
    choices=[x for x in allsets if not any(a==b and x>>e&1 for e,(a,b) in enumerate(edges))]
    eu=[x for x in allsets if all(not parity(m[x]) for m in M)]
    cyc=0
    for x in eu:cyc|=x
    rho={x:prod((1 if m[x].bit_count()==2 else n-1) for m,n in zip(M,cap)) for x in eu}
    norm=sum(rho.values())
    NN,rem=divmod(base*norm,denom<<(s+loops))
    assert not rem
    families=[]
    for n,r in zip(cap,slots):
        unique=list(dict.fromkeys(r))
        families.append([tuple(p[unique.index(j)] for j in r) for p in partitions(len(unique),n-1)])
    for types in product(*families):
        stats['type_profiles']+=1
        arr=[local(n,t) for n,t in zip(cap,types)]
        special=[len(set(t))==3 for t in types]
        xi=[(-1)**parity(x)*prod(a[1][m[x]] for a,m in zip(arr,M)) for x in allsets]
        gamma=sum(rho[x]//(3**sum(k and m[x].bit_count()==4 for m,k in zip(M,special))) for x in eu)
        # Bit j in a bit set is one when j is an allowed word. Encode all
        # local choices of split pairings, retention or deletion on this graph.
        gates=[]
        for n,m,t,sp in zip(cap,M,types,special):
            a=t+(t[0],)*(n-len(t))
            row=[]
            for j in range(1,n):
                km=zm=0
                for x in allsets:
                    u=m[x]
                    if sp:
                        z=not u or j==1 and not parity(u)
                        k=not u or j==1 and local(n,t)[1][u]!=0
                    else:
                        pairs=[(0,j)]
                        if n==4:pairs.append(tuple(i for i in range(n) if i not in (0,j)))
                        z=all(((u>>k)^(u>>l))&1==0 for k,l in pairs)
                        k=z and all(not (u>>k)&1 or a[k]==a[l] for k,l in pairs)
                    if z:zm|=1<<x
                    if k:km|=1<<x
                row.append((km,zm))
            gates.append(row)
        sums=[0,0]
        for conf in product(*gates):
            km=zm=(1<<(1<<s))-1
            for k,z in conf:km&=k;zm&=z
            sk,sz=km.bit_count(),zm.bit_count()
            assert sk&(sk-1)==0 and sz&(sz-1)==0
            assert sk<sz or km==zm
            sums[0]+=sk;sums[1]+=sz
            stats['graph_outcomes']+=1
            stats['K_outside_Z']+=int(bool(km&~zm))
        assert sums==[sum(map(abs,xi)),gamma] and sums[0]<=sums[1]<=norm
        matching=all(len({t[j] for j,e in enumerate(r) if cyc>>e&1})<=1 for t,r in zip(types,slots))
        for g in choices:
            # Direct count via endpoint sign patterns, summing over edge orientations.
            real=sum(prod(a[0][m[x] ^ r ^ (m[g]&r)] for a,m,r in zip(arr,M,R)) for x in allsets)
            f,rem=divmod(real,1<<loops)
            assert not rem
            val=[(-1)**parity(g&x)*xi[x] for x in allsets]
            assert base*sum(val)==f*denom*(1<<(s+loops))
            assert f<=NN
            assert (f==NN)==(matching and all(not parity(g&x) for x in eu))
            deficit=(norm-gamma)+(sums[1]-sums[0])+2*sum(-a for a in val if a<0)
            assert (NN-f)*denom*(1<<(s+loops))==base*deficit
            stats['signed_profiles']+=1
            stats['equality']+=int(f==NN)
            stats['strict']+=int(f<NN)
            stats['zero_F']+=int(f==0)
            stats['signed_cancellation']+=int(any(a<0 for a in val))
            stats['cycle_rank_gap']+=int(sums[0]<sums[1])
            stats['degree_four_gap']+=int(norm>gamma)
            stats['non_eulerian_terms']+=int(any(x not in rho and y for x,y in enumerate(xi)))

def main():
    assert __debug__
    summary={}
    for v,limit in ((1,2),(2,4),(3,4)):
        stats=Counter()
        E=list(combinations_with_replacement(range(v),2))
        for cap in combinations_with_replacement((2,4),v):
            for s in range(1,limit+1):
                for ed in combinations_with_replacement(E,s):calc(cap,ed,stats)
        summary[f'v={v},s=1..{limit}']=dict(stats)
    print(json.dumps(summary,indent=2,sort_keys=True))

if __name__=='__main__':main()
