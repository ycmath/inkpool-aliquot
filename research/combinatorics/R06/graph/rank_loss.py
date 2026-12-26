"""Exact tests for RANK_LOSS.md, including abstract gate outcomes and the path family."""
from itertools import combinations,product
from collections import Counter
import json
assert __debug__
def parity(x):return x.bit_count()&1
def rank(rows):
    d={}
    for x in rows:
        while x:
            i=x.bit_length()
            if i not in d:d[i]=x;break
            x^=d[i]
    return len(d)
def match(L):
    if not L:
        yield ()
        return
    for j in range(1,len(L)):
        for R in match(L[1:j]+L[j+1:]):
            yield ((L[0],L[j]),)+R
def matrank(K,phi):
    return rank(sum((phi(x)^phi(y)^phi(x^y))<<i for i,y in enumerate(K)) for x in K)
def run(layout,pairs,stats):
    # A is a special vertex, D two interacting same-type pairs,
    # B a mismatched pair, C one ordinary pair.
    G=[];L=[];nodes=[];special=[];terms=[]
    for v in layout:
        h=len(L);w=len(G)
        G.extend([w]*2+[w+(v=='D')]*2 if v in 'AD' else [w]*2)
        if v=='A':L.extend([h,h,h+1,h+2]);special.append((h,h+1,h+2));nodes.extend([h,h+1,h+2])
        if v=='D':L.extend([h,h,h+2,h+2]);terms.append((h,h+2));nodes.extend([h,h+2])
        if v=='B':L.extend([h,h+1]);nodes.extend([h,h+1])
        if v=='C':L.extend([h,h]);nodes.append(h)
    n=len(pairs);F={};ids={i:i for i in nodes};edges=[0]*len(G);b={};ordinary={}
    for j,(u,v) in enumerate(pairs):
        a,c=ids[L[u]],ids[L[v]]
        ids={k:(a if z==c else z) for k,z in ids.items()}
        bit=1<<j
        edges[u]=edges[v]=bit
        for z in (u,v):
            b[G[z]]=b.get(G[z],0)^bit
            ordinary[L[z]]=ordinary.get(L[z],0)^bit
        if rank(list(b.values()))<j+1-len(F):F[j]=bit
    # F is the set of nonforest edges, found by greedy incidence rank.
    nu=n-rank(b.values());nuL=n-rank(ordinary.values());assert nu==len(F)
    M=[0]*(len(L)+1)
    for j,R in enumerate(special):
        for u in R:M[ids[u]]^=1<<j
    d=len(special)-rank(M);beta=nu-nuL
    fromM=len(special)-rank(sum(parity(u&v)<<i for i,v in enumerate(M)) for u in M)
    assert fromM<=beta
    A=[ordinary.get(i,0) for i in nodes];source=[]
    for h,y,z in special:
        a=nodes.index(h);source.append(A[a]);A[a+1]^=A[a];A[a+2]^=A[a];A[a]=0
    K=tuple(x for x in range(1<<n) if all(not parity(x&r) for r in A))
    assert len(K)==1<<(nuL+d)
    delta=nu-(nuL+d)
    def transfer(x):return sum(parity(x&y) for y in source)
    def cross(x):return sum(int(x&edges[j]!=0 and x&edges[k]!=0) for j,k in terms)&1
    def q(x):return ((transfer(x)//2)&1)^cross(x)
    assert all(transfer(x)%2==0 for x in K)
    r=matrank(K,q);E=matrank(K,cross)
    assert r%2==E%2==0
    assert matrank(K,lambda x:q(x)^cross(x))==2*d-fromM
    exterior=sum(F.values());proj={x&exterior:x for x in K}
    assert len(proj)==len(K)
    good=[proj[v] for v in F.values() if v in proj]
    bad=nu-len(good)
    interaction=sum(q(x^y)^q(x)^q(y) for x,y in combinations(good,2))
    stats['outcomes']+=1
    stats['positive_source_dimension']+=int(d>0)
    stats['interacting_rank']+=int(E>0)
    for g in range(1<<n):
        neg=sum(q(x)^parity(g&x) for x in good)
        S=sum((-1)**(q(x)^parity(g&x)) for x in K)
        assert S==0 or S*S==1<<(2*(nu-delta)-r)
        assert S*S*(1<<beta)<=1<<(2*nu+E)
        assert 2*((1<<nu)-S)<=(bad+2*neg+interaction)*(1<<nu)
        stats['sign_choices']+=1
        stats['negative_sums']+=int(S<0)
        stats['zero_sums']+=int(S==0)
        stats['cross_term_necessary']+=int(S*S*(1<<beta)>1<<(2*nu))
def main():
    rows={}
    for layout in ('A','AC','AB','AA','AD','AAA','AAC','AAD','AAB','DD','DC'):
        count=Counter();N=sum(4 if t in 'AD' else 2 for t in layout)
        for pairs in match(tuple(range(N))):run(layout,pairs,count)
        rows[layout]=dict(count)
    pairs=((1,12),(13,4),(5,14),(15,8),(2,16),(3,17),(6,18),(7,19),(10,20),(11,21))
    extension=Counter()
    run("AAADCCC",pairs,extension)
    assert extension["cross_term_necessary"]>0
    rows["two_bridge_interaction"]=dict(extension)
    for a in range(2,14):
        # The all-active conditional sign sum, grouped by number of negative signs.
        for k in range(a+1):
            g=(1<<k)-1
            val=sum((-1)**(x.bit_count()//2+parity(x&g)) for x in range(1<<a) if not parity(x))
            u,v=1,0
            for i in range(a):
                s=-1 if i<k else 1
                u,v=u-s*v,v+s*u
            assert val==u and val*val<=1<<a
            if a==2*k:assert val*val==1<<a
    print(json.dumps(dict(cases=rows,chain_lengths=list(range(2,14))),indent=2))
if __name__=='__main__':main()

