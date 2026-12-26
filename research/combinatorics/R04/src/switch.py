"""Local conservation under changing a pairing in a four-color block. Exact enumeration."""
from collections import Counter,defaultdict
from itertools import permutations,combinations,product
from math import perm
from fractions import Fraction as Q
import json
from transfer import matprod
SCALE=16  # at most four components in these examples

def pairings(c):
    if not c:
        yield ()
        return
    for j in range(1,len(c)):
        for p in pairings(c[1:j]+c[j+1:]):
            yield ((c[0],c[j]),)+p

def profile(edges,block):
    return tuple(tuple(sorted((block[u],block[v]))) for u,v in edges)

def actual(cuts):
    edges=[[(u,v) for u in A for v in range(8) if v not in A] for A in cuts]
    def build(row,taken,chosen):
        if row==len(edges):
            yield chosen
            return
        for u,v in edges[row]:
            if {u,v}.isdisjoint(taken):
                yield from build(row+1,taken|{u,v},chosen+((u,v),))
    return list(build(0,set(),()))

def weights(cuts,p):
    m=len(p)
    mat={(i,u,v):tuple(int((p[u][a] in A)!=(p[v][1-b] in A))
            for a,b in product((0,1),repeat=2))
        for i,A in enumerate(cuts) for u,v in product(range(m),repeat=2)}
    P=list(permutations(range(m),len(cuts)))
    data=[]
    for alpha,beta in product(P,repeat=2):
        out={a:i for i,a in enumerate(alpha)}
        live=set(alpha)
        val=SCALE
        for start in sorted(live-set(beta))+list(alpha):
            if start not in live:continue
            A=(1,0,0,1)
            v=start
            while v in live:
                live.remove(v)
                i=out[v]
                A=matprod(A,mat[i,v,beta[i]])
                v=beta[i]
            assert val%2==0
            val=val//2*(A[0]+A[3] if v==start else sum(A))
        data.append((tuple(zip(alpha,beta)),val))
    return data

def run(cuts):
    full=tuple(range(8))
    real=actual(cuts)
    models={p:weights(cuts,p) for p in pairings(full)}
    N=perm(4,len(cuts))**2
    fixed={}
    for p,entries in models.items():
        assert len(entries)==N and sum(w for g,w in entries)==SCALE*len(real)
        fixed[p]=sum(max(0,SCALE-w) for g,w in entries)
    summaries=[]
    for block in combinations(full,4):
        for rest in pairings(tuple(u for u in full if u not in block)):
            parts=(block,)+rest
            group={c:i for i,C in enumerate(parts) for c in C}
            truth=Counter(profile(x,group) for x in real)
            ref=None
            ds=[]
            for q in pairings(block):
                p=tuple(sorted(q+rest))
                mp={i:group[u] for i,(u,v) in enumerate(p)}
                cnt=Counter()
                loss=Counter()
                excess=Counter()
                for g,w in models[p]:
                    u=profile(g,mp)
                    cnt[u]+=1
                    loss[u]+=max(0,SCALE-w)
                    excess[u]+=max(0,w-SCALE)
                if ref is None:ref=cnt
                assert ref==cnt and set(truth)<=set(cnt)
                assert all(loss[u]-excess[u]==SCALE*(cnt[u]-truth[u]) for u in cnt)
                ds.append(loss)
            opt=Q(sum(min(d[u] for d in ds) for u in ref),SCALE)
            best=Q(min(sum(d.values()) for d in ds),SCALE)
            floor=sum(max(0,ref[u]-truth[u]) for u in ref)
            assert N-len(real)<=floor<=opt<=best
            summaries.append((opt,best,floor,parts,len(ref)))
    opt,best,floor,parts,n=min(summaries)
    return dict(positive_halves=[sorted(A) for A in cuts],F=len(real),N=N,
        pairings=len(models),block_partitions=len(summaries),
        profile_checks=3*sum(q[4] for q in summaries),
        strict_local_wins=sum(a<b for a,b,c,d,e in summaries),
        least_fixed=str(Q(min(fixed.values()),SCALE)),least_adaptive=str(opt),
        optimal_blocks=parts,best_fixed_in_those_blocks=str(best),profile_floor_there=str(floor),
        profiles_there=n)
def chosen(cuts,parts):
    block=parts[0]
    group={u:i for i,C in enumerate(parts) for u in C}
    assert all(len(A.intersection(e))==1 for A in cuts for e in parts[1:])
    ps=[q+parts[1:] for q in pairings(block)]
    mp={0:0,1:0,2:1,3:2}
    work=[weights(cuts,p) for p in ps]
    assert all([g for g,w in r]==[g for g,w in work[0]] for r in work)
    actuals=Counter(profile(x,group) for x in actual(cuts))
    tot=Counter()
    used=Counter()
    dist=Counter()
    for t,(g,_) in enumerate(work[0]):
        u=profile(g,mp)
        hits=[i for i,pair in enumerate(u) for h in pair if h==0]
        defects=[sum(len(cuts[i].intersection(p[0]))!=1 for i in hits) for p in ps]
        assert sum(defects)==len(hits)<=4
        j=min(range(3),key=lambda j:defects[j])
        assert defects[j]<=1
        w=work[j][t][1]
        assert w in (0,SCALE//2,SCALE)
        tot[u]+=w
        used[defects[j]]+=1
        dist[str(Q(w,SCALE))]+=1
    assert all(tot[u]==SCALE*actuals[u] for u in set(actuals)|set(tot))
    return dict(halves=[sorted(A) for A in cuts],blocks=parts,profiles=len(tot),
                F=sum(actuals.values()),weights=dist,defective_ports=used)

if __name__=='__main__':
    assert __debug__
    rows=[{0,1,2,j} for j in (3,4,5,6)]
    other=[{0,1,2,3},{0,1,4,5},{0,2,4,6},{0,1,3,6}]
    outside=[{0,1,4,5},{0,2,4,5},{0,3,4,5},{0,1,5,6}]
    checks=[chosen(x[:s],p) for x,p in ((rows[:3]+[rows[0]],((0,3,4,5),(1,6),(2,7))),
              (outside,((0,1,2,3),(4,6),(5,7)))) for s in (2,3,4)]
    print(json.dumps(dict(comparisons=[run(x[:s]) for x in (rows,other) for s in (3,4)],
                          adaptive_rule=checks),indent=2))
