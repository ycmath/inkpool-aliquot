"""Two orbit representatives on which a single character is insufficient."""
from census import *
from observe import fwht
def probe(k):
    h=span(BASE)
    pool=allowed(h,k)
    cells=([(0,3),(1,0),(0,7),(6,0)] if k[1]==31 else [(7,0),(0,4),(6,0),(0,7)])
    # Unit cell-mass changes. Multiplying by any sufficiently small r>0
    # gives feasible signed perturbations around an interior mixture.
    for alpha,beta in [(1,0),(0,1),(1,1)]:
        vals=dict(zip(cells+[(1,4),(7,3)],[alpha-beta,beta-alpha,-alpha,-beta,alpha,beta]))
        delta=[vals.get((label(h,x),label(k,x)),0) for x in range(1024)]
        q=fwht(delta)
        assert all(q[i]==0 for i in range(1024) if i.bit_count()<=4 or i in five(h)+five(k))
        assert sum(map(abs,delta))==64
    W=[]
    for c,data in blocks(h,k):
        T=block(h,k,c,data,pool)
        W.extend((c,primitive(u))for u in T)
    A=[]
    for x in range(1024):
        s,t=label(h,x),label(k,x)
        if (s,t) not in pool:
            A.append((0,)*(len(W)+2));continue
        A.append((int(s==0),int(t==0))+tuple(8*sign(c,x)*u[pool.index((s,t))]for c,u in W))
    R=rays({primitive(r)for r in A if any(r)}|{(1,0)+(0,)*len(W),(0,1)+(0,)*len(W)})
    stats=Counter()
    for a,b,*z in R:
        diff=[sum(q*p for q,p in zip(z,r[2:]))for r in A]
        mass=[a*r[0]+b*r[1]+w for r,w in zip(A,diff)]
        assert sum(mass)==128*(a+b) and min(mass)>=0
        v=fwht(diff)
        assert all(v[i]==0 for i in range(1024) if i.bit_count()<=4 or i in five(h)+five(k))
        if not any(diff):continue
        e=[sum(v for x,v in enumerate(diff)if (label(h,x),label(k,x))==cell)for cell in [(1,4),(7,3)]]
        assert min(e)>=0 and sum(e)>0
        stats[Q(e[0],sum(e)),Q(sum(map(abs,diff)),2*sum(e))]+=1
    assert len(R)==306 and max(y for x,y in stats)==2
    assert (Q(0),Q(2)) in stats and (Q(1),Q(2)) in stats
    print(k[1],k[2],k[4],len(R),flush=True)
    print({str(x):str(max(y for u,y in stats if x==u))for x,y in sorted(stats)},flush=True)
for B in [(31,425,710),(47,211,796)]:probe(span(B))
