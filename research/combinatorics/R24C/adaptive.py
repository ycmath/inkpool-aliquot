"""Synthesize a query tree after the first count-and-endpoint observation."""
from blind import instances,answer,H,combinations,response,K,cache,covers_of_half,decode
from refine import matched,quantize,energy,check
from policy import universal_swaps


if not __debug__:
    raise RuntimeError('enable assertions')


def table(reps,colors,i):
    """All charged-side models consistent with one observed graph.
    Local IDs x map to template point p[x] in a compatible model.
    """
    models={}
    R=reps[i]
    X=colors[i]
    queries=tuple((x,y) for x,y in combinations(H,2)
                  if X[x][y]==0 and not any(x in t and y in t for t in R))
    for j,h in matched(colors,X):
        p=tuple(next(x for x in H if h[x]==y) for y in H)
        assert tuple(sorted(tuple(sorted(h[z] for z in t)) for t in reps[j]))==R
        key=tuple(K[p[x]^p[y]] for x,y in combinations(H,2))
        if key in models:
            continue
        W=reps[j]
        sig=response(W)
        k,e,opts=answer(W)
        assert (k,e+energy(W))==(answer(R)[0],answer(R)[1]+energy(R))
        if k==2:
            moves=frozenset(tuple(sorted((h[x],h[y]))) for x,y in opts)
        else:
            v,=opts
            v=tuple(h[x] for x in v)
            moves=frozenset((min(v[l:]+v[:l] for l in range(4)),))
        obs=tuple(sig[p[x]][p[y]]<=1 for x,y in queries)
        models[key]=(obs,moves,p)
    return R,queries,tuple(models.values())


@cache
def targets():
    return tuple(covers_of_half(H,0,False))


@cache
def addtarget(w):
    p=w[2]
    inv={x:i for i,x in enumerate(p)}
    return {tuple(sorted(tuple(sorted(inv[z] for z in t)) for t in R)) for R in targets()}


def leaves(t):
    if len(t)==1:
        yield t[0]
    else:
        for a in t[1:]:
            yield from leaves(a)


def tree(R,queries,W,goal):
    n=len(W)
    cols={sum(1<<i for i,w in enumerate(W) if w[0][j]):q for j,q in enumerate(queries)}
    @cache
    def feasible(mask):
        if goal=='signature':
            return len({w[0] for i,w in enumerate(W) if mask>>i&1})==1
        sets=[w[1] for i,w in enumerate(W) if mask>>i&1]
        if not frozenset.intersection(*sets):
            return False
        if goal=='first':
            return True
        return bool(set.intersection(*(addtarget(w) for i,w in enumerate(W) if mask>>i&1)))
    @cache
    def decision(mask,depth):
        if feasible(mask):
            return (mask,)
        if not depth:
            return None
        options=[]
        splits=set()
        for c,q in cols.items():
            x=mask&c
            y=mask^x
            if x and y and min(x,y) not in splits:
                splits.add(min(x,y))
                options.append((abs(x.bit_count()-y.bit_count()),q,x,y))
        for _,q,x,y in sorted(options):
            a=decision(x,depth-1)
            if a:
                b=decision(y,depth-1)
                if b:
                    return q,a,b
        return None
    for depth in range(len(cols)+1):
        t=decision((1<<n)-1,depth)
        if t:
            return depth,t
    raise AssertionError('no tree')


def certificate(R,W,t,goal):
    """Leaves of a lower-bound tree are replayed on all compatible worlds."""
    k,e,_=answer(R)
    cap=e+energy(R)
    if len(t)>1:
        return (t[0],)+(tuple(certificate(R,W,b,goal) for b in t[1:]))
    group=[w for j,w in enumerate(W) if t[0]>>j&1]
    if goal=='signature':
        value,={w[0] for w in group}
        return (value,)
    moves=frozenset.intersection(*(w[1] for w in group))
    assert moves
    if goal=='first':
        return (min(moves),)
    models=[w[2] for w in group]
    route=universal_swaps(R,models,cap) if k==2 else (min(moves),)
    assert route
    for p in models:
        check(tuple(tuple(sorted(p[x] for x in r)) for r in R),k,cap,
              [tuple(p[x] for x in v) for v in route])
    return (route,)


def verify(R,queries,W,goal,d,t):
    plan=certificate(R,W,t,goal)
    longest=0
    for j,w in enumerate(W):
        node,run,steps=t,plan,0
        while len(node)>1:
            q,a,b=node
            assert q==run[0]
            branch=1 if w[0][queries.index(q)] else 2
            node,run=node[branch],run[branch]
            steps+=1
        assert node[0]>>j&1
        if goal=='signature':
            assert run[0]==w[0]
        elif goal=='first':
            assert run[0] in w[1]
        longest=max(steps,longest)
    assert longest==d
    return plan


@cache
def templates():
    reps=tuple(R for R,m in instances()[0])
    return reps,tuple(quantize(response(R),(8,)) for R in reps)


def execute(G,ask):
    """32 named vertices, threshold-8 adjacency sets, threshold-1 callback.
    Output cycles receive the next vertex. All queries precede execution.
    """
    P,active,width,_,_=decode(G)
    names=sorted(x for t in active for x in t)
    X=tuple(tuple(int(x!=y and y not in G[x]) for y in names) for x in names)
    reps,colors=templates()
    i,h=next(matched(colors,X))
    rename=lambda v:tuple(names[h[z]] for z in v)
    R,queries,W=table(reps,colors,i)
    assert tuple(sorted(tuple(sorted(rename(t))) for t in R))==active
    d,t=tree(R,queries,W,'route')
    run=certificate(R,W,t,'route')
    while len(run)>1:
        run=run[1 if ask(*rename(run[0])) else 2]
    return P,width,tuple(rename(v) for v in run[0])


def main():
    reps,colors=templates()
    opp=instances()[1][0]
    maxima=[0]*3
    print('id models optional-pairs signatures move-sets first route signature')
    for i in range(len(reps)):
        R,queries,W=table(reps,colors,i)
        depths=[]
        for j,goal in enumerate(('first','route','signature')):
            d,t=tree(R,queries,W,goal)
            run=verify(R,queries,W,goal,d,t)
            if goal=='route' and i in (0,27):
                print('route program',i,'nested (query, yes, no) or (route,)',run)
            depths.append(d)
            maxima[j]=max(maxima[j],d)
        print(i,len(W),len(queries),len(set(x[0] for x in W)),len(set(x[1] for x in W)),*depths)
        S=response(R+opp)
        if i in (0,27):
            # All local candidates extend to the same 32-point observations.
            assert {j for j,h in matched(colors,colors[i])}=={i}
            assert all(S[x][y]>8 for x in H for y in range(16,32))
            assert depths==([2,4,6] if i==0 else [3,5,5])
        p=[(13*z+7)%32 for z in range(32)]
        G=[{y for y in range(32) if y!=x and S[p[x]][p[y]]<=8} for x in range(32)]
        log=[]
        def ask(x,y):
            log.append((x,y))
            return S[p[x]][p[y]]<=1
        P,k,route=execute(G,ask)
        assert len(log)<=depths[1] and k==answer(R)[0]
        assert tuple(sorted(tuple(sorted(p[z] for z in r)) for r in P))==R+opp
        check(R,k,energy(R)+answer(R)[1],[tuple(p[x] for x in v) for v in route])
    assert maxima==[3,5,6]
    print('maxima',*maxima)
    print('PASS')


if __name__=='__main__':
    main()
