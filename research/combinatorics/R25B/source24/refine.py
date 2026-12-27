"""Exact labelled reconstruction by compatible relabellings of active inputs.
Requires blind.py. No external packages or random seeds.
"""
from blind import (H,K,Z,F,cache,answer,instances,response,rotate,
                   combinations,cost4,rays,Counter,product)

if not __debug__:
    raise RuntimeError("enable assertions")


def quantize(S,splits):
    return tuple(tuple(sum(v>cut for cut in splits) for v in row) for row in S)


def isos(g,h):
    """All color-preserving bijections from g to h. Diagonal is constant."""
    T=set(H)
    a=b=[0]*len(T)
    while True:
        def next_key(M,p):
            return [(p[i],tuple(sorted(zip(row,p)))) for i,row in enumerate(M)]
        x,y=next_key(g,a),next_key(h,b)
        if sorted(x)!=sorted(y):
            return
        index={key:i for i,key in enumerate(sorted(set(x+y)))}
        n=len(set(a))
        a,b=[index[v] for v in x],[index[v] for v in y]
        if len(index)==n:
            break
    choices={i:{j for j in T if a[i]==b[j]} for i in T}
    def extend(f,possible):
        if not possible:
            yield f
            return
        x=min(possible,key=lambda i:(len(possible[i]),i))
        for y in sorted(possible[x]):
            out={}
            for i,S in possible.items():
                if x==i:
                    continue
                A={j for j in S if j!=y and g[x][i]==h[y][j]}
                if not A:
                    break
                out[i]=A
            else:
                yield from extend({**f,x:y},out)
    yield from extend({},choices)


def energy(R):
    return F(sum(cost4(t) for t in R),4)


def tail(R,cap):
    visited=set()
    def walk(A):
        if energy(A)==0:
            return ()
        key=tuple(sorted(A))
        if key in visited:
            return None
        visited.add(key)
        choices=[]
        c=energy(A)
        for d,g,v in rays(A,2):
            t=max(F(0),min(F(1),F(d,g)))
            peak=c+(2*d*t-g*t*t)/4
            if peak<=cap:
                B=rotate(A,v)
                assert energy(B)==c+F(2*d-g,4)
                choices.append((energy(B),v,B))
        for _,v,B in sorted(choices):
            w=walk(B)
            if w is not None:
                return (v,)+w
        return None
    return walk(R)


def witness(C,k,cap,v):
    A=rotate(C,v)
    more=() if k==4 else tail(A,cap)
    assert more is not None
    route=(v,)+more
    check(C,k,cap,route)
    return route


def check(R,k,cap,route):
    from blind import L
    for v in route:
        assert len(v)<=k and len({next(i for i,t in enumerate(R) if z in t) for z in v})==len(v)
        A=rotate(R,v)
        g=sum(L[x^y] for x,y in zip(v,v[1:]+v[:1]))
        c=energy(R)
        d=2*(energy(A)-c)+F(g,2)
        t=min(1,max(0,d/g))
        assert c+(2*d*t-g*t*t)/4<=cap
        R=A
    assert energy(R)==0


def matched(templates,observed):
    for i,T in enumerate(templates):
        for f in isos(T,observed):
            yield i,f


def main():
    cases,_=instances()
    worlds=[R for R,m in cases]
    costs=[answer(R) for R in worlds]
    routes={}
    for R,(k,e,opts) in zip(worlds,costs):
        for v in opts:
            routes[R,v]=witness(R,k,energy(R)+e,v)
    print('complete routes from each choice of a minimizing first move',len(routes))
    for probes in ((8,),(1,8),(1,8,19)):
        C=[quantize(response(R),probes) for R in worlds]
        bad_moves=bad_sets=bad_gram=bad_price=0
        count=0
        for i,X in enumerate(C):
            R=worlds[i]
            k,e,opts=costs[i]
            safe={tuple(sorted(v)) for v in opts}
            unique_gram=unique_set=unique_price=True
            for j,h in matched(C,X):
                count+=1
                W=worlds[j]
                assert tuple(sorted(tuple(sorted(h[z] for z in t))for t in W))==R
                k1,e1,opts1=costs[j]
                assert k1==k
                unique_price &= energy(W)+e1==energy(R)+e
                if k==2:
                    objs={tuple(sorted(h[z] for z in v))for v in opts1}
                    unique_set &= objs=={tuple(sorted(v))for v in opts}
                    safe&=objs
                else:
                    u,=opts1
                    v,=opts
                    assert set(zip(v,v[1:]+v[:1]))=={(h[x],h[y]) for x,y in zip(u,u[1:]+u[:1])}
                same=all(K[x^y]==K[h[x]^h[y]] for x,y in combinations(H,2))
                unique_gram &= same
                if len(probes)==3:
                    assert same
                    route=routes[W,opts1[0]]
                    check(R,k,energy(R)+e,[tuple(h[z] for z in v) for v in route])
            bad_moves+=int(not safe)
            bad_sets+=int(not unique_set)
            bad_gram+=int(not unique_gram)
            bad_price+=int(not unique_price)
        print('cuts',probes,'compatible maps',count,'orbits missing a common first move',
              bad_moves,'nonunique optimal move sets',bad_sets,'nonunique optimum price',
              bad_price,'nonunique charged-side Gram',bad_gram)
        if len(probes)>=2:
            assert bad_moves==0
        if len(probes)==3:
            assert bad_gram==0
    print('PASS')


if __name__=='__main__':
    main()
