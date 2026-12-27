"""A common labelled route for all charged-side models sharing a ternary observation.
Requires blind.py and refine.py. No later observations are made on the route.
"""
from functools import cache
from itertools import combinations, product
from fractions import Fraction as F
from blind import H,K,Z,L,decode,answer,instances,response,rotate,cost4
from refine import matched,quantize,energy,check

if not __debug__:
    raise RuntimeError('enable assertions')


@cache
def catalog():
    cases,_=instances()
    templates=tuple(quantize(response(R),(1,8)) for R,_ in cases)
    return cases,templates


def constraints(colors):
    """Pull each possible charged-side Gram matrix back to the observed names."""
    cases,templates=catalog()
    models={}
    common=set()
    for i,h in matched(templates,colors):
        R=cases[i][0]
        M=tuple(sorted(tuple(sorted(h[z] for z in t)) for t in R))
        k,e,opts=answer(R)
        common.add((M,k,e+energy(R)))
        p=tuple(next(z for z,i0 in h.items() if i0==x) for x in H)
        key=tuple(K[p[x]^p[y]] for x,y in combinations(H,2))
        models[key]=p
    assert len(common)==1
    M,k,cap=common.pop()
    return M,k,cap,tuple(models.values())


def universal_swaps(R,models,cap):
    """Search a graph of actual partitions. A transition must respect
    the assigned cap in *every* still-compatible model.
    """
    @cache
    def tile(t):
        return tuple(cost4(tuple(sorted(p[x] for x in t))) for p in models)
    @cache
    def curv(x,y):
        return tuple(2*L[p[x]^p[y]]for p in models)
    seen=set()
    def totals(M):
        return tuple(map(sum,zip(*(tile(t) for t in M))))
    def walk(M):
        if M in seen:
            return None
        seen.add(M)
        before=totals(M)
        if max(before)==0:
            return ()
        choices=[]
        for t,u in combinations(M,2):
            for x,y in product(t,u):
                A=tuple(sorted(rotate(M,(x,y))))
                after=totals(A)
                if max(after)>4*cap:
                    continue
                for a,b,g in zip(before,after,curv(x,y)):
                    d=b-a+g
                    if 0<d<2*g and F(d*d,4*g)+a>4*cap:
                        break
                else:
                    choices.append((max(after),sum(after),A,x,y))
        for _,_,A,x,y in sorted(choices):
            suffix=walk(A)
            if suffix is not None:
                return ((x,y),)+suffix
        return None
    return walk(R)


def invert(send):
    r={y:x for x,y in send.items()}
    v=[min(send)]
    for j in range(3):
        v.append(r[v[-1]])
    assert r[v[-1]]==v[0] and len(set(v))==4
    return tuple(v)


@cache
def plan(colors):
    R,k,cap,models=constraints(colors)
    if k==4:
        p=models[0]
        inv={x:y for y,x in enumerate(p)}
        S=tuple(sorted(tuple(sorted(p[z]for z in t))for t in R))
        v,=answer(S)[2]
        route=(tuple(inv[x]for x in v),)
    else:
        route=universal_swaps(R,models,cap)
    assert route is not None
    for p in models:
        T=tuple(tuple(sorted(p[x]for x in t))for t in R)
        check(T,k,cap,[tuple(p[z]for z in v)for v in route])
    return route,cap,len(models)


def solve(ternary):
    """Input is a 32-by-32 symmetric table of responses 0,1,2.
    Its diagonal is ignored. Every tuple in a route receives the next point.
    """
    G=[{y for y,color in enumerate(row)if color<=1 and x!=y}
       for x,row in enumerate(ternary)]
    P,active,width,send,_=decode(G)
    names=sorted(x for t in active for x in t)
    C=tuple(tuple(0 if x==y else ternary[x][y] for y in names)for x in names)
    route,cap,model_count=plan(C)
    translated=tuple(tuple(names[z] for z in v) for v in route)
    assert max(map(len,translated))==width
    if width==4:
        v,=translated
        assert dict(zip(v[1:]+v[:1],v))==send
    return P,translated,cap,model_count


def main():
    cases,opposite=instances()
    count=0
    for i,(R,m) in enumerate(cases):
        T=quantize(response(R+opposite[0]),(1,8))
        rows,path,cap,n=solve(T)
        assert rows==R+opposite[0]
        k,e,_=answer(R)
        assert cap==e+energy(R)
        check(R,k,cap,path)
        count+=n
        print(i,'models',n,'height',cap,'receives next',path)
        # Test a relabelling interleaving both sides.
        p=[(13*x+7)%32 for x in Z]
        mixed=tuple(tuple(T[x][y]for y in p) for x in p)
        rows,route,v,_=solve(mixed)
        assert v==cap and tuple(sorted(tuple(sorted(p[x]for x in t)) for t in rows))==R+opposite[0]
        check(R,k,cap,[tuple(p[z]for z in step)for step in route])
    print('charged-side model checks before relabelling',count)
    print('PASS')


if __name__=='__main__':
    main()
