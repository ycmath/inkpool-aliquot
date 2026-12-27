"""Terminal feedback on R24C. Deterministic, exact. Run python3 -B online.py."""
import json
from collections import defaultdict,Counter
from fractions import Fraction as F
from functools import cache
from itertools import product,combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")

L=tuple(z.bit_count()*(6-z.bit_count()) for z in range(16))
K=tuple(15-2*g for g in L)

@cache
def cost(t):
    s=sum(K[x^y] for x in t for y in t)
    assert s%4==0 and s<=96
    return 24-s//4

def val(A,p):
    return sum(cost(tuple(sorted(p[x] for x in t)))for t in A)

def rot(A,v):
    assert len(v)==len({next(i for i,t in enumerate(A) if x in t) for x in v})
    new=dict(zip(v,v[1:]+v[:1]))
    return tuple(tuple(sorted(new.get(x,x) for x in t))for t in A)

def edge(A,B,v,p):
    # a, b and the quadratic are in units of 4*C.
    a,b=val(A,p),val(B,p)
    g=sum(L[p[x]^p[y]] for x,y in zip(v,v[1:]+v[:1]))
    d=b-a+g
    u=min(1,max(0,F(d,2*g)))
    return a,b,g,a+(d-g*u)*u

def ask(A,p,v):
    a,b,g,_=edge(A,rot(A,v),v,p)
    assert (b-a+g)%2==0
    return (3*((b-a+g)//2)-g)<=1

def split(A,W,t,depth=0):
    if len(t)==1:
        yield W,t[0],depth
        return
    q,yes,no=t
    for b,node in ((True,yes),(False,no)):
        S=[p for p in W if ask(A,p,q)==b]
        assert S
        yield from split(A,S,node,depth+1)

def walk(A,W,cap,d):
    # Sufficient search restricted to swaps that finish at least one live model.
    if not W:return ()
    if not d:return None
    for t,u in combinations(A,2):
        for v in product(t,u):
            B=rot(A,v)
            live=[]
            for p in W:
                a,b,g,h=edge(A,B,v,p)
                if h>cap:break
                if b:live.append(p)
            else:
                if len(live)==len(W):continue
                sub=walk(B,live,cap,d-1)
                if sub is not None:return (v,)+sub
    return None

def replay(R,W,path,k,cap):
    end=Counter()
    for p in W:
        peak=0
        A=R
        for j,v in enumerate(path,1):
            assert len(v)<=k
            B=rot(A,v)
            a,b,g,h=edge(A,B,v,p)
            peak=max(h,peak)
            A=B
            if b==0:
                end[j]+=1
                break
        else:
            raise AssertionError('missed goal')
        assert peak==cap
    return dict(sorted(end.items()))

def impossible(A,W):
    # After the first swap, try *all* trajectories of at most three
    # additional swaps. Drop even the cost cap, reveal the full quadratic.
    @cache
    def tile(t,i):
        return cost(tuple(sorted(W[i][x] for x in t)))
    @cache
    def value(M,i):
        return sum(tile(t,i) for t in M)
    counts=Counter()
    def wins(M,I,d):
        counts[d]+=1
        if any(sum(tile(t,i)>0 for t in M)>2*d for i in I):return False
        if d==1:
            active=[t for t in M if tile(t,I[0])]
            if len(active)==1:
                return any(all(value(rot(M,v),i)==0 for i in I) for t in M if t!=active[0] for v in product(active[0],t))
            if len(active)!=2:return False
            return any(all(value(rot(M,v),i)==0 for i in I) for v in product(*active))
        for t,u in combinations(M,2):
            for x,y in product(t,u):
                B=rot(M,(x,y))
                cells=defaultdict(list)
                for i in I:
                    b=value(B,i)
                    if b==0:continue
                    p=W[i]
                    cells[(b,L[p[x]^p[y]])].append(i)
                if all(wins(B,J,d-1) for J in sorted(cells.values(),key=len,reverse=True)):
                    return True
        return False
    assert not wins(A,list(range(len(W))),3)
    return sorted(counts.items())

def lower27(R,W,cap):
    Q=sorted(set(v for t,u in combinations(R,2) for v in product(t,u)
                 if any(ask(R,p,v) for p in W)))
    assert len(Q)==16
    sig=Counter()
    for p in W:
        obs=frozenset(q for q in Q if ask(R,p,q))
        good=frozenset(q for t,u in combinations(R,2) for q in product(t,u)
                       if edge(R,rot(R,q),q,p)[3]<=cap)
        assert good==obs and len(good)==4
        assert {edge(R,rot(R,q),q,p) for q in good}=={(16,8,16,17)}
        sig[obs]+=1
    assert len(sig)==16 and set(sig.values())=={16}
    assert all(sum(q in s for s in sig)==4 for q in Q)
    # No common zero target across signatures sharing a first swap.
    rows=[t for t in combinations(range(16),4) if cost(t)==0]
    def cover(S):
        if not S:
            yield ()
        else:
            for t in rows:
                if min(S)==t[0] and set(t)<=S:
                    for T in cover(S-set(t)):yield (t,)+T
    targets=list(cover(set(range(16))))
    assert len(targets)==30
    first=(2,3)
    group=[p for p in W if ask(R,p,first)]
    assert len(group)==64
    hist=defaultdict(set)
    for p in group:
        inv={x:i for i,x in enumerate(p)}
        s=frozenset(q for q in Q if ask(R,p,q))
        for goal in targets:
            obj=tuple(sorted(tuple(sorted(inv[x] for x in t)) for t in goal))
            hist[obj].add(s)
    assert len(hist)==668 and all(len(c)==1 for c in hist.values())
    def key(p):
        return tuple(K[p[x]^p[y]] for x,y in combinations(range(16),2))
    H={key(p) for p in W}
    assert len(H)==256
    generators=[]
    for X,Y in [((2,),(5,)),((3,),(13,)),((4,),(10,)),((11,),(12,)),(R[0],R[3]),(R[1],R[2])]:
        f=dict(zip(X+Y,Y+X))
        g=tuple(f.get(x,x) for x in range(16))
        assert tuple(sorted(tuple(sorted(g[x] for x in r)) for r in R))==R
        assert all(key(tuple(p[x] for x in g)) in H for p in W)
        generators.append(g)
    orbit={first}
    while True:
        ext=orbit|{tuple(sorted((g[x],g[y]))) for x,y in orbit for g in generators}
        if orbit==ext:break
        orbit=ext
    assert len(orbit)==16 and orbit=={tuple(sorted(t)) for t in Q}
    assert all(len(cell)==16 for cell in [[p for p in W if frozenset(q for q in Q if ask(R,p,q))==s] for s in sig])
    calls=impossible(rot(R,first),group)
    print('27 all first edges equivalent',len(orbit),'targets after first',len(hist),'uncapped lower calls',calls)

def no3at4(R,p,cap):
    def wins(A,d):
        if val(A,p)==0:return True
        if not d:return False
        for t,u in combinations(A,2):
            for v in product(t,u):
                B=rot(A,v)
                if edge(A,B,v,p)[3]<=cap and wins(B,d-1):return True
        return False
    assert not wins(R,3)

def main():
    data=json.loads(Path(__file__).with_name('online_data.json').read_text())
    assert len(data)==28
    extra={0:3,1:3,3:2,12:2,14:2,27:4}
    tally=Counter()
    for i,(rows,hexes,k,c,df,dr,t) in enumerate(data):
        R=tuple(map(tuple,rows))
        W=[bytes.fromhex(h)for h in hexes]
        cap=4*F(c)
        assert all(sorted(p)==list(range(16))for p in W)
        assert (df<dr)==(i in extra)
        if i==4:no3at4(R,W[0],cap)
        if i==27:
            lower27(R,W,cap)
            Q27=[q for t,u in combinations(R,2) for q in product(t,u)]
        # Audit all optimal initial profiles, including orbits already solved offline.
        if k==2:
            profiles=set()
            for p in W:
                for a,b in combinations(R,2):
                    for v in product(a,b):
                        profile=edge(R,rot(R,v),v,p)
                        if profile[-1]<=cap:profiles.add(profile)
            assert len(profiles)==1
        depth=length=models=0
        for S,start,h in split(R,W,t):
            models+=len(S)
            if i in extra:
                v=tuple(start)
                A=rot(R,v)
                tail=walk(A,S,cap,extra[i])
                assert tail
                path=(v,)+tail
                print('trial',i,'first',v,'then',tail,'finishes',replay(R,S,path,k,cap))
                if i==27:
                    for x,y in combinations(R,2):
                        found=False
                        for q in product(x,y):
                            subsets=[[p for p in S if ask(R,p,q)==b] for b in (0,1)]
                            if not all(len(G)==32 for G in subsets):continue
                            pieces=[walk(A,G,cap,2) for G in subsets]
                            if all(pieces):
                                for G,T in zip(subsets,pieces):
                                    replay(R,G,(v,)+T,k,cap)
                                for G in subsets:
                                    for q5 in Q27:
                                        cells=[[p for p in G if ask(R,p,q5)==b] for b in (0,1)]
                                        if all(cells) and all(walk(A,C,cap,1) for C in cells):break
                                    else:raise AssertionError('fifth question missing')
                                print('fourth question',q,'tails false/true',pieces)
                                found=True
                                break
                        if found:break
                    assert found
            else:
                path=tuple(map(tuple,start))
                replay(R,S,path,k,cap)
            length=max(length,len(path))
            depth=max(depth,h)
        assert models==len(W) and depth==df and length<=(5 if i==27 else 4)
        tally[df,dr,length]+=1
        print('orbit',i,'models',len(W),'offline',dr,'online',depth,'max moves',length,flush=True)
    print('summary first/offline/moves',sorted(tally.items()))
    print('PASS')

if __name__=='__main__':
    main()
