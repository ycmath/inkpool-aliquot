"""All point detectors with the original response at R.
Python 3.10+ with R28A on PYTHONPATH. No path search.
"""
from point import z
from paths import *

M=models([0])
CELLS=((4,8),(6,8),(8,8),(10,8),(6,12),(8,12),(10,12))
# Each word is a witness, not necessarily shortest. A zero bit in a
# mask means that the corresponding world is not requested.
LINE=((4,12),(3,5),(10,3),(8,1),(13,10))
ALL=((4,13),(12,4),(10,12),(3,5),(13,3))
HALF=((12,13),(10,12),(11,10),(10,2),(0,8),(12,11))
BALL=((11,7),(3,9),(14,7),(10,2),(0,7),(13,4))
SIX=((12,15),(10,12),(3,6),(3,8),(3,4),(13,2),(0,7),(13,10))
LAST=((12,15),(10,12),(3,6),(3,8),(3,4),(10,2),(0,7))
L0=(F(254,9),0x0055,LINE)
EASY=(L0,(F(260,9),0xffff,ALL))
MID=(L0,(F(272,9),0x00ff,HALF),(F(153,4),0x0117,BALL),
     (F(398,9),0x0157,SIX),(F(45),0x0357,LAST))
HARD=(L0,(F(45),0x0241,LAST))

def regime(cell):
    return EASY if cell[0]<8 else MID if cell[0]==8 else HARD

def yes(pair,ans,cell):
    g=2*L[pair[0]^pair[1]]
    assert g in (10,16)
    return 2*(ans+g)<=3*cell[g==16]

def terminal(A,cell):
    Z=response(A)
    return tuple(q for q in Q if any(set(q)<=set(t) for t in A)
                 or yes(q,Z[q],cell))==S[15]

@cache
def compatible(t,u):
    valid=127
    for x,y in product(t,u):
        q=tuple(sorted((x,y)))
        if q not in Q:
            continue
        ans=z(t,u,x,y)
        valid &= sum(1<<i for i,cell in enumerate(CELLS) if yes(q,ans,cell)==(q in S[15]))
        if not valid:
            break
    return valid

def endpoints():
    # Build each unordered cover once. A test between completed blocks
    # is unaffected by any later choice of blocks.
    by_min=defaultdict(list)
    for t in combinations(I,4):
        if all(q not in Q or q in S[15] for q in combinations(t,2)):
            by_min[t[0]].append((sum(1<<x for x in t),t))
    def extend(A,left,valid):
        if not left:
            yield A,valid
            return
        for f,t in by_min[(left&-left).bit_length()-1]:
            if left&f!=f:
                continue
            s=valid
            for u in A:
                s &= compatible(t,u)
                if not s:
                    break
            if s:
                yield from extend(A+(t,),left^f,s)
    return list(extend((),65535,127))

def last_edges(E):
    # Keep domains containing the reference world. Translate at the end.
    best={}
    for A in sorted(E):
        group=[(j,p,energy(A,p)) for j,p in enumerate(M) if image(p,A) in E]
        for v in cycles(A,2):
            B=move(A,v)
            val={j:peak(t,*curve(v,p,t,energy(B,p))) for j,p,t in group}
            for h in sorted(set(val.values())):
                if val[0]<=h:
                    mask=sum(1<<j for j,c in val.items() if c<=h)
                    if mask not in best or h<best[mask]:
                        best[mask]=h
    return best

def transform(mask,s,x):
    return sum(1<<(x^sum(((i>>s[j])&1)<<j for j in range(4)))
               for i in I if mask>>i&1)

@cache
def orbit(mask):
    return {transform(mask,s,x) for s in D for x in I}

def outer(E):
    best=last_edges(E)
    return {(h,min(orbit(m))) for m,h in best.items()
        if not any(m!=n and m&n==m and r<=h for n,r in best.items())}

def witness(cell,h,m,w):
    dom=0
    for j,p in enumerate(M):
        A,_,high=run(w,[p])
        if high<=h and terminal(image(p,A),cell):
            dom |= 1<<j
    assert dom==m,(cell,h,dom,m)

def counts(facets):
    ok={0}
    for m in facets:
        t=m
        while t:
            ok.add(t)
            t=(t-1)&m
    minimal=[m for m in range(1,65536) if m not in ok and
             all((m^(1<<i)) in ok for i in I if m>>i&1)]
    return len(ok),sorted(Counter(m.bit_count() for m in minimal).items())

def report(phases):
    seen=set()
    for h,m,_ in phases:
        seen.update(orbit(m))
        facets={v for v in seen if not any(v!=w and v&w==v for w in seen)}
        assert max(map(int.bit_count,facets)) in (4,8,16)
        f=sorted(Counter(v.bit_count() for v in facets).items())
        print("  peak",str(h),"representative",tuple(i for i in I if m>>i&1),
              "maximal",f,"feasible & minimal failures",counts(facets))

def check():
    keymap={key(p):j for j,p in enumerate(M)}
    actions=set()
    for g in G:
        if act(g,0)==0:
            assert act(g,15)==15
            actions.add(tuple(keymap[key(comp(p,g))] for p in M))
    expected={tuple(transform(1<<i,s,t).bit_length()-1 for i in I)
              for s in D for t in I}
    assert actions==expected
    data=endpoints()
    assert len(data)==1654
    for i,cell in enumerate(CELLS):
        E={a for a,b in data if b>>i&1}
        assert len(E)==(1654,758,258,98,598,258,98)[i]
        assert all(terminal(A,cell) for A in E)
        phases=regime(cell)
        # A universal word at 260/9 rules out any later improvement.
        low={A for A in E if energy(A)<=F(260,9)} if phases==EASY else E
        assert outer(low)=={(h,min(orbit(m))) for h,m,_ in phases}
        for h,m,w in phases:
            witness(cell,h,m,w)
        print("cell",cell,"endpoints",len(E),"last-edge scan",len(low),
              "regime",cell[0] if cell[0]>6 else 6)
    for name,phases in [("4 or 6",EASY),("8",MID),("10",HARD)]:
        print("first coordinate",name)
        report(phases)
    print("PASS")

if __name__=="__main__":
    check()
