"""When must we decide what to measure, and when must we decide the task?"""
from paths import *
from point import covers, sig, index
import slots

M = models([0])
T = (7,11,13,14)
LEFT,RIGHT = (7,14),(11,13)
FIRST = (2,4)
SECOND = (2,13)
READ = ((7,10),(6,12))

def backward(E):
    # Single known model. Include distance zero in every ball.
    seen = set(E)
    balls = [seen]
    front = seen
    for _ in range(3):
        front = {N for A in front for _,N in moves(A,[I])}-seen
        seen = seen|front
        balls.append(seen)
    return balls

def common(A,ball):
    return all(image(p,A) in ball for p in M)

def blind(A):
    # All 120 pairs at each of the two allowed thresholds.
    return len({tuple((v<=1,v<=8) for v in response(A,p).values()) for p in M})==1

def hidden_symmetry():
    keys = {key(p):j for j,p in enumerate(M)}
    acts = {tuple(keys[key(comp(p,g))] for p in M)
            for g in G if act(g,0)==0}
    affine = {tuple(b^sum(((j>>s[i])&1)<<i for i in range(4)) for j in I)
              for s in D for b in I}
    assert acts==affine and len(acts)==128
    # Even the coarsening forced by one nontrivial merged pair would
    # identify incompatible worlds. Translate to 0 and rotate the difference.
    for u in I[1:]:
        orbit = {0}|{p[u] for p in acts if p[0]==0}
        assert any(((v^w)&6) and ((v^w)&9) for v in orbit for w in orbit)
    print("address stabilizer actions",len(acts),"equivariant safe cells are singletons")

def witness():
    # Branch only on the two bits. No further probes or free renaming.
    B = move(move(R,FIRST),SECOND)
    print("first two",FIRST,SECOND,"threshold 8 probes",READ)
    for j,p in enumerate(M):
        z = response(B,p)
        u = z[READ[0]]<=8
        v = z[READ[1]]>8
        assert (z[READ[0]],z[READ[1]])==(12-10*((j>>1)&1),8+6*((j>>2)&1))
        a = 7 if u else 15
        b = 14 if v else 6
        third = tuple(sorted((a,b)))
        fourth = tuple(sorted(({6,7,14,15}-{a,b})))
        prefix = (FIRST,SECOND,third)
        for m,suffix in [(11,((10,12),(2,12))),
                         (13,((11,13),(4,10))),
                         (15,(fourth,(3,10),(2,4)))]:
            A,g,h = run(prefix+suffix,[p])
            assert h==17
            if m==15:
                assert A==R and g in G and act(g,0)==15
                assert graph(R,comp(p,g))==graph(R)
            else:
                assert sig(image(p,A))==S[m]
                assert tuple(t for t,y in response(A,p).items() if t in Q and y<=1)==S[m]
        if j&9==0:
            print("j & 6",j,"third",third,"slot fourth",fourth)
    # A symmetry preserving the first swap interchanges the two task pairs.
    g=next(g for g in G if act(g,0)==0 and image(g,(FIRST,))==(FIRST,)
           and {act(g,t) for t in RIGHT}==set(LEFT))
    assert g==inv(g)
    print("other family via",list(g),"second",image(g,(SECOND,))[0])

def prove():
    hidden_symmetry()
    witness()
    goals=defaultdict(list)
    for A in covers():
        x=index.get(sig(A))
        if x in T:
            goals[x].append(A)
    balls={m:backward(goals[m]) for m in T}
    first=[(tuple(sorted(v)),A) for v,A in moves(R,M)]
    second=[((q,tuple(sorted(v))),B) for q,A in first for v,B in moves(A,M)]
    assert len(first)==4 and len(second)==164
    assert blind(R) and all(blind(A) for _,A in first)
    for m in T:
        cand={A for _,A in second if common(A,balls[m][2])}
        assert len(cand)==1 and all(blind(A) for A in cand)
        third={B for A in cand for _,B in moves(A,M) if common(B,balls[m][1])}
        assert not third
        print("target",m,"balls",list(map(len,balls[m])),
              "viable after two",len(cand),"blind, viable after three",len(third))
    # After two swaps, allow a new oracle to identify the true model for free.
    # A slot word must still be extendible to a shortest path in every world.
    short=slots.enumerate_short()
    support=defaultdict(set)
    for j,p in enumerate(M):
        for w in short:
            pref=tuple(tuple(sorted(p[x] for x in v)) for v in w[:2])
            support[pref].add(j)
    assert Counter(map(len,support.values()))=={8:32,16:16}
    candidates={w for w in support if len(support[w])==16}
    kept={w:tuple(m for m in T if common(A,balls[m][3]))
          for w,A in second if w in candidates}
    assert set(kept)==candidates and Counter(kept.values())=={LEFT:8,RIGHT:8}
    print("two swaps allowing the slot task",len(kept),"point options",sorted(Counter(kept.values()).items()))
    # Even an oracle from time 0 cannot delay the last choice beyond swap 3.
    for w in short:
        A,_,h=run(w[:4],[I])
        assert h<=17 and not any(A in balls[m][1] for m in T)
    print("after four swaps, common slot and point prefixes in one model",0)
    print("PASS")

if __name__=="__main__":
    prove()
