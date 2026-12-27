"""Fixed point names, antipodal address. No cap imposed on the endpoint scan."""
from point import P, sig, rename, z
from paths import *

def endpoints():
    # A failed test entirely inside earlier blocks cannot be fixed later.
    desired = set(S[15])
    parts = defaultdict(list)
    for t in combinations(I,4):
        if any(x in t and y in t and (x,y) not in desired for x,y in Q):
            continue
        parts[t[0]].append((sum(1<<x for x in t),t))

    @cache
    def compatible(t,u):
        for x in t:
            for y in u:
                q = (x,y) if x<y else (y,x)
                if q in Q and (z(t,u,x,y)<=1)!=(q in desired):
                    return False
        return True

    def walk(A,rem):
        if rem==0:
            yield A
            return
        i=(rem&-rem).bit_length()-1
        for m,t in parts[i]:
            if m&rem==m and all(compatible(u,t) for u in A):
                yield from walk(A+(t,),rem^m)
    return set(walk((),65535))

def verify():
    E = endpoints()
    assert len(E)==758 and all(sig(A)==S[15] for A in E)
    hist = Counter(energy(A) for A in E)
    print("endpoints",len(E),"4C histogram",sorted(hist.items()))
    A0 = sorted(A for A in E if energy(A)==28)
    assert len(A0)==32 and min(hist)==28 and min(set(hist)-{28})==30
    lo,hi = F(254,9),F(260,9)
    # Work in one reference world. Then transport by hidden flips.
    cheap = Counter()
    for A in A0:
        for v in cycles(A,2):
            B = move(A,v)
            h = peak(28,*curve(v,I,28,energy(B)))
            assert h>=lo
            if h>=hi:
                continue
            assert h==lo
            good=[]
            for j,p in enumerate(P):
                if image(p,A) not in E or energy(A,p)!=28:
                    continue
                hp = peak(28,*curve(v,p,28,energy(B,p)))
                if hp<hi:
                    assert hp==lo
                    good.append(j)
            cheap[tuple(good)]+=1
    assert cheap=={(0,1,8,9):16,(0,2,4,6):16}
    print("last edges strictly below",hi,sorted(cheap.items()))
    one = ((4,13),(12,4),(10,12),(3,5),(13,3))
    A,g,h = run(one,P)
    assert h==hi and all(image(p,A) in E for p in P)
    print("universal",h,one)
    word = ((11,13),(14,11),(11,7),(4,5),(3,4),(13,3))
    orbit = {}
    for g in G:
        if act(g,0)!=0:
            continue
        assert act(g,15)==15
        w = tuple(rename(v,g) for v in word)
        if w in orbit:
            continue
        A,_,h = run(w,[I])
        good = tuple(j for j,p in enumerate(P) if image(p,A) in E and run(w,[p])[2]<=lo)
        orbit[w]=good
    expected={tuple(j for j in I if (j^x)&k==0) for k in (6,9) for x in I}
    assert set(orbit.values())==expected
    print("assisted",lo,"example",word,"domains",sorted(expected))
    print("PASS")

if __name__=="__main__":
    verify()
