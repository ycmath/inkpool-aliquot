"""Common loops and their image on coarse-calibrated readings. See R28A."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'R28A'))
from paths import *
from math import factorial, prod

def cells(loops):
    # If two fundamental-loop transports differ by a transposition,
    # that transposition belongs to the loop group.
    c = list(I)
    for t in R:
        for x,y in combinations(t,2):
            if any(comp(turn((x,y)),g) in loops for g in loops):
                a,b = c[x],c[y]
                c = [a if i==b else i for i in c]
    return {tuple(i for i in I if c[i]==a) for a in c}

def classify(U,expected):
    paths,e,loops = explore(U)
    P = projected(loops)
    C = cells(loops)
    if len(U)==4:
        assert len(P)==1 and C==set(X[:2]+Y[:2]+R[2:])
        assert all({g[x] for x in t}==set(t) for t in C for g in loops)
    else:
        assert C==set(R)
        if len(U)==3:
            assert set(P)=={s for s in D if s[0] in (0,3)}
        else:
            assert len(P)==24
    order = len(P)*prod(factorial(len(t)) for t in C)
    # The kernel contains all permutations inside each cell. Thus all
    # lifts in G of the allowed block maps are attained, also in case 4.
    effective = {tuple(act(p,j) for j in I) for p in G if G[p][0] in P}
    row = len(paths),e,len(loops),len(P),order,len(effective)
    assert row[:2]+row[-2:]==expected
    print(U,*row)
    return effective

def kind(t):
    return len(t),len(set.intersection(*(set(S[x]) for x in t)))

def check():
    reps = {(0,):(2095,7456,7962624,128),
            (0,4):(344,917,7962624,128),
            (0,12):(187,369,7962624,128),
            (0,4,8):(117,233,1327104,64),
            face:(87,183,9216,16)}
    print("addresses vertices edges distinct_generators_including_identity projected_order loop_order action_order")
    acts = {kind(T):classify(T,ref) for T,ref in reps.items()}
    all_maps = acts[1,4]
    for t in reps:
        # No loss in taking just one standard face.
        orbit = {tuple(sorted(g[x] for x in t)) for g in all_maps}
        assert orbit=={u for u in combinations(I,len(t)) if kind(u)==kind(t)}
    common = [(i,) for i in I]
    for t in common:
        assert kind(t)[1]>0
        for i in range(t[-1]+1,16):
            if all(set(S[i])&set(S[x]) for x in t):
                common.append(t+(i,))
    assert Counter(map(len,common))=={1:16,2:64,3:64,4:16}
    print("pairwise intersecting",sorted(Counter(map(len,common)).items()))

    def outcomes(t):
        return {tuple(g[x] for x in t) for g in acts[kind(t)]}
    for n,s,ref in ((3,(1,0,3,2),(128,64,64)),(4,(3,1,2,0),(64,16,48))):
        for t in combinations(face,n):
            proper = [outcomes(t[:i]+t[i+1:]) for i in range(n)]
            feasible = outcomes(t)
            compatible = {y for y in product(I,repeat=n)
                          if all(y[:i]+y[i+1:] in proper[i] for i in range(n))}
            assert feasible<=compatible
            assert (len(compatible),len(feasible),len(compatible-feasible))==ref
            # Pure bit permutation; translations absorb conventions of a lift.
            y=tuple(sum(((x>>s[i])&1)<<i for i in range(4)) for x in t)
            assert y in compatible-feasible
        print("size",n,"all proper, feasible, gap",ref,"example",s)
    print("PASS")

if __name__=="__main__":
    check()
