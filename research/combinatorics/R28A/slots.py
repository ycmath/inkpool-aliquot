"""Exact slot-return distances and all minimal information partitions."""
from paths import *
Z=I
T={v:turn(v)+bytes(range(16,256)) for v in pairs}
U=models([0])
targets={p:act(p,0) for p in G}
def trans(q,p):
    return tuple(sorted((p[q[0]],p[q[1]])))

def relabel(A,p):
    return image(p,A)

def choices(A):
    for v in cycles(A,2):
        yield tuple(sorted(v))

def ok(A,B,v,w):
    a=energy(A,w)
    return peak(a,*curve(v,w,a,energy(B,w)))<=17

def z(A,q,p):
    return response(A,p)[q]

@cache
def steps(A):
    vals=[]
    for q in choices(A):
        B=relabel(A,T[q])
        if ok(A,B,q,Z):vals.append((q,B))
    return vals

def domain(path,mask):
    A=R
    p=Z
    I=set(range(len(U)))
    for q in path:
        assert q in set(choices(A))
        p=p.translate(T[q])
        B=relabel(A,T[q])
        I={j for j in I if ok(A,B,q,U[j])}
        A=B
    assert A==R and targets[p]==mask
    return tuple(sorted(I))

# Every feasible return of length 2d or 2d+1 has a prefix and the reverse
# of a suffix of length d from R, with endpoints equal or one swap apart.
# Keep ALL paths, including repeated permutations. Commands name points.
def enumerate_short():
    found=[99]*16
    anti=defaultdict(set)
    F=[(Z,R,())]
    for d in range(4):
        idx=defaultdict(list)
        for p,A,r in F:idx[A].append((p,r))
        print('prefix length',d,'paths',len(F),'partitions',len(idx))
        for p,A,r in F:
            ip=inv(p)+bytes(range(16,256))
            for mid,B in [(None,A)]+steps(A):
                for j,s in idx.get(B,()):
                    end=(j if mid is None else j.translate(T[mid])).translate(ip)
                    m=targets.get(end)
                    if m is None:
                        continue
                    length=2*d+(mid is not None)
                    found[m]=min(found[m],length)
                    if m==15:
                        anti[length].add(s+(() if mid is None else (mid,))+r[::-1])
        if d<3:
            F=[(p.translate(T[q]),B,r+(q,))for p,A,r in F for q,B in steps(A)]
    assert found==[0]+[4+m.bit_count() for m in range(1,15)]+[6]
    assert set(anti)=={6} and len(anti[6])==64
    print('known model',found,'antipodal paths',len(anti[6]))
    return anti[6]

# Indexed by subset mask of the four active pairs. Even when the model
# is hidden, all of these return each block individually to itself.
routes=[
 (),
 ((3,5),(3,4),(2,3),(2,4),(3,5)),
 ((2,4),(5,13),(3,13),(2,4),(3,5)),
 ((2,4),(5,13),(3,13),(2,3),(3,4),(3,5)),
 ((3,5),(2,10),(4,10),(2,4),(3,5)),
 ((3,5),(3,4),(2,3),(4,10),(2,10),(3,5)),
 ((2,4),(5,13),(3,13),(4,10),(2,10),(3,5)),
 ((10,12),(2,13),(3,13),(2,5),(4,10),(4,12),(3,5)),
 ((3,5),(4,12),(11,12),(4,11),(3,5)),
 ((10,12),(2,3),(2,5),(11,12),(10,11),(3,5)),
 ((10,12),(5,13),(3,13),(11,12),(10,11),(3,5)),
 ((10,12),(2,13),(3,13),(2,5),(11,12),(10,11),(3,5)),
 ((3,5),(10,12),(11,12),(4,10),(4,11),(3,5)),
 ((10,12),(2,3),(2,5),(11,12),(4,10),(4,11),(3,5)),
 ((10,12),(5,13),(3,13),(11,12),(4,10),(4,11),(3,5)),
 ((10,12),(2,3),(5,13),(2,13),(11,12),(4,10),(4,11),(3,5)),
]

def verify():
    for m,path in enumerate(routes):
        p=Z
        for q in path:p=p.translate(T[q])
        assert p==flip(m) and len(path)==0+(4 if m else 0)+m.bit_count()
        assert len(domain(path,m))==16
    print('universal upper bounds',list(map(len,routes)))
    short=enumerate_short()
    # Pull each short path back to each model w via w^{-1}. This preserves
    # the antipodal target since w stabilizes M and Hamming distance.
    allpaths={tuple(trans(q,inv(w)) for q in r)for w in U for r in short}
    domains=defaultdict(list)
    for r in sorted(allpaths):
        domains[domain(r,15)].append(r)
        p=Z
        for q in r:p=p.translate(T[q])
        moved=tuple(k for k,t in enumerate(R) if set(p[x]for x in t)!=set(t))
        assert moved in ((0,3),(1,2))
    assert len(allpaths)==256 and len(domains)==8 and all(len(t)==4 and len(v)==32 for t,v in domains.items())
    print('antipodal all paths',len(allpaths),'by domain',len(domains))
    for t in sorted(domains):print(t,len(domains[t]),domains[t][0])
    # Two incompatible minimal readouts. Each pair of threshold probes
    # splits U into four disjoint safe sets, each pair of cells across the
    # two readouts intersects in exactly one world.
    partitions=[]
    for tests in [((0,13),(3,8)),((2,7),(5,6))]:
        group_by=defaultdict(list)
        for j,w in enumerate(U):
            group_by[tuple(z(R,q,w)<=14 for q in tests)].append(j)
        blockset=set(map(tuple,group_by.values()))
        assert len(blockset)==4 and blockset<=domains.keys()
        partitions.append(blockset)
        print('two-bit tests',tests)
        for answers,block in sorted(group_by.items()):
            print(answers,block,domains[tuple(block)][0])
    A,B=partitions
    assert A|B==set(domains) and all(len(set(a)&set(b))==1 for a in A for b in B)

    masks = {k:{tuple(j for j in I if j&k==t) for t in I if t&k==t} for k in (6,9)}
    assert A==masks[9] and B==masks[6]
    return domains

if __name__=='__main__':
    verify()
    print("PASS")
