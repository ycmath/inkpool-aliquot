"""Endpoint and last-edge certificates on sixteen fixed point-pair tests."""
from paths import *
H = tuple(I)
P = models([0])
targets = S
index = {s:i for i,s in enumerate(S)}
def rename(t,p):
    return tuple(sorted(p[x] for x in t))

def cross(A,x,y):
    return not any(x in t and y in t for t in A)

def step(a,v):
    assert cross(a,*v)
    return move(a,v)

def trans(a,p):
    return image(p,a)

def safe(a,b,v):
    u = energy(a)
    return peak(u,*curve(v,I,u,energy(b)))<=17

@cache
def diff(t,x,y):
    return sum(L[z^y]-L[z^x] for z in t if z!=x)

def z(t,u,x,y):
    if t==u:
        return 0
    twice=3*(diff(t,x,y)+diff(u,y,x))+2*L[x^y]
    assert twice%2==0
    return twice//2

def sig(a,mode=0):
    blk={x:t for t in a for x in t}
    if mode==2 and any(blk[x]==blk[y] for x,y in Q):
        return None
    return tuple((x,y) for x,y in Q if (mode==0 or blk[x]!=blk[y])
                 and z(blk[x],blk[y],x,y)<=1)

PROBES=((1,13),(2,7),(11,14),(4,9))
def check_models():
    for j,p in enumerate(P):
        values=response(R,p)
        for i,q in enumerate(PROBES):
            assert values[q]==14+4*((j>>i&1)^(i==3))
    print('hidden bits verified at threshold 14')

def covers():
    all4=defaultdict(list)
    for t in combinations(H,4):
        assert cost(t)>=0
        all4[t[0]].append((sum(1<<x for x in t),t,cost(t)))
    def walk(rem,b):
        if not rem:
            yield ()
            return
        x=(rem&-rem).bit_length()-1
        for m,t,w in all4[x]:
            if w<=b and m&rem==m:
                for a in walk(rem^m,b-w):
                    yield (t,)+a
    return walk(65535,17)
def edges(a):
    for t,u in combinations(a,2):
        for v in product(t,u):
            b=step(a,v)
            if safe(a,b,v):yield b,v


# The four digits encode the groups in R order, not integer significance.
def label(m):return ''.join(str(m>>i&1)for i in range(4))
routes={
'0000':(),
'1000':((5,3),(4,13),(13,12)),
'0100':((5,3),(2,10),(10,11)),
'0010':((2,4),(4,3),(4,11)),
'0001':((13,11),(2,3),(2,10)),
'1001':((5,3),(4,13),(10,12)),
'1010':((5,3),(4,11),(5,11)),
'0101':((5,3),(2,10),(10,12)),
'0011':((2,4),(4,3),(4,12)),
'0110':((5,3),(2,4),(3,12)),
'1100':((2,4),(2,12),(2,3)),
'1101':((2,4),(2,15),(12,10),(6,3)),
'1110':((10,12),(0,13),(0,11),(5,9)),
'1011':((5,3),(4,15),(11,13),(6,5)),
'0111':((2,4),(0,11),(3,5),(3,9)),
}
def need(m):
    return 0 if m.bit_count()<=2 else 6 if (m^15)&6 else 9
def main():
    check_models()
    allstates=set(covers())
    assert len(allstates)==18774
    obs={a:sig(a) for a in allstates}
    sets=[Counter(index[e]for a in allstates if (e:=sig(a,k))in index)for k in range(3)]
    assert set(sets[0])==set(range(15)) and sets[1]==sets[2]=={0:12}
    print('cap states',len(allstates),'internal false or unavailable',dict(sets[1]))
    # No address at Hamming distance 1 or 2 in the first two swaps,
    # nor at distance 3 in the first three, even with the world known.
    layer={R}
    seen=set(layer)
    for d in range(1,4):
        layer={b for a in layer for b,v in edges(a)}-seen
        seen.update(layer)
        assert seen<=allstates
        assert all(index.get(obs[b],0).bit_count()<=(2 if d==3 else 0) for b in layer)
    for m in range(15):
        e=targets[m]
        want={j for j in H if not j&need(m)}
        epmax=0
        last=0
        for a in allstates:
            if obs[a]!=e:continue
            tt=response(a)
            assert tuple(q for q in Q if tt[q]<=1)==e
            T={j for j,p in enumerate(P) if obs.get(trans(a,p))==e}
            epmax=max(epmax,len(T))
            if m.bit_count()==3:
                for b,v in edges(a):
                    last+=1
                    J={j for j in T if safe(trans(a,P[j]),trans(b,P[j]),rename(v,P[j]))}
                    assert J==want
        if m.bit_count()==3:
            assert epmax==12 and last==24
        vlist=routes[label(m)]
        assert len(vlist)==(0 if m==0 else 4 if m.bit_count()==3 else 3)
        # A physical path is fixed by the bits j & need(m). In world j the
        # template labels on that path are transformed by j XOR (j & need(m)).
        for j,p in enumerate(P):
            a=R
            for q in vlist:
                v=rename(rename(q,P[j&need(m)]),p)
                b=step(a,v)
                assert safe(a,b,v)
                a=b
            assert obs[a]==e
        print(label(m),'endpoints',sets[0][m],'max shared endpoint',epmax,
            'worlds per route',len(want),'probes',need(m).bit_count(),'swaps',len(vlist))
    print('1111 absent')
    print('PASS')
if __name__=='__main__':main()

