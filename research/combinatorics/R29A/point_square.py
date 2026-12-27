"""R29 local proof checks. PYTHONPATH must include R28A. No full endpoint or path search."""
from model import I, X, Y, L, S, Q, F, energy, cost, combinations, product, move, curve, peak, models, G, act, image
from paths import run


def proj(x):
    return ((x >> 0)&1, (x >> 3)&1)


def sign(x,edge,k):
    return 1 if proj(x)[1-k]==proj(edge[0])[1-k] else -1


def phi(x,edge):
    return sum(L[x^w] for w in edge)


def swap_delta(t,u,x,y):
    return energy(move((t,u),(x,y)))-energy((t,u))


def read(t,u,x,y):
    return 3*swap_delta(t,u,x,y)//2+L[x^y]


def pot(t,x):
    return sum(L[x^y] for y in t)


def same_bit(a,b,k):
    return proj(a)[k]==proj(b)[k]


def dist(x,y):
    return sum(a!=b for a,b in zip(proj(x),proj(y)))


def verify():
    left,right=X[0]+X[3],X[1]+X[2]
    passive=Y[0]+Y[1]+Y[2]+Y[3]
    active=left+right
    assert {tuple(sorted((x,15^x))) for x in left}==set(S[15])
    assert {tuple(sorted((x,y))) for x in left for y in right}==set(Q)
    for row,other in ((left,right),(right,left)):
        assert all(pot(row,x)==26 for x in active)
        for y in other:
            w,=[x for x in row if proj(x)==proj(y)]
            assert L[w^y]==8 and w!=(15^y)
            assert all(L[w^z]<=L[y^z] for z in passive+other if z!=y)
        for x,y in combinations(row,2):
            assert L[x^y]==(9 if dist(x,y)==1 else 8)
    # Check the single-block energy inequality, no assignment enumeration.
    counts={}
    for t in combinations(I,4):
        a=[x for x in t if x in active]
        if any(x in left for x in a) and any(x in right for x in a):
            if len(a)!=2 or a[0]^a[1]!=15:
                continue
            b=[x for x in t if x in passive]
            assert cost(t)>=7 and (cost(t)==7)==(L[b[0]^b[1]]==5)
        elif 1<=len(a)<=3:
            d=sum(L[x^15^y]-L[x^y] for x in a for y in t if x!=y)
            assert cost(t)+d//2>=4
            counts[len(a)]=min(counts.get(len(a),99),cost(t)+d//2)
    print("lower envelope of corrected pure blocks",sorted(counts.items()))
    edges=[e for e in combinations(passive,2) if L[e[0]^e[1]]==5]
    assert len(edges)==8
    def direction(e):
        return int(not same_bit(*e,1))
    for x,e in product(active,edges):
        assert phi(x,e)==15-2*sign(x,e,direction(e))
    count=0
    cheap=0
    for (x,y),(e,f) in product(combinations(left,2),product(edges,repeat=2)):
        if set(e)&set(f):continue
        count+=1
        t=(x,x^15)+e
        u=(y,y^15)+f
        i,j=direction(e),direction(f)
        r,s=sign(x,e,i),sign(y,f,j)
        if dist(x,y)==1:
            k=int(not same_bit(x,y,1))
            val=r*(i==k)-s*(j==k)
            assert read(t,u,x,y^15)==8+6*val
            assert read(t,u,x^15,y)==8-6*val
        else:
            assert read(t,u,x,y^15)==read(t,u,x^15,y)==8
            k=-1
        if min(read(t,u,x,y^15),read(t,u,x^15,y))<=1:
            continue
        for v in product(t,u):
            h=peak(28,*curve(v,I,14,energy(move((t,u),v))))
            match=(k!=-1 and i==j!=k and r==s and v==((x,y) if r<0 else (x^15,y^15)))
            if h<F(260,9):
                assert match and h==F(254,9),(t,u,i,j,k,r,s,v,h)
                cheap+=1
            else:assert not match
    assert (count,cheap)==(240,32)
    print("local block pairs",count,"cheap exit edges",cheap)
    # One constructive witness for the inner bound. Relabel through address symmetries.
    word=((11,13),(14,11),(11,7),(4,5),(3,4),(13,3))
    A,_,h=run(word,[I])
    assert h==F(254,9) and all(any(set(q)<=set(t) for t in A) for q in S[15])
    from model import response
    P=models([0])
    def works(w,p):
        a,_,h=run(w,[p])
        return h<=F(254,9) and tuple(e for e,z in response(a,p).items() if e in Q and z<=1)==S[15]
    masks={tuple(i for i,p in enumerate(P) if works(w,p)) for w in
           {tuple(tuple(sorted(g[x] for x in v)) for v in word) for g in G if act(g,0)==0}}
    assert masks=={tuple(i for i in I if not (i^b)&m) for b in I for m in (6,9)}
    print("witness domains",sorted(masks))
    print("PASS")


if __name__=="__main__":
    verify()
