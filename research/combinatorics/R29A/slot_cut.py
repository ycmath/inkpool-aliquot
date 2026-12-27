"""Local, no path enumeration. Set PYTHONPATH to the R28A directory."""
from paths import *

def length(q):
    live=set(I)
    n=16
    while live:
        x=min(live)
        n-=1
        while x in live:
            live.remove(x)
            x=q[x]
    return n

def score(v,A=R):
    a=energy(A)
    return peak(a,*curve(v,I,a,energy(move(A,v))))

def check():
    H=[p for p in G if key(p)==key(I)]
    M=models([0])
    root=(2,4)
    heights=sorted({score(v) for v in cycles(R,2)})
    assert heights[:2]==[F(17),F(98,5)]
    assert {tuple(sorted(v)) for v in cycles(R,2) if score(v)<F(98,5)}==set(BASE)
    # Eight isometries carry (first swap, moved opposite group pair)
    # to all 4 x 2 such cases. Hidden coordinates transform by block permutation.
    assert len(H)==8
    pair=(1,2)
    images={(image(p,(root,))[0],tuple(sorted(G[p][0][i] for i in pair))) for p in H}
    assert images==set(product(BASE,((1,2),(0,3))))
    for g in H:
        assert act(g,0)==0 and act(g,15)==15
        for j,p in enumerate(M):
            z=sum(((j>>G[g][0][i])&1)<<i for i in range(4))
            assert key(comp(p,g))==key(M[z])
    # Optional endpoint-only checks for the cycle argument.
    T=[p for p in G if act(p,0)==15]
    assert len(T)==128 and min(map(length,T))==4
    for p in T:
        if length(p)>7:continue
        b=blockmap(p)
        if b==(0,1,2,3):
            assert all(p[t[0]]==t[1] for t in X)
        else:
            assert b in ((0,2,1,3),(3,1,2,0))
            for k,t in enumerate(X):
                assert all((p[x]==x if b[k]==k else p[p[x]]==x) for x in t)
        for w in BASE:
            if w!=root:
                assert length(comp(turn(w),comp(p,turn(root))))==length(p)+2
    tx=((2,13),(3,10))
    ty=((6,15),(14,7),(6,7),(14,15))
    sx=((),tx[:1],tx[1:],tx)
    sy=((),)+tuple((v,)for v in ty)+(ty[:2],)
    cost_table=[]
    for r in sx:
        row=[]
        for c in sy:
            A=move(R,root)
            for v in r+c:A=move(A,v)
            row.append(energy(A))
        cost_table.append(row)
    assert cost_table==[[8,16,16,22,22,24],[16,8,24,22,22,16],
                        [16,24,8,22,22,16],[24,16,16,22,22,8]]
    print("boundary",heights[:2],"isometries",len(H),"endpoint candidates",len(T))
    for row in cost_table:print(*row)
    # One lift of the middle cut suffices. Conjugating by passive flips and
    # isometries gives all eight possible lines of the hidden 4x4 grid.
    assert all(2*L[v[0]^v[1]]==16 for v in (root,)+tx+ty[:2])
    assert peak(8,24,16)==peak(16,8,16)==17
    print('per model',len(H)*2*2*2,'word-domain incidences',len(H)*2*2*2*len(M),'distinct',len(H)*2*2*2*len(M)//4)
    word=(root,tx[0],ty[0],ty[1],tx[1],root)
    A,g,h=run(word,[M[j] for j in I if j&6==0])
    assert A==R and g in G and act(g,0)==15 and h==17
    print("one lift",word,"4C peak",h)
    print("PASS")

if __name__=='__main__':
    check()
