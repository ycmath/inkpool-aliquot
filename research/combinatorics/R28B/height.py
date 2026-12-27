"""Sharp bound to exchange opposite address coordinates in a four-row face."""
from loops import *


critical=F(73,4)
target=(0,4,1,5)   # bit 0 exchanged with bit 3 on x=0,4,8,12
M=models(face)

@cache
def succ(A):
    return [(tuple(sorted(v)),B,turn(v)+bytes(range(16,256))) for v,B in moves(A,M,2,critical)]
def word():
    # Retain the eight images of the active slots and the partition.
    z=bytes(x for t in X for x in t)
    gs={bytes(z.index(g[x])for x in z)for g in G if tuple(act(g,x)for x in face)==target}
    assert len(gs)==1
    g=gs.pop()
    print('required active permutation',list(g))
    assert all(g[g[x]]==x for x in g)
    seen=defaultdict(dict)
    seen[R][z]=b''
    layer=[(z,R,b'')]
    for d in range(1,11):
        new=[]
        best=None
        for h,A,w in layer:
            for (x,y),N,t in succ(A):
                q=h.translate(t)
                sk=seen[N]
                if q in sk:continue
                r=w+bytes([16*x+y])
                sk[q]=r
                j=bytes(q[i] for i in g)
                if j in sk:
                    word=sk[j]+r[::-1]
                    if best is None or len(word)<len(best):best=word
                new.append((q,N,r))
        print('level',d,len(new))
        if best:
            word=tuple(divmod(x,16) for x in best)
            A,p,h=run(word,M)
            assert A==R and p in G and h==critical and tuple(act(p,x) for x in face)==target
            return word
        layer=new
    raise AssertionError("no witness")

def check():
    # All endpoints integral. All interior peaks have denominator dividing
    # 4g with g<=36. Thus the strict comparison is represented exactly.
    less=critical-F(1,200)
    p,e,gen=explore(face,4,less)
    assert projected(gen)==[(0,1,2,3)]
    print("strictly below",critical,"widths 2-4",len(p),e,len(gen),"fixed blocks")
    p,e,gen=explore(face,2,critical)
    assert cells(gen)==set(R) and len(projected(gen))==24
    print("at",critical,"width 2",len(p),e,len(gen),"full block wreath product")
    w=word()
    A,g,h=run(w,M)
    assert len(w)==19 and A==R and g in G and h==critical and tuple(act(g,x) for x in face)==target
    print("word length",len(w),"peak 4C",h,"addresses",target)
    print(w)
    print("PASS")

if __name__=="__main__":
    check()
