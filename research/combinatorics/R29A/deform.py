"""Certificates for the three-parameter positive semidefinite family.
The continuum is covered by the inequalities in DEFORMATION_KO.md,
not by interpolation between sample runs of a search.
"""
from model import *

S0=F(3,4)
Z=F(0)
vertices=[(F(1),Z,Z),(S0,Z,Z),(S0,F(1),Z),(S0,Z,F(1))]
M=models([0])
PA=((4,12),(3,5),(10,3),(8,1),(13,10))
PC=((4,13),(12,4),(10,12),(3,5),(13,3))
SB=((2,4),(2,13),(6,15),(7,14),(3,10),(2,4))
SC=((10,12),(2,3),(5,13),(2,13),(11,12),(4,10),(4,11),(3,5))

def coeff(a,b):
    return (a,b,b,a)

def price(x,y,s,a,b):
    return s*L[x^y]+sum(d*(int(x in t)-int(y in t))**2 for d,t in zip(coeff(a,b),Y))/2

def split(A):
    return sum(1<<i for i,(x,y) in enumerate(Y) if not any(x in t and y in t for t in A))

def value(A,s,a,b):
    n=split(A)
    return 16*(1-s)+s*energy(A)+sum(d for i,d in enumerate(coeff(a,b)) if (n>>i)&1)

def segment(A,v,s,a,b):
    u=value(A,s,a,b)
    w=value(move(A,v),s,a,b)
    g=2*price(*v,s,a,b)
    return u,w,g,peak(u,*curve_d(u,w,g))

def curve_d(u,w,g):
    return w-u+g,g

def check_vertices():
    for x in I:
        chi=[(-1)**(x>>i&1) for i in range(4)]
        assert K[x]==1+2*sum(chi)+sum(r*t for r,t in combinations(chi,2))
    z=response(R)
    for s,a,b in vertices:
        for x,y in product(I,repeat=2):
            gram=s*K[x^y]+15*(1-s)-a-b+2*sum(
                d*(int(x in e)-F(1,2))*(int(y in e)-F(1,2))
                for d,e in zip(coeff(a,b),Y))
            assert gram==15-2*price(x,y,s,a,b)
        for t in combinations(I,4):
            c=sum(price(x,y,s,a,b) for x,y in combinations(t,2))-(40*s-4+a+b)
            assert c>=0
            assert c==s*cost(t)+4*(1-s)-a-b+sum(
                d*len(set(t)&set(e))*(4-len(set(t)&set(e)))/2 for d,e in zip(coeff(a,b),Y))
        for v in cycles(R,2):
            u,w,g,h=segment(R,v,s,a,b)
            zz=F(3,2)*(w-u+g)-g
            q=tuple(sorted(v))
            assert u==16 and (zz<=1)==(q in S[0]) and (zz<=8)==(q in Q)
            assert (h<=17)==(q in S[0])
            if q in Q:
                assert zz==s*z[q]
    print("PSD decomposition, block nonnegativity, initial calibration at vertices",len(vertices))

def orbit(word,kind):
    # One word and its images under the label group, indexed by split pair.
    family={}
    for g in G:
        if act(g,0)!=0:
            continue
        w=tuple(tuple(sorted((g[x],g[y]))) for x,y in word)
        A=R
        p=I
        mask=0
        for v in w:
            assert not any(set(v)<=set(t) for t in A)
            A=move(A,v)
            p=comp(turn(v),p)
            mask|=split(A)
        assert mask in (6,9)
        if kind=="slot":
            assert A==R and p in G and act(p,0)==15
        dom=[]
        for j,m in enumerate(M):
            B=R
            h=F(16)
            for x,y in w:
                v=m[x],m[y]
                h=max(h,segment(B,v,F(1),Z,Z)[-1])
                B=move(B,v)
            if kind=="point":
                vals=response(B)
                if h<=F(254,9) and tuple(q for q in Q if vals[q]<=1)==S[15]:
                    dom.append(j)
            elif h<=17:
                dom.append(j)
        assert len(dom)==4 and len({j&mask for j in dom})==1
        family.setdefault(tuple(dom),(w,mask))
    assert len(family)==8
    return family

def path_heights(w,p,v):
    A=R
    H=[]
    for x,y in w:
        q=p[x],p[y]
        assert not any(set(q)<=set(t) for t in A)
        H.append(segment(A,q,*v)[-1])
        A=move(A,q)
    return A,H

def point_height(s,a,b):
    return 16*(1-s)+min(s*F(254,9)+2*min(a,b),s*F(260,9))

def slot_height(s,d):
    return 16+(8*s+4*d)**2/(4*(16*s+2*d))

def verify():
    check_vertices()
    points=orbit(PA,"point")
    slots=orbit(SB,"slot")
    assert points.keys()==slots.keys()
    for v in vertices:
        s,a,b=v
        for j,p in enumerate(M):
            A,H=path_heights(PC,p,v)
            assert max(H)==16*(1-s)+s*F(260,9)
            ans=response(A)
            assert tuple(q for q in Q if ans[q]<=1)==S[15]
            A,H=path_heights(SC,p,v)
            assert A==R and max(H)==16+s
            q=I
            for e in SC:
                q=comp(turn(e),q)
            assert act(q,0)==15 and q in G
        for family in (points,slots):
            for dom,(w,mask) in family.items():
                d=a if mask==9 else b
                for j in dom:
                    A,H=path_heights(w,M[j],v)
                    if family is points:
                        assert max(H)==H[-1]==16*(1-s)+s*F(254,9)+2*d
                    else:
                        assert H[2]==H[3]==slot_height(s,d)
                        assert all(H[k]==16+s for k in (0,1,4,5))
    print("common and line witnesses verified, directions",len(slots))
    for s,a,b in [(F(1),Z,Z),(S0,F(1,4),F(1,4)),(F(99,100),F(3,200),F(3,200)),
                  (F(9,10),Z,F(1,5)),(S0,Z,F(1,10))]:
        u=min(a,b)
        P="all" if 3*u>=s else "".join(name for d,name in zip((a,b),"rc") if d==u)
        L6="".join(name for d,name in zip((a,b),"rc") if slot_height(s,d)<=17)
        print("s,a,b",str(s),str(a),str(b),"point",point_height(s,a,b),P,
              "slot",6 if L6 else 8,L6 or "all")
    print("PASS")

if __name__=="__main__":
    verify()
