"""Exact operator bound on the entire real gate. No solver or third-party packages."""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from math import lcm
from gate import P,S,covers,Z,mon,score
if not __debug__:raise RuntimeError("enable assertions")
BASE=[mon(k) for k in range(6)]
Y=BASE[1]
W=[(1,)+row for row in BASE[2]]
K=tuple(sorted(P[0]+P[1]))
T=tuple(tuple(sorted(set(p+s))) for p,s in zip(P,S))
ELL=(26,0,10,-2,6,6,-6,-4,5,5,4,0,0,-5,-5,0)
def flip(z):
    return ((z&19)^1)^((z&4)<<1)^((z&8)>>1)
assert all(flip(flip(z))==z for z in Z)
assert set(T[1])==set(map(flip,T[0]))

def tr(A):return list(zip(*A))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mm(A,B):
    C=tr(B)
    assert len(A[0])==len(B)
    return [[dot(x,y)for y in C]for x in A]
def inv(A):
    n=len(A)
    B=[list(map(F,r))+[F(i==j)for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        k=next(k for k in range(j,n)if B[k][j])
        B[j],B[k]=B[k],B[j]
        B[j]=[v/B[j][j] for v in B[j]]
        for i in range(n):
            if i!=j and B[i][j]:
                B[i]=[a-B[i][j]*b for a,b in zip(B[i],B[j])]
    assert all(B[i][j]==int(i==j)for i in range(n)for j in range(n))
    return [r[n:] for r in B]
def integerize(A):
    d=lcm(*(v.denominator for row in A for v in row))
    return [[int(d*v)for v in row]for row in A],d
def pick(A,t):return [A[z]for z in t]
@lru_cache(None)
def freedom(t):
    triples=tr(pick(BASE[3],t))
    a=next(col for col in triples if all(dot(col,y)==0 for y in tr(pick(Y,t))))
    def moments(k):
        v=tuple(dot(col,a)for col in tr(pick(BASE[k],t)))
        assert all(x%4==0 for x in v)
        return tuple(x//4 for x in v)
    v,f=moments(3),moments(5)
    assert dot(v,v)==dot(f,f)==4
    return a,v,f
@lru_cache(None)
def residual(t,k):
    B=Y if k%2 else W
    X=pick(B,t)
    gram=mm(X,tr(X))
    if k%2 and len(t)==4:
        a=freedom(t)[0]
        gram=[[v+a[i]*a[j]for j,v in enumerate(row)]for i,row in enumerate(gram)]
    A=mm(mm(B,tr(X)),inv(gram))
    pred=mm(A,pick(BASE[k],t))
    R=[[v-w for v,w in zip(z,q)] for z,q in zip(BASE[k],pred)]
    for j,z in enumerate(t):
        if k%2 and len(t)==4:
            a,v,f=freedom(t)
            assert R[z]==[a[j]*x for x in (v if k==3 else f)]
        else:assert not any(R[z])
    return integerize(R)
@lru_cache(None)
def residual4(t):
    R,d=residual(t,4)
    return [F(dot(r,r),8*d*d)for r in R]
@lru_cache(None)
def residual35(t):
    R,d=residual(t,3)
    U,e=residual(t,5)
    n=lcm(d,e)
    return [[a*(n//d)for a in r] for r in R],[[a*(n//e)for a in r]for r in U],n
def weights(R):
    C=[[F(5*a+4*b,36)for a,b in zip(score(p),score(s))]for p,s in zip(P,S)]
    C.extend([[F(v,4)for v in score(t)]for t in R])
    price=[max(col) for col in tr(C)]
    assert sum(price,F(0))/4==48-F(26,9)
    cost=[[price[z]+int(z in K)-int(b<2)-C[b][z]for z in Z]for b in range(8)]
    L=[[F(dot(ELL,W[flip(z)if b else z]),9)for z in Z]for b in range(2)]
    L.extend([[(6-s)/2 for s in row]for row in C[2:]])
    return cost,L

def main():
    gaps={};relative={};ratios={};tight=Counter();tags=Counter();cases=0;total=0;axes_hist=Counter()
    global_bound=F(729,50)
    for R in covers(set(Z)-set(K)):
        V=[freedom(t)[1]for t in R]
        F5=[freedom(t)[2]for t in R]
        L,d=integerize(mm(inv(mm(V,tr(V))),V))  # V is the transpose of manuscript V
        assert mm(L,tr(V))==[[d*int(i==j)for j in range(6)] for i in range(6)]
        cost,ell=weights(R)
        cases+=1
        for b,t in enumerate(T+R):
            r,s,n=residual35(t)
            Z4=residual4(K if b<2 else t)
            alpha=mm(r,tr(L))   # integer numerators with scale n*d
            scale=(n*d)**2
            Foff=mm(alpha,F5)
            E=[[w*d-x for w,x in zip(sr,fr)]for sr,fr in zip(s,Foff)] # actual denominator sqrt(8)*n*d
            def DD(i,j):
                h=d*d*dot(r[i],r[j])+4*dot(alpha[i],alpha[j])
                if b>=2:
                    h-=d*(alpha[i][b-2]*dot(r[j],V[b-2])+alpha[j][b-2]*dot(r[i],V[b-2]))
                return h
            if b<2:
                h=DD(b,b)
                ratio=F(dot(E[b],E[b]),8*h)
                assert 0<=ratio<1
                ratios[b]=max(ratios.get(b,0),ratio)
            for z in Z:
                total+=1
                if b<2:
                    mixed=DD(b,z)
                    err=[x*h-y*mixed for x,y in zip(E[z],E[b])]
                    fifth=F(dot(err,err),8*scale*h*h)/(1-ratio)
                else:
                    fifth=F(dot(E[z],E[z]),8*scale)
                full=F(DD(z,z),scale)+Z4[z]+fifth
                w=ell[b][z]; u=cost[b][z]
                assert 0<=w<=2*u
                lim=global_bound*w*(2*u-w)
                assert full>=0 and full<=lim,(cases,b,z,w,u,full,lim)
                if z in t:
                    assert w==u==full==0
                    continue
                assert u>0 and w>0
                group='square' if b>=2 else 'inside' if z in K else 'outside'
                if full==lim:
                    tight[b,z]+=1
                    assert b<2 and z==b and w==u==F(40,9)
                    assert F(DD(z,z),scale)==288 and Z4[z]==0
                    assert F(dot(E[z],E[z]),8*scale)==64
                    tags[cases]+=1
                    assert all((q[0]^k) not in q for q in R for k in (2,4 if b==0 else 8))
                else:
                    ratio_gap=(lim-full)/(global_bound*w*w)
                    assert ratio_gap>=F(1,500)
                    relative[group]=min(relative.get(group,ratio_gap),ratio_gap)
                    gaps[group]=min(gaps.get(group,lim-full),lim-full)
        axes=tuple(k for k in (1,2,4,8,16,31) if all((t[0]^k) not in t for t in R))
        axes_hist[axes]+=1
        assert tags.get(cases,0)==int(axes in ((2,4),(2,8)))
    assert cases==84 and total==21504
    print('completions',cases,'block-point tests',total)
    print('max contraction norms squared',*(ratios[i]for i in [0,1]))
    print('minimal positive gaps',*(f'{k}={gaps[k]}'for k in sorted(gaps)))
    print('minimal relative margins',*(f'{k}={relative[k]}'for k in sorted(relative)))
    print('nontrivial tight cases',sorted(tight.items()),'tilings',len(tags))
    print("common binary directions",sorted(axes_hist.items()))
    assert tight=={(0,0):10,(1,1):10} and len(tags)==20
    print('PASS')
if __name__=='__main__':main()
