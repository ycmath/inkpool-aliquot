"""Exact seven-coordinate certificate. Python >=3.10, no seed, stdout only."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt,prod
Q=1000*420*29*17*9*(1<<40)
assert __debug__, "Use plain python3 without -O"
assert Q%3000==0 and Q%17==0
def whole(v):
    assert v==int(v)
    return int(v)
def phi(c,l):
    J,E=whole(Q*c),whole(Q*l)
    assert (J+E)%2==0
    B=(J+E)//2
    T=Q-B
    assert 0<J<Q and abs(E)<Q and Q//2<=T<Q and 3*J+E<=2*Q
    @cache
    def lower(S):
        assert 0<=S<=3*Q
        if S<=T:return S*(J*(Q-S)-B*B)
        best=1000*Q**3
        for k in range(1,S//T+1):
            v=S*(k*Q-S)*(k*(Q-E)-S)//(k*k)
            best=min(best,v)
            # Interior light entry, larger derivative root only.
            A=2*Q-E+J*k
            D=A*A+3*(-B*B+J*(Q-2*S)-(Q-E)*Q)
            if D>=0:
                Z=(A+isqrt(D))//3
                X=S-k*Z
                if Z>=T-1 and 0<=X<=T+k:
                    v=X*(J*(Q-X)-B*B)+k*Z*(Q-Z)*(Q-Z-E)
                    best=min(best,v-200*k*Q**2)
        return best
    return lower
def params(n,fine=False):
    C=6 if n==9 else 12
    for i in (range(-50,1) if fine else range(-6,7)):
        l=F(i,200 if fine else 20)
        K=max((4-12*l)/2,4-12*l,(16-24*l)/3)if n==9 else max((F(1920,29)-48*l)/3,(45-48*l)/2,(64-96*l)/5,(64-96*l)/4)
        c=min((2-l)/3,K/(2*C))
        yield l,c,K,phi(c,l)
def six(n,L,tau):
    C=6 if n==9 else 12
    P=list(params(n,True))
    for j in range(L):
        def probe(l,c,K,fun):
            margin=min(sum(fun(8*(Q+sign*v*(Q//1000))//3) for sign in (-1,1)) for v in (j,j+1))
            return F(3*C*C,16*K)*(F(margin,Q**3)-(2-l)*F(32,9_000_000))
        result=max(probe(*p)for p in P)
        assert result>tau,(n,j,result)
    print(n,'six',L,'threshold',tau,flush=True)
def seven(n,L,tau,topo,cap=3000000):
    C=6 if n==9 else 12
    P=list(params(n))
    J=[1024*whole((2-l)*Q)for l,c,K,f in P]
    W=[int(2*tau*768*K*Q**3/(C*C))for l,c,K,f in P]
    X=[z+(topo*prod(z),)for z in product([-1,1],repeat=6)]
    points=[];scores=[]
    @cache
    def push(x):
        i=len(points)
        assert all(t%3==0 for t in x)
        S=[4*(Q+sum(a*b for a,b in zip(x,u)))//3 for u in X]
        V=[9*sum(map(f,S))for l,c,K,f in P]
        assert max(2*v-w for v,w in zip(V,W))>0
        points.append(x);scores.append(V)
        return i
    @cache
    def edge(i,j):
        d=sum((a-b)**2 for a,b in zip(points[i],points[j]))
        mask=sum(1<<h for h,(x,y,z,w) in enumerate(zip(scores[i],scores[j],J,W))if x+y-z*d>w)
        return d,mask
    l0=Q//1000*L;R=15*Q//17 if topo>0 else Q
    assert R>=7*l0 and all((R-7*l0)%k==0 for k in range(1,8))
    base=[push((l0,)*7)]+[push((l0,)*(7-k)+(l0+(R-7*l0)//k,)*k)for k in range(1,8)]
    pairs=[(i,j)for i in range(8)for j in range(i,8)]
    pending=[(base,0)]
    count=depth=0
    while pending:
        v,h=pending.pop()
        count+=1;depth=max(depth,h)
        assert count<=cap
        m=-1;D=-1
        for i,j in pairs:
            d,r=edge(v[i],v[j])
            m&=r
            if d>D:D,a,b=d,i,j
        if m:continue
        assert D>0
        x,y=points[v[a]],points[v[b]]
        assert all((p+q)%2==0 for p,q in zip(x,y))
        k=push(tuple((p+q)//2 for p,q in zip(x,y)))
        for i in (a,b):
            child=v.copy();child[i]=k;pending.append((child,h+1))
    print(n,'seven',topo,'t',tau,'nodes',count,'points',len(points),'depth',depth,'edges',edge.cache_info().currsize,flush=True)
if __name__=='__main__':
    for n,L,tau in [(9,41,F(3,20)),(10,46,F(3,20))]:
        six(n,L,tau)
        for topo in (1,-1):seven(n,L,tau,topo)
