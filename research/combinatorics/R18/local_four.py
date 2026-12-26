"""Exact chamber certificate for the sharp one-block T4 norm. Pure Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations

EDGES = list(combinations(range(4),2))
CUTS = [{0},{1},{2},{0,1},{0,2}]
D = [tuple(2*int((i in t) != (j in t)) for t in CUTS) for i,j in EDGES]
W = [3,3,3,4,4]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def det(a):
    if len(a)==1:
        return a[0][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]]) for j,x in enumerate(a[0]) if x)

def get_vertices():
    faces=[tuple(int(i==j) for i in range(5))for j in range(5)]
    faces += [tuple(x-y for x,y in zip(e,f)) for e,f in combinations(D,2)]
    vertices=set()
    for sub in combinations(faces,4):
        q=[(-1)**j*det([r[:j]+r[j+1:] for r in sub]) for j in range(5)]
        n=dot(q,W)
        if n and all(s*n>=0 for s in q):
            vertices.add(tuple(F(3*s,n)for s in q))
    return sorted(vertices)

def check():
    K=F(1,3)
    allv=get_vertices()
    ca=[];cb=[];mc=[]
    for x in allv:
        d=[dot(z,x) for z in D]
        assert sum(d)==6 and min(x)>=0 and dot(W,x)==3
        mi=[min(k for k,e in zip(d, EDGES) if i not in e) for i in range(4)]
        s=dot(d,d)
        a0=s+2*dot(mi,mi)
        a=14*(1-K)**2+(12+4*sum(mi))*K*(1-K)+K*K*a0
        b=6*(1-K*K)+K*K*s+8*(1-K)**2+16*K*(1-K)*sum(x[:3])+32*K*K*dot(x[:3],x[:3])
        ca.append(a0)
        cb.append((a+b)/2)
        mc.append(a+(1-K)**2)
    print("vertices",len(allv))
    print("max A(1)",max(ca))
    print("max (A+B)/2 at k=1/3, t=0",max(cb))
    print("max A(1/3) allowing all t",max(mc))
    assert max(max(ca),max(cb),max(mc))<14
    print('local sharp',F(14,36),'leading upper',F(14,144))

if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    check()

def robust():
    eps=F(1,250)
    k=F(1,125)
    t=F(4,125)
    assert F(34,147)>eps
    assert F(14,27)*k>=eps and 4*t*t>=eps
    assert 14-eps-13*(1+k)**2-4*t>F(4,5)**2
    assert 4*t<F(9,25)**2
    assert 9*(k+t)==F(3,5)**2
    assert (F(4,5)-F(9,25))**2>F(2,25)
    assert (2*F(4,5)-2*F(3,5))**2/2==F(2,25)
    bad=F(9,25)
    assert (1-bad)*(F(3,7)-bad)/25>eps*bad
    assert (14-eps*bad)/144==F(7,72)-F(1,100000)
    print("global upper",(14-eps*bad)/144)

if __name__=="__main__":robust()

def equality_example():
    from itertools import product
    def prod(z,Q):
        v=1
        for i in Q:v*=z[i]
        return v
    for r in (F(1,3),F(1,12),F(1,100)):
        fourth=list(combinations(range(6),4))
        H=[]
        for h,k in product((1,-1),repeat=2):
            law={tuple(1-2*(j==i) for j in range(4))+(h,k):r/4 for i in range(4)}
            for u,v in product((1,-1),repeat=2):
                law[(1,1,1,1,u,v)]=(1-r-r*h*u/2-r*k*v/2-r*h*k*u*v)/4
            assert min(law.values())>=0 and sum(law.values())==1
            def avg(Q):return sum(p*prod(z,Q)for z,p in law.items())
            for i,j in combinations(range(6),2):
                assert avg((i,j))==(1-r if j<4 else 0)
            H.append([avg(q)for q in fourth])
        assert sum(sum(x*x for x in q)/4-(sum(q)/4)**2 for q in zip(*H))==14*r*r
        print("equality r",r,"L",14)
if __name__=="__main__":equality_example()
