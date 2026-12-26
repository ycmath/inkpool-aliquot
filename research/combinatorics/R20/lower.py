"""Exact lower bound in the R19 model using two common axes.
No external modules. The old X table is used via the moment identities of R19.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod
if not __debug__:
    raise RuntimeError("Do not disable assertions")


class K:
    """a+b sqrt(2). Rational arithmetic including order comparisons."""
    def __init__(self, a=0,b=0):
        if isinstance(a,K):
            self.a,self.b=a.a,a.b
        else:
            self.a,self.b=F(a),F(b)

    def __repr__(self):
        return str(self.a) if not self.b else '(%s + (%s)*sqrt(2))'%(self.a,self.b)

    def __add__(self,z):
        z=K(z)
        return K(self.a+z.a,self.b+z.b)
    __radd__=__add__

    def __neg__(self):
        return K(-self.a,-self.b)
    def __sub__(self,z):
        return self+(-K(z))
    def __rsub__(self,z):
        return K(z)+(-self)
    def __mul__(self,z):
        z=K(z)
        return K(self.a*z.a+2*self.b*z.b,self.b*z.a+self.a*z.b)
    __rmul__=__mul__
    def __truediv__(self,z):
        z=K(z)
        n=z.a*z.a-2*z.b*z.b
        if not n: raise ZeroDivisionError
        return self*K(z.a/n,-z.b/n)
    def __eq__(self,z):
        z=K(z)
        return self.a==z.a and self.b==z.b
    def __lt__(self,z):
        d=self-z
        if d.a>=0 and d.b>=0:return False
        if d.a<=0 and d.b<=0:return True
        return (d.a>0)==(d.a*d.a<2*d.b*d.b)
    def __le__(self,z):return self==z or self<z
    def __gt__(self,z):return K(z)<self
    def __ge__(self,z):return K(z)<=self

D=((0,1,6,7),(2,3,10,11),(4,12,19,27),(5,13,18,26),
   (8,9,22,23),(14,15,30,31),(16,17,24,25),(20,21,28,29))
def swap(P,a,b):
    assert not any(a in t and b in t for t in P)
    return tuple(tuple(sorted(b if z==a else a if z==b else z for z in t)) for t in P)
L=swap(D,0,3)
B=swap(L,6,0)
T=swap(L,6,11)
Z=swap(T,7,9)
Q=swap(Z,6,8)


def flat(P,axis=None):
    return tuple(K((z in t)*(1 if axis is None else (-1)**(z.bit_count()+((z>>(axis-1))&1))))
                 for t in P for z in range(32))
def mix(x,y,a):
    return tuple(u+(v-u)*a for u,v in zip(x,y))
def norm2(x):
    return sum(z*z for z in x)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def mon(k):
    return [tuple((-1)**((z&sum(1<<j for j in I)).bit_count()) for z in range(32))
            for I in combinations(range(6),k)]
def obs(x,a):
    assert len(x)==len(a)==256
    assert all(-u<=w<=u for u,w in zip(x,a))
    assert all(sum(x[i::32])==1 for i in range(32))
    g=[];v=[]
    for i in range(8):
        r=x[32*i:32*i+32]
        q=a[32*i:32*i+32]
        assert sum(r)==4
        assert all(dot(q,y)==0 for y in mon(1))
        g.extend(dot(r,y)/4 for y in mon(2))
        v.extend(dot(q,y)/4 for y in mon(3))
    assert all(sum(v[i::20])==0 for i in range(20))
    return tuple(g),tuple(v)


def extremum(c,d,k,upper):
    # (1-u)c+ud+ku(1-u), k>=0 for upper and k<=0 for lower.
    if k==0:return (0,c) if (c>d)==upper else (1,d)
    u=(d-c+k)/(2*k)
    u=max(K(0),min(K(1),u))
    return u,c+(d-c)*u+k*u*(1-u)

def main():
    s=K(5,-3)/14
    bound=9*s*s/4
    assert F(1,20)<s<F(1,18) and 28*s*s-20*s+1==0
    d,l,b,t,z,q=map(flat,(D,L,B,T,Z,Q))
    d2,d3,q3=flat(D,2),flat(D,3),flat(Q,3)
    a=mix(d2,d3,F(1,2))
    assert [i+1 for i in range(8)if norm2(a[i*32:i*32+32])!=0]==[1,5,6,7]
    R=[obs(d,d2)[1],obs(d,d3)[1],obs(d,a)[1],obs(q,q3)[1]]
    gram=[[dot(i,j) for j in R]for i in R]
    assert gram==[[34,2,18,-3],[2,34,18,23],[18,18,18,10],[-3,23,10,32]]
    print("8 times response Gram",gram)
    def times(h,u):return tuple(h*i for i in u)
    path=[
        (q,q3),
        (mix(z,q,F(1,10)),times(F(1,10),q3)),
        (mix(t,q,F(1,10)),times(F(1,10),q3)),
        (mix(t,mix(l,b,F(1,2)),2*s),times(s,a)),
        (mix(l,b,s),times(s,a)),
        (mix(l,d,s),times(s,d2)),
        (d,d2)]
    data=[obs(x,m)for x,m in path]
    peak=[];floor=[]
    for i,((g,u),(h,v)) in enumerate(zip(data,data[1:]),1):
        a,c=extremum(48-norm2(g),48-norm2(h),norm2([x-y for x,y in zip(g,h)]),True)
        b,f=extremum(norm2(u)/8,norm2(v)/8,-norm2([x-y for x,y in zip(u,v)])/8,False)
        print("edge",i,"argmax C",a,"max C",c,"argmin H",b,"min H",f)
        assert c<=3 and f>=bound
        peak.append(c);floor.append(f)
    assert peak==[2,F(473,160),F(459,200),3,2+4*s-3*s*s,3]
    assert min(floor)==bound
    assert norm2(data[0][0])==48 and norm2(data[0][1])==32
    assert norm2(data[-1][0])==46 and norm2(data[-1][1])==34
    assert F(2999,1000)*F(17,7744)<bound<3*F(17,7744)
    print("F_star lower",bound)
    print("PASS")
if __name__=="__main__":main()
