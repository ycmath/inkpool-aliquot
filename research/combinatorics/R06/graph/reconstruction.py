"""Direct endpoint counts and checks for RECONSTRUCTION.md. No sampling."""
from collections import Counter
from itertools import permutations,product
from functools import cache
from math import perm,prod
from fractions import Fraction as Q
import json
assert __debug__

def build(t,L):
    V=[(4,[]) for _ in range(t)]+[(2,[]) for _ in range(t)]
    E=[]
    def edge(i,j,a,b):
        V[i][1].append((len(E),a,0)); V[j][1].append((len(E),b,1))
        E.append((i,j))
    for i in range(t):
        edge(i,i+t,2,1); edge(i,i+t,3,1)
    for i in range(t-1):
        left=i
        for _ in range(L-1):
            V.append((2,[]));edge(left,len(V)-1,1,1);left=len(V)-1
        edge(left,i+1,1,1)
    return len(E),V
@cache
def hist(n,T):
    return Counter(sum((((a&x).bit_count()&1)<<i) for i,(a,x) in enumerate(zip(T,P)))
                   for P in permutations(range(n),len(T)))
def subsets(S):
    x=S
    while True:
        yield x
        if not x:return
        x=(x-1)&S
def direct(V,J,g,ref=False):
    # Independent endpoint counts from the signs of individual color assignments.
    parts=[];den=Q(1,1<<J.bit_count())
    for n,S in V:
        P=[(i,a,b) for i,a,b in S if J>>i&1]
        if not P:continue
        den*=perm(n,len(P));H=hist(n,tuple(1 if ref else a for i,a,b in P))
        mask=sum(1<<i for i,a,b in P);u={}
        for x in subsets(mask):
            word=sum((((x>>i)&1)^b*(1^((g>>i)&1)))<<j for j,(i,a,b) in enumerate(P))
            u[x]=H[word]
        parts.append((mask,u))
    return sum(prod(d[x&m] for m,d in parts) for x in subsets(J)),den

def coeff(s,V):
    ans={}
    for x in range(1<<s):
        p=z=h=0
        for n,R in V:
            T=[a for i,a,b in R if x>>i&1]
            q=0
            for a in T:q^=a
            if q:break
            p+=len(T)==3;z+=len(T)==4 and len(set(T))==2
            h+=n==4 and len(T)>0 and not(len(T)==4 and len(set(T))==1)
        else:
            assert p%2==0
            ans[x]=Q((-1)**(p//2+z),3**h)
    return ans
def sign(g,x):return (-1)**((g&x).bit_count())
def size(sig):
    a=b=1
    for s in sig:
        if s==1:b+=a
        else:a+=b
    return a+b
def fib(k):
    a,b=0,1
    for j in range(k):a,b=b,a+b
    return a
def span(words):
    U={0}
    for x in words:U|={x^y for y in U}
    return U
def check(t,L,mode):
    s,V=build(t,L);J=(1<<s)-1;C=coeff(s,V)
    assert len(C)==1<<(t-1)
    assert min(x.bit_count() for x in C if x)==L+4
    assert span(x for x in C if x.bit_count()==L+4)==set(C)
    N,scale=direct(V,J,0,True)
    assert N==2*8**t
    tested=0;values=[]
    for sig in product((1,-1),repeat=t):
        g=sum(int(v<0)<<(2*i+1) for i,v in enumerate(sig))
        F,d=direct(V,J,g);values.append(F)
        assert F==4**t*size(sig)==sum(d*y*sign(g,x) for x,y in C.items())
        if mode:
            for j in range(J):
                f,c=direct(V,j,g)
                assert f==sum(c*y*sign(g,x) for x,y in C.items() if not x&~j)
                tested+=1
    assert min(values)==4**t*(t+2) and max(values)==4**t*fib(t+3)
    return dict(t=t,L=L,s=s,k=L+4,proper_subprofile_cases=tested,N=N,signs=len(values),
                smallest=min(values),largest=max(values),kernel_size=len(C))
def prediction(t,L):
    s,V=build(t,L);C=coeff(s,V)
    values={g:sum(y*sign(g,x) for x,y in C.items()) for g in range(1<<s)}
    seen=set();arr={}
    for k in range(s+1):
        key=tuple(sorted(span(x for x in C if x.bit_count()<=k)))
        if key in seen:continue
        seen.add(key)
        groups={}
        for g,y in values.items():
            groups.setdefault(tuple(sign(g,x) for x in key),[]).append(y)
        err=0
        for code,vs in groups.items():
            m=sum(vs)/len(vs)
            assert m==sum(C[x]*v for x,v in zip(key,code))
            err+=sum((q-m)**2 for q in vs)
        assert err/len(values)==sum(a*a for x,a in C.items() if x not in key)
        arr[k]=str(err/len(values))
    return arr
def extrema():
    n=flips=0
    for t in range(2,16):
        D={w:size(w) for w in product((1,-1),repeat=t)}
        assert min(D.values())==t+2 and max(D.values())==fib(t+3)
        for w in D:
            n+=1
            for i in range(1,t):
                alt=w[:i]+tuple(-x for x in w[i:])
                assert (D[alt]>D[w])==(w[i]==w[i-1])
                flips+=1
    return dict(words=n,suffix_flips=flips)
if __name__=='__main__':
    ans=dict(chains=[check(t,L,mode) for t,L,mode in [
        (2,1,1),(2,2,1),(2,3,1),(2,4,1),(2,5,1),
        (3,1,1),(3,2,1),(4,1,0),(5,1,0)]],
        extrema=extrema(),normalized_mse_t3_L1=prediction(3,1),
        long_examples=[dict(t=t,F_min=4**t*(t+2),F_max=4**t*fib(t+3),N=2*8**t,
                            ratio=str(Q(fib(t+3),t+2))) for t in (8,16,32,64)])
    print(json.dumps(ans,indent=2))

