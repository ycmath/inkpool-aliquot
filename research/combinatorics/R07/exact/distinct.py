"""Integer saturated matching counts for distinct cuts with private switches."""
from math import factorial as fac,comb
from collections import Counter
from functools import cache
from itertools import product,combinations
import json
assert __debug__
def C(n,k):return comb(n,k) if 0<=k<=n else 0

@cache
def end_count(b,q,p):
    if not 0<=p<=q<=b:return 0
    return C(q,p)*fac(b-p)*sum((-1)**i*C(q-p,i)*fac(b-i) for i in range(q-p+1))

@cache
def exterior(a,b,u,v,w,z,na,nc):
    # ++,+-,-+,--. na of w are flipped for individual A rows, nc of v for C.
    assert u+v+w+z==2*(a+b) and 0<=na<=min(a,w) and 0<=nc<=min(b,v)
    out=0
    for p in range(na+1):
        for i in range(p+1):
            f,g=a-i,a-p+i
            pref=(-1)**(p-i)*C(na,p)*C(p,i)*fac(f)*fac(g)
            for x in range(f+1):
                for y in range(g+1):
                    jumps=b-u-w+p+x+y
                    base=pref*C(u,x)*C(w-p,y)*C(z,g-y)
                    if base:
                        for L in range(f-x+1):
                            out+=base*C(nc,L)*C(v-nc,f-x-L)*end_count(b,nc-L,jumps)
    assert out>=0
    return out
def plain(tbl,a,A,b,D):
    u,v,w,z=tbl
    assert sum(tbl)==a+A+b+D
    ans=0
    for k in range(max(0,a-v),min(u,a)+1):
        l=u+w-b-k
        ans+=C(u,k)*C(w,l)*C(v,a-k)*C(z,A-l)
    return ans*fac(a)*fac(A)*fac(b)*fac(D)
def both(a,b,u,v,w,z,na,nc):
    ans=0
    for p in range(na+1):
        for q in range(nc+1):
            table=u,v-q,w-p,z
            for i in range(p+1):
                for j in range(q+1):
                    mult=(-1)**(p+q-i-j)*C(na,p)*C(nc,q)*C(p,i)*C(q,j)
                    ans+=mult*plain(table,a-i,a-p+i,b-j,b-q+j)
    return ans

def create(m):
    a,b=6,m-9
    assert m%2==1 and m>=23
    y=[]
    for core in product((1,-1),repeat=3):
        for t in (1,-1):
            y.append((core,(t,)*a,(1,)*b,0 if t==1 else 2,t*core[0]*core[1]*core[2]))
    # Types 0=++, 1=+- private C, 2=-+, 3=--, 4=-+ private A.
    for t,count in [(1,b),(4,a),(2,m-17-a),(3,10)]:
        assert count%2==0
        for j in range(count):
            x=(1-2*(j%2),)*3
            A=tuple(1 if t==1 or (t==4 and i==j) else -1 for i in range(a))
            B=tuple(1 if t in (2,4) or (t==1 and i==j) else -1 for i in range(b))
            y.append((x,A,B,t,0))
    assert len(y)==2*m
    return y
def check_structure(colors,m):
    words=[c[0]+c[1]+c[2] for c in colors]
    sizes=[]
    for step in [-1,0,1]:
        table=[w for w,c in zip(words,colors) for _ in range(1+step*c[-1])]
        sizes.append(len(set(table)))
        rows=list(zip(*table))
        assert len(rows)==m and all(sum(row)==0 for row in rows)
        assert len({min(row,tuple(-x for x in row)) for row in rows})==m
    terms=[(x,c[-1]) for x,c in zip(words,colors) if c[-1]]
    assert len(terms)==len(set(x for x,_ in terms))==16
    for J in combinations(range(m),3):
        totals=Counter()
        for word,sign in terms: totals[tuple(word[j] for j in J)]+=sign
        assert all(t==0 for t in totals.values())
    support=set(words)
    # A coordinate 4-face must include all one-bit neighbors and their mixtures.
    def flip(w,J): return tuple(-t if i in J else t for i,t in enumerate(w))
    for w in support:
        neighbors=[i for i in range(m) if flip(w,[i]) in support]
        for J in combinations(neighbors,4):
            assert any(flip(w,U) not in support for j in (2,3,4) for U in combinations(J,j))
    return sizes

def direct(colors,m,step):
    # Fill all six singleton slots before the exterior. No curvature formula.
    dp={(0,(0,)*5):1}
    totals=[0]*5
    for core,A,B,t,flag in colors:
        for _ in range(1+step*flag):
            totals[t]+=1
            mask=sum(1<<(2*i+(e<0)) for i,e in enumerate(core))
            nxt=dp.copy()
            for (used,counts),size in dp.items():
                free=mask&~used
                if free:
                    new=counts[:t]+(counts[t]+1,)+counts[t+1:]
                    while free:
                        bit=free&-free
                        key=used|bit,new
                        nxt[key]=nxt.get(key,0)+size
                        free-=bit
            dp=nxt
    ans=0
    for (used,counts),size in dp.items():
        if used!=63: continue
        u,v,w,z,p=[x-y for x,y in zip(totals,counts)]
        ans+=size*exterior(6,m-9,u,v,w+p,z,p,v)
    return ans

def run(m):
    y=create(m)
    size=check_structure(y,m)
    a,b=6,m-9
    full=[direct(y,m,s) for s in [-1,0,1]]
    assert full[0]==full[2]
    W=[]
    for h in (-3,0,3):
        spec=a,b,5+h,m-9,m-12-h,10,a,b
        w=exterior(*spec)
        assert w==both(*spec)
        W.append(w)
    D=W[0]+W[2]-2*W[1]
    assert full[0]+full[2]-2*full[1]==-32*D
    assert D and (D>0)==(m>=47)
    return dict(m=m,n=2*m,support=size,triple_checks=C(m,3),full=full,exterior=W,
        outside_second=D,endpoint_minus_center=full[0]-full[1])

def small():
    total=0
    for a in range(1,4):
        for b in range(1,4):
            n=2*(a+b)
            for u in range(n+1):
                for v in range(n-u+1):
                    for w in range(n-u-v+1):
                        z=n-u-v-w
                        for na in range(min(a,w)+1):
                            for nc in range(min(b,v)+1):
                                spec=a,b,u,v,w,z,na,nc
                                assert exterior(*spec)==both(*spec)
                                total+=1
    return total
if __name__=='__main__':
    print(json.dumps(dict(small_cases=small(),cases=[run(m) for m in [23,45,47,49]]),indent=2))
