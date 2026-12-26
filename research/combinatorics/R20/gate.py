"""Exact boundary certificate for F_*. Deterministic, standard Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product,permutations
from math import gcd,prod
if not __debug__:raise RuntimeError("Run with assertions enabled")
Z=range(32)
D=(0,1,6,7)
Q=(2,3,10,11)
P=((1,3,6,7),(0,2,10,11))
S=((1,3,7,11),(0,2,6,10))
AXES=(1,2,4,8,16,31)
def weight(x):
    return min(x.bit_count(),6-x.bit_count())
def exchange(A,B,x,y):
    return tuple(sorted(set(A)-{x}|{y})),tuple(sorted(set(B)-{y}|{x}))
def ip(x,y):return (15,5,-1,-3)[weight(x^y)]
@lru_cache(None)
def score(T):return tuple(sum(ip(z,x)for x in T)for z in Z)    # 4 <g_T,w_z>
@lru_cache(None)
def cost(T):return (96-sum(score(T)[x]for x in T))//4           # 4 (6-||g_T||^2)
def symmetries():
    for d in permutations(AXES):
        p=[]
        for x in Z:
            z=0
            for j in range(5):
                if x>>j&1:z^=d[j]
            p.append(z)
        for y in Z:
            yield tuple(z^y for z in p)
def image(T,p):return tuple(sorted(p[z]for z in T))
def ordered(U,V):return tuple(sorted((U,V)))
def neighbors(A,B):
    for x,y in product(A,B):
        U,V=exchange(A,B,x,y)
        b=2*weight(x^y)*(6-weight(x^y))
        d=cost(U)+cost(V)
        if (8+d)*2*b+b*b+(8-d)**2<=48*b and d<12:
            yield x,y,ordered(U,V)
def covers(left):
    if not left:
        yield ()
        return
    z=min(left)
    for a,b in combinations(AXES,2):
        t=tuple(sorted((z,z^a,z^b,z^a^b)))
        if set(t)<=left:
            for R in covers(left-set(t)):yield (t,)+R
def rank(rows):
    # Fraction-free integer elimination, with gcd reduction.
    basis={}
    for row in rows:
        w=list(row)
        for j in sorted(basis):
            if not w[j]:continue
            v=basis[j]
            w=[a*v[j]-b*w[j] for a,b in zip(w,v)]
            d=gcd(*w)
            if d:w=[a//d for a in w]
        if any(w):basis[next(k for k,v in enumerate(w)if v)]=w
    return len(basis)
def mon(k):
    return [tuple(prod((-1)**(z>>i&1)for i in t)for t in combinations(range(6),k))for z in Z]
Y=mon(1); W=[(1,)+r for r in mon(2)]; H=mon(3)
@lru_cache(None)
def v(T):
    u=[[H[z][j] for z in T]for j in range(20)]
    t=next(a for a in u if not any(sum(s*Y[z][i] for z,s in zip(T,a))for i in range(6)))
    return tuple(sum(t[i]*a[i]for i in range(4))for a in u)       # scaled by 4
@lru_cache(None)
def check_support(T,n):
    assert rank([W[z]for z in T])==len(T)
    assert rank([Y[z]for z in T])==n
def check_shift(F,i,j,x,y):
    U,V=exchange(F[i],F[j],x,y)
    F2=list(F)
    F2[i],F2[j]=U,V
    assert (cost(U),cost(V))==(0,4)
    for k,(t,u)in enumerate(zip(F,F2)):
        r=[score(t)[z]+score(u)[z]-16*(z==y) for z in Z]        # scaled by 8
        if k in (i,j):
            assert r[x]==r[y]==16
            assert min(r[z]for z in set(t)&set(u))>=40
            assert max(r[z]for z in set(Z)-set(t+u))<16
            check_support(tuple(sorted(set(t+u))),4)
        else:
            assert min(r[z]for z in t)>max(r[z]for z in set(Z)-set(t))
            check_support(t,4 if k<2 else 3)
    assert rank([v(t) for t in F[2:]]+[v(U)])==7
def main():
    sets=list(combinations(Z,4))
    assert all((96-sum(score(T)[x]for x in T))%4==0 for T in sets)
    assert {cost(T)for T in sets if cost(T)<12}=={0,3,4,7,8,11}
    assert cost(Q)==0 and cost(D)==8
    assert exchange(*P,3,0)==(D,Q)
    assert exchange(*P,6,11)==S
    assert [cost(z)for z in P+S]==[4,4,3,3]
    transforms=list(symmetries())
    squares=[t for t in sets if cost(t)==0]
    special={t for t in sets if cost(t)==8 and not (t[0]^t[1]^t[2]^t[3])}
    assert {image(D,p)for p in transforms}==special
    assert len(special)==480
    assert {image(Q,p)for p in transforms}==set(squares)
    around={ordered(image(P[0],p),image(P[1],p))for p in transforms}
    assert len(around)==5760
    # Every cost-preserving d=2 swap out of D into LL has this orbit.
    edge_count=0
    for q in squares:
        if set(q)&set(D):continue
        for x,y,t in neighbors(D,q):
            assert weight(x^y)==2 and [cost(u)for u in t]==[4,4]
            assert t in around
            edge_count+=1
    assert edge_count==24
    print('D types',len(special),'D to LL swaps, D fixed',edge_count,'LL unordered pairs',len(around))
    inner=Counter();enum=[]
    for x,y,pair in neighbors(*P):
        k=sorted(cost(t)for t in pair)
        if k==[0,8]:assert next(t for t in pair if cost(t)==8)in special
        elif k==[4,4]:assert pair in around
        else:
            assert k==[3,3] and (x,y)==(6,11) and pair==ordered(*S)
        inner[tuple(k)]+=1
        enum.append((x,y,k))
    assert inner=={(0,8):2,(4,4):2,(3,3):1}
    print('LL internal swaps, costs multiplied by 4',enum)
    for t,u in zip(P,S):
        check_support(tuple(sorted(set(t+u))),5)
    totals=Counter()
    for R in covers(set(Z)-set(P[0]+P[1])):
        F=P+R
        assert rank([v(t)for t in R])==6
        totals['covers']+=1
        for i in range(2):
            for j in range(2,8):
                for x,y in product(F[i],F[j]):
                    U,V=exchange(F[i],F[j],x,y)
                    d=4+cost(U)+cost(V)
                    if d>=12:continue
                    b=2*weight(x^y)*(6-weight(x^y))
                    if (8+d)*2*b+b*b+(8-d)**2>48*b:continue
                    assert b==16 and d==8 and (cost(U),cost(V))==(0,4)
                    assert ordered(V,F[1-i]) not in around
                    check_shift(F,i,j,x,y)
                    totals['shifts'+str(i)]+=1
    assert totals=={'covers':84,'shifts0':72,'shifts1':72}
    print('completions',totals['covers'],'shifts',totals['shifts0'],totals['shifts1'])
    print('All swap-to-square midpoints have exactly the specified exposed edge; rank 7, H=0.')
    print('PASS')
if __name__=='__main__':main()
