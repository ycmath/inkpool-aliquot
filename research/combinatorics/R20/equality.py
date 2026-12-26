"""Equality, rotation and coverage checks. Python 3.10+, exact arithmetic."""
from itertools import combinations
from math import comb, factorial
from pathlib import Path
from fractions import Fraction as F
from gate import covers, P, S, Z, rank
from transfer import K as I, Y, W, BASE, flip, dot, tr, mm, pick
from lower import K, swap

s=K(5,-3)/14
a=F(1,10)
def vec(X):
    return [sum(X[32*b+z]*v[z]for z in Z)for b in range(8)for v in tr(BASE[2])]
def plan(T,j=None):
    return [int(z in t)*(1 if j is None else (-1)**(z.bit_count()+((z>>(j-1))&1)))
            for t in T for z in Z]
def resp(X,A):
    assert all(abs(u)<=v for u,v in zip(A,X))
    assert all(sum(X[32*b:32*b+32])==4 for b in range(8))
    assert all(sum(X[z::32])==1 for z in Z)
    R=[A[i:i+32]for i in range(0,256,32)]
    assert all(not any(q)for q in mm(R,Y))
    T=mm(R,BASE[3])
    assert all(sum(h)==0 for h in tr(T))
    return sum(T,[])
def gram(V):
    return mm(V,tr(V))
def verify(R):
    for tile in P+S+R:
        table=[sum(dot(BASE[2][z],BASE[2][t])for t in tile) for z in Z]
        assert min(table[z] for z in tile)>max(table[z] for z in Z if z not in tile)
    D=((0,1,6,7),(2,3,10,11))+R
    L=P+R;T=S+R
    B=swap(L,6,0)
    N=swap(T,7,9)
    Q=swap(N,6,8)
    assert L==swap(D,0,3) and T==swap(L,6,11)
    d,l,b,t,n,q=map(plan,(D,L,B,T,N,Q))
    G=gram(list(map(vec,(d,l,b,t,n,q))))
    assert G==[[736,704,704,656,616,592],[704,736,704,704,656,640],
               [704,704,736,704,664,624],[656,704,704,744,708,672],
               [616,656,664,708,744,720],[592,640,624,672,720,768]]
    d2,d3,q3=plan(D,2),plan(D,3),plan(Q,3)
    h=[(x+y)//2 for x,y in zip(d2,d3)]
    A=[resp(d,d2),resp(d,d3),resp(d,h),resp(q,q3)]
    assert gram(A)==[[16*y for y in row]for row in
        [[34,2,18,-3],[2,34,18,23],[18,18,18,10],[-3,23,10,32]]]
    # 8 times the contribution from the constant component to the energy
    Y5=[sum(row)for row in tr(mm([h[i:i+32]for i in range(0,256,32)],BASE[5]))]
    assert F(dot(Y5,Y5),128)==4
    assert sum(abs(j)for j in h)==16
    assert h[0]==1 and not any(h[32:64])
    for j in range(256):
        if h[j]:
            if j<32:
                assert (b[j]+l[j])>=1
                assert (d[j]+l[j])>=1
            else:assert t[j]==b[j]==l[j]==d[j]==1
        if d2[j]:assert d[j]
    # Rigidity of signed orientations with only new exceptional atom 0.
    T0=sorted(set(P[0]+S[0]+(0,)))
    T1=sorted(set(P[1]+S[1]))
    assert (rank(pick(Y,T0)),rank(pick(Y,T1)))==(5,5)
    assert (rank(pick(W,T0)),rank(pick(W,T1)))==(6,5)
    assert all(rank(pick(W,t))==4 and rank(pick(Y,t))==3 for t in R)
    # Vector difference g-g*=s ((B-L)-4/9(S-L))
    Lg,Bg,Tg=map(vec,(l,b,t))
    r=[F(x-y,4)for x,y in zip(Bg,Lg)]
    v=[F(x-y,4)for x,y in zip(Tg,Lg)]
    assert dot(r,v)==2 and dot(v,v)==F(9,2)
    perp=[x-F(4,9)*y for x,y in zip(r,v)]
    assert dot(perp,perp)==F(28,9)
    assert s*s*F(28,9)<F(1,100)
    # At this perturbed point, after a price adjustment between the two
    # special rows, the only ties are 6 and 11 between them.
    Gx=[K(F(5*x+4*y,36))+s*u for x,y,u in zip(Lg,Tg,perp)]
    C=[[dot(Gx[15*i:15*i+15],w) for w in BASE[2]]for i in range(8)]
    delta=C[0][6]-C[1][6]
    C[0]=[v-delta for v in C[0]]
    for z in Z:
        expected={j for j in range(8) if z in L[j] or z in T[j]}
        m=max(row[z]for row in C)
        assert {j for j in range(8) if C[j][z]==m}==expected
def main():
    assert 4*s<1 and K(0,1)*s<a
    assert F(3,2)+10*a-14*a*a<3 and 2+4*a-4*a*a<3
    assert K(9,0)*s*s/4==K(387,-270)/784
    Rs=list(covers(set(Z)-set(I)))
    active=lambda R,k:all((t[0]^k)not in t for t in R)
    A=[R for R in Rs if active(R,2)and active(R,4)]
    B=[R for R in Rs if active(R,2)and active(R,8)]
    assert len(A)==len(B)==10 and set(A).isdisjoint(B)
    transform=lambda t:tuple(sorted(map(flip,t)))
    assert list(map(transform,P))==list(P[::-1])
    assert list(map(transform,S))==list(S[::-1])
    assert {tuple(sorted(map(transform,R))) for R in A}==set(B)
    for R in A: verify(R)
    print('normalized completions',len(Rs),'tight',len(A),'+',len(B))
    print('10 routes with the same Gram matrices and 10 reflected routes verified')
    rows=[[int(v)for v in line.split()] for line in Path(__file__).with_name('words.txt').read_text().splitlines()]
    for t in rows:
        X=[(1,)+tuple(1-2*((v>>j)&1)for j in range(15))for v in t]
        assert gram(X)==[[16*int(i==j)for j in range(16)]for i in range(16)]
    # Enumerate all balanced orientations in block zero. For any block the
    # transfer is an isometry, so the uniform pointwise bound 4 also follows.
    count=0
    for inds in combinations(range(16),8):
        signs=[1 if i in inds else -1 for i in range(16)]
        v=[sum(k*(-1)**(z>>j&1)for z,k in zip(rows[0],signs)) for j in range(15)]
        assert sum(signs)==0 and dot(v,v)==16**2
        side=1 if v[1]>=0 else -1
        eta=[side*(-1)**((z>>1)&1)for z in rows[0]]
        assert dot(eta, signs)>=0 and dot(eta,[(-1)**(z&1)for z in rows[0]])==0
        count+=1
    assert count==comb(16,8)==12870
    print('balanced directions at a single folded gate',count)
    print('labelled laws at separating level',5760*20*factorial(8)*count)
    print('PASS')
if __name__=='__main__':main()
