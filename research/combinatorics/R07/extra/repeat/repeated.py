"""Exact checks of the repeated-coordinate identities. No random sampling."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, perm, prod
from functools import lru_cache
import json

assert __debug__


@lru_cache(maxsize=1024)
def F(s, words):
    if len(words) < 2*s:
        return 0
    counts = [0]*(1<<(2*s))
    counts[0] = 1
    for w in words:
        slots = sum(1<<(2*i+((w>>i)&1)) for i in range(s))
        for mask in range(len(counts)-1, -1, -1):
            if not counts[mask]:
                continue
            rem = slots & ~mask
            while rem:
                bit = rem & -rem
                counts[mask|bit] += counts[mask]
                rem -= bit
    return counts[-1]


def scalar(s, words):
    return F(s,tuple(sorted(words)))


def check_top(r,d,v,ext,X):
    """Low rd bits are repeated latent bits. ext gives the exterior v-bit words."""
    q=len(ext).bit_length()-1
    assert 1<<q==len(ext)
    reps=[]
    for i in range(1<<r):
        reps.append(sum((((i>>j)&1)*((1<<d)-1))<<(d*j) for j in range(r)))
    E,O=[],[]
    for i,w in enumerate(reps):
        for j,u in enumerate(ext):
            (E,O)[(i.bit_count()+j.bit_count())%2].append(w+(u<<(r*d)))
    n=2*d
    values=[scalar(r*d+v,list(X)+a*E+(n-a)*O) for a in range(n+1)]
    actual=sum((-1)**a*comb(n,a)*z for a,z in enumerate(values))
    terms=[]
    for els in combinations_with_replacement(range(len(ext)),n):
        mult=Counter(els)
        total=factorial(n)//prod(factorial(z) for z in mult.values())
        sign=(-1)**sum(z.bit_count() for z in els)
        smaller=[w>>(r*d) for w in X]
        for j,u in enumerate(ext):
            smaller.extend([u]*(n*(1<<(r-1))-r*mult[j]))
        terms.append(sign*total*scalar(v,smaller))
    pred=sum(terms)*(-1)**(r*d)*factorial(n)**r*factorial(r-1)**n
    assert actual==pred
    return dict(r=r,d=d,v=v,ext=ext,X=X,counts=values,difference=actual,
                signed_exterior=sum(terms))


def balance(s,X):
    return all(2*sum((w>>i)&1 for w in X)==len(X) for i in range(s))


def fold(r,l,X):
    B=2**(r+1)-2*r
    b=B//2
    n=len(X)+B
    assert n>=2*l and balance(l,X)
    def count(i):
        return scalar(l,list(X)+[0]*i+[(1<<l)-1]*(B-i))
    outer,center,right=[count(i) for i in (b-r,b,b+r)]
    S=outer+right-2*center
    G=[B+sum(1-2*(((w>>i)^(w>>j))&1) for w in X) for i in range(l) for j in range(i)]
    g=sum(G)
    if l==2:
        f=-2*((n-2)*(n-3)+n-2*r*r-4+2*g)
    else:
        J=sum(x*x for x in G)
        W4=3*n*n-18*n+4*(n-6)*g+4*g*g-2*J
        f=-3*perm(n-2,4)+2*perm(n-4,2)*(6*r*r+12-3*n-2*g)
        f+=-W4+4*(r*r+2)*(3*n+4*g)-8*(2*r**4+20*r*r+23)
        assert 2*J<=2*n*n+(g-n)**2
        y=g+n-4*B
        if r==2:
            x=n-6
            bound=-3*x**4-32*x**3-4*x*x*y-112*x*x-12*x*y-160*x-3*y*y+16*y-80
        elif r==3:
            x=n-10
            bound=-3*x**4-80*x**3-4*x*x*y-820*x*x-44*x*y-3776*x-3*y*y-160*y-6400
        else:
            y=g+n
            bound=-3*n**4+52*n**3-280*n*n+272*n-64+(-4*n*n+52*n-24)*y-3*y*y
        assert f<=bound<0
    assert (4**l)*S==8*r*r*f and S<0
    return dict(r=r,copies=l,X=X,outer=[outer,right],center=center,S=S,f=f)


def symmetric_check(ext,Y,s):
    """ext contains two opposite-on-clones words. Background closed under their exchange."""
    u,v=ext
    assert sorted(w^u^v for w in Y)==sorted(Y)
    out=[]
    for B in [4,6,10]:
        seq=[scalar(s,list(Y)+i*[u]+(B-i)*[v]) for i in range(B+1)]
        assert seq==seq[::-1] and all(y*y>=x*z for x,y,z in zip(seq,seq[1:],seq[2:]))
        out.append(seq)
    return dict(ext=ext,background=Y,rows=s,seq=out)


def main():
    cases=[
        (3,1,0,[0],[]),(2,2,0,[0],[]),(2,3,0,[0],[]),(3,2,0,[0],[]),
        (2,2,1,[0],[16]*3+[0]*3),(1,2,2,[0,3],[2,5,10,15]),
        (2,2,2,[0,3],[0,52,19,40]),(1,2,3,[0,1,6,6],[7,11,29,19]),
        (2,1,3,[0,2,5,7],[0,19,13,26]),(3,1,2,[0,3],[1,3,19,25]),
        (2,1,2,[0,3],[0,0,0,0]),(2,1,3,[0,7],[0,12,20,24]),
        (2,1,3,[0,7],[0,1,0,1,2,3]),(3,1,3,[0,7],[5,27,48,40]),
        (3,1,2,[0,1,2,3],[])]
    top=[check_top(*z) for z in cases]
    checks=[]
    for l in (2,3):
        for k in range(0,9,2):
            for X in combinations_with_replacement(range(1<<l),k):
                if not balance(l,X):
                    continue
                for r in range(2,6):
                    if k+2**(r+1)-2*r>=2*l:
                        checks.append(fold(r,l,X))
    symmetric=[symmetric_check((0,3),[0,3,4,7,5,6],3),
               symmetric_check((0,7),[0,7,8,15,1,6,9,14],4),
               symmetric_check((2,13),[0,15,9,6,7,8],4)]
    print(json.dumps(dict(seed=None,top=top,
       range_note="All balanced exterior histograms of 0,2,4,6,8 colors on 2,3 rows and r=2..5 whenever n >= twice the row count.",
       strict_checks=len(checks),asymmetric_count=sum(z['outer'][0]!=z['outer'][1] for z in checks),
       symmetric=symmetric,balanced=checks),indent=1))


if __name__=='__main__':
    main()
