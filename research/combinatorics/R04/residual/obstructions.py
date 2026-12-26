"""Exact failures of two-step recovery of the unmodified R3 potentials."""
from fractions import Fraction as R
from itertools import combinations, combinations_with_replacement
from functools import cache
from collections import Counter
from math import prod,perm,comb
import json

def certify(schedule,residual,multiplicities,full,nlabels):
    def make(rows):
        rows=Counter(rows)
        signs=sorted(rows)
        masks=tuple(rows[w] for w in signs)
        return tuple(signs),masks
    def state(rows,sides):
        words,v=make(rows)
        s=sum(sides)
        m=sum(v)//2
        def dots(T):
            n=sum(T)//2
            x=[sum(b*t[i] for b,t in zip(T,words))//2 for i in range(3)]
            z=[[sum(b*t[i]*t[j] for b,t in zip(T,words))//2 for j in range(3)] for i in range(3)]
            return n,x,z
        @cache
        def choices(T,i):
            c=Counter()
            for a,b in combinations(range(len(words)),2):
                if words[a][i]==words[b][i] or not T[a]*T[b]:continue
                u=list(T);u[a]-=1;u[b]-=1
                c[tuple(u)]+=T[a]*T[b]
            return tuple(c.items())
        def pair(T,i,j,k,head=False):
            n,x,z=dots(T)
            a,b=x[i],x[j]
            t=a*a+b*b
            p=a*b*z[i][j]
            f=(a*b)**2
            e=R(n*n-z[i][j]**2-(2*n-1)*t,2)+2*p-f
            if schedule=='A':
                d=R(3*n**3*(191*n-273)*(n*f-p)-(n-3)*(753*n*n*(t-2)*p+50*(3*n-10)*(n*t-2*p)*f)-7*max(0,n-13)*n**4*(t-2)*p,300*n**5)
            else:
                d=R(k+22,25)*(f-R(p,n))
            return e+(R(k,k-2) if head else 1)*d
        @cache
        def delta(T,J,k):
            n=sum(T)//2
            val=0
            for j,i in enumerate(J):
                a,b=J[:j]+J[j+1:]
                val+=(n-1)*(n-2)*pair(T,a,b,k,True)
                val-=sum(w*pair(X,a,b,k-1)for X,w in choices(T,i))
            return val
        def c(n,k):return R(1,k*n*n*(n-1)**2*(n-2))
        def quartet(J):
            lhs=child=0
            for j,i in enumerate(J):
                U=J[:j]+J[j+1:]
                lhs+=delta(v,U,s)
                child+=sum(w*delta(X,U,s-1)for X,w in choices(v,i))
            return c(m,s)*lhs/(s-3)+c(m-1,s-1)*child/(s*m*m)
        @cache
        def step(d,T,cnt):
            n,x,z=dots(T)
            k=sum(cnt)
            if d==0:
                val=R(sum(r*t*t for r,t in zip(cnt,x)),n)
                for i,j in combinations_with_replacement(range(3),2):
                    b=comb(cnt[i],2) if i==j else cnt[i]*cnt[j]
                    if b:val+=b*pair(T,i,j,k)/(n*n*(n-1))
                return val
            val=0
            for i,r in enumerate(cnt):
                if not r:continue
                J=list(cnt);J[i]-=1
                val+=r*((n-k+1)*x[i]*x[i]+sum(w*step(d-1,X,tuple(J))for X,w in choices(T,i)))
            return R(val,k*n*n)
        order=[i for i,j in enumerate(sides)for _ in range(j)]
        @cache
        def F(T,h):
            if h==s:return 1
            return sum(w*F(X,h+1)for X,w in choices(T,order[h]))
        _,x,z=dots(v)
        count=F(v,0)
        exact=(m-s+1)*(1-R(count,perm(m,s)**2))
        val=step(0,v,sides)
        out=dict(n=m,k=s,words=words,freq=v,multiplicities=sides,x=x,F=count,L=str(val),Q=str(exact),L_minus_Q=str(val-exact))
        if not any(x):
            S=sum((m*m-z[i][j]**2)//2 for i,j in combinations(order,2))
            out.update(S=S,G=count-perm(m,s)**2+perm(m-2,s-2)*perm(m-1,s-2)*S)
            assert out['G']>0
            return out
        gaps=[val-step(j,v,sides)for j in range(1,4)]
        assert gaps[1]<0 and val>exact
        grouped={}
        total=0
        for seq in combinations_with_replacement(range(3),4):
            b=prod(comb(sides[i],a)for i,a in Counter(seq).items())
            if b:
                u=quartet(seq)
                grouped[''.join('ABC'[i] for i in seq)]=[b,str(u)]
                total+=b*u
        assert total==gaps[1]
        out.update(gaps=list(map(str,gaps)),quartets=grouped)
        return out
    return dict(schedule=schedule,residual=state(residual,multiplicities),balanced=state(full,nlabels))

def run():
    # A is repeated; B is the outlier. C is only used for the deleted labels.
    A=[(1,-1)]*17+[(-1,1)]*9+[(-1,-1)]*6
    ar=[(*s,1 if i<16 else -1) for i,s in enumerate(A)]
    fullA=ar+[(1 if i<6 else -1,1,1 if i%2 else -1) for i in range(14)]
    assert all(fullA[i][2]!=fullA[i+1][2]for i in range(32,46,2))
    B=[(-1,1,1)]*18+[(1,-1,1)]*4+[(1,1,-1)]*4+[(1,-1,-1)]*18
    fullB=B+[(-1,1,1),(-1,-1,-1)]*4
    assert all(fullB[i][1]!=fullB[i+1][1]for i in range(44,52,2))
    for a in (fullA,fullB):assert all(sum(z)==0 for z in zip(*a))
    return [certify('A',ar,(15,1,0),fullA,(15,1,7)),certify('B',B,(1,10,11),fullB,(1,14,11))]
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    print(json.dumps(run(),indent=2))
