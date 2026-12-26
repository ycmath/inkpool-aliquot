"""Exact audit of the residual induction test at the two failed extensions."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, prod
from collections import Counter
import json

def value(cols,k,bounded=False):
    n=len(cols[0])//2
    def pair(a,b,skip=None):
        m=n-int(skip is not None)
        if skip is not None:
            a,b=([v for j,v in enumerate(c) if j not in skip] for c in (a,b))
        x,y,z=sum(a)//2,sum(b)//2,sum(u*v for u,v in zip(a,b))//2
        t=x*x+y*y
        f=x*x*y*y
        p=x*y*z
        E=Q(m*m-z*z-(2*m-1)*t,2)+2*p-f
        r=k-int(skip is not None)
        if bounded:
            D=Q(3*m**3*(191*m-273)*(m*f-p)-(m-3)*(753*m*m*(t-2)*p+50*(3*m-10)*(m*t-2*p)*f)-7*max(0,m-13)*m**4*(t-2)*p,300*m**5)
        else:
            D=Q(22+r,25)*(f-Q(p,m))
        return E+(Q(k,k-2) if skip is None else 1)*D
    total=0
    for i in range(3):
        a,b=cols[(i+1)%3],cols[(i+2)%3]
        total+=(n-1)*(n-2)*pair(a,b)
        for u,v in combinations(range(2*n),2):
            if cols[i][u]!=cols[i][v]:
                total-=pair(a,b,(u,v))
    return total

def audit(words,k,bounded):
    cols=list(zip(*words))
    types=list(combinations_with_replacement(range(3),3))
    gaps={q:value([cols[i] for i in q],k,bounded) for q in types}
    results=[]
    for a in range(1,k-1):
        for b in range(1,k-a):
            mult=(a,b,k-a-b)
            total=sum(prod(comb(mult[i],count) for i,count in Counter(q).items())*v for q,v in gaps.items())
            results.append((total,mult))
    return dict(n=len(words)//2,k=k,imbalance=[sum(c)//2 for c in cols],
                gaps={''.join('ABC'[i] for i in q):str(v) for q,v in gaps.items()},
                tested=len(results),negative=sum(x[0]<0 for x in results),
                least=str(min(results)[0]),witness=min(results)[1])

first=[(1,-1,-1)]*18+[(-1,1,1)]*18+[(1,-1,1)]*2+[(1,1,-1)]*2
second=[tuple(1-2*(u>>i&1) for i in range(3)) for u,count in enumerate([1,0,7,6,13,0,1,0]) for _ in range(count)]
p=audit(first,17,False)
assert Q(p["gaps"]["ABC"])*200*20*19*15==-6566400

from functools import cache

def extend(words,mult,bounded):
    n=len(words)//2
    k=sum(mult)
    a,b,c=mult
    cols=list(zip(*words))
    x=[sum(v)//2 for v in cols]
    def fall(n,k):return prod(n-j for j in range(k))
    def count(rows,muls):
        freq=Counter(rows)
        signs=sorted(freq)
        edges=[[q for q in combinations(range(len(signs)),2) if signs[q[0]][i]!=signs[q[1]][i]] for i in range(3)]
        order=[i for i,r in enumerate(muls) for _ in range(r)]
        @cache
        def rec(j,v):
            if j==len(order):return 1
            val=0
            for u,w in edges[order[j]]:
                if v[u]*v[w]:
                    nxt=list(v)
                    nxt[u]-=1
                    nxt[w]-=1
                    val+=v[u]*v[w]*rec(j+1,tuple(nxt))
            return val
        return rec(0,tuple(freq[i] for i in signs))
    def h(rows):
        m=len(rows)//2
        return [ (m*m-(sum(v[i]*v[j] for v in rows)//2)**2)//2 for i,j in combinations(range(3),2) ]
    assert a==1 and x[1:]==[0,0]
    ab,ac,bc=h(words)
    # Every pair has at least one balanced member, so D=0.
    pair=b*ab+c*ac+b*c*bc-Q((b+c)*(2*n-1)*x[0]**2,2)
    L=Q(x[0]**2,n)+Q(pair,n*n*(n-1))
    residual=count(words,mult)
    loss=(n-k+1)*(1-Q(residual,fall(n,k)**2))
    full=words+[(-1,1,1),(-1,-1,-1)]*x[0]
    assert all(sum(col)==0 for col in zip(*full))
    m=n+x[0]
    s=k+x[0]
    fm=(1,b+x[0],c)
    F=count(full,fm)
    ab,ac,bc=h(full)
    S=fm[1]*ab+c*ac+c*fm[1]*bc
    G=F-fall(m,s)**2+fall(m-2,s-2)*fall(m-1,s-2)*S
    assert G>0
    return dict(residual_F=residual,L=str(L),Q=str(loss),L_minus_Q=str(L-loss),
                m=m,s=s,full_multiplicities=fm,F=F,S=S,G=G)

def steps(words,mult,bounded,depth):
    freq=Counter(words)
    signs=sorted(freq)
    edges=[[q for q in combinations(range(len(signs)),2) if signs[q[0]][i]!=signs[q[1]][i]] for i in range(3)]
    @cache
    def advance(d,cnt,v):
        n=sum(v)//2
        k=sum(cnt)
        x=[sum(w*z[i] for w,z in zip(v,signs))//2 for i in range(3)]
        if not d:
            L=Q(sum(r*h*h for r,h in zip(cnt,x)),n)
            for i,j in combinations_with_replacement(range(3),2):
                w=comb(cnt[i],2) if i==j else cnt[i]*cnt[j]
                if not w:continue
                z=sum(h*l[i]*l[j] for h,l in zip(v,signs))//2
                t=x[i]**2+x[j]**2
                p=x[i]*x[j]*z
                f=(x[i]*x[j])**2
                E=Q(n*n-z*z-(2*n-1)*t,2)+2*p-f
                D=Q(k+22,25)*(f-Q(p,n))
                if bounded:D=Q(3*n**3*(191*n-273)*(n*f-p)-(n-3)*(753*n*n*(t-2)*p+50*(3*n-10)*(n*t-2*p)*f)-7*max(0,n-13)*n**4*(t-2)*p,300*n**5)
                L+=w*(E+D)/(n*n*(n-1))
            return L
        res=0
        for i,r in enumerate(cnt):
            if not r:continue
            rem=list(cnt)
            rem[i]-=1
            tmp=(n-k+1)*x[i]**2
            for u,w in edges[i]:
                if v[u]*v[w]:
                    nxt=list(v)
                    nxt[u]-=1
                    nxt[w]-=1
                    tmp+=v[u]*v[w]*advance(d-1,tuple(rem),tuple(nxt))
            res+=r*tmp
        return Q(res,k*n*n)
    vals=[advance(d,tuple(mult),tuple(freq[i] for i in signs)) for d in range(depth+1)]
    return [str(vals[0]-a) for a in vals]
out=[p,audit(second,14,True)]
for i,words in enumerate((first,second)):
    out[i]['extension']=extend(words,out[i]['witness'],bool(i))
    rec=out[i]
    m=rec['n']
    k=rec['k']
    rec['L_minus_iterate']=steps(words,rec['witness'],bool(i),3)
    assert Q(rec['L_minus_iterate'][1])==Q(rec['least'])/(k*m*m*(m-1)**2*(m-2))
    gaps={q:Q(g) for q,g in rec['gaps'].items()}
    tests=[]
    for a in range(1,k-1):
        for b in range(1,k-a):
            mult=(a,b,k-a-b)
            if sum(prod(comb(mult[ord(i)-65],r) for i,r in Counter(q).items())*v for q,v in gaps.items())>=0:continue
            t=steps(words,mult,bool(i),2)
            assert Q(t[1])<0
            tests.append(dict(mult=mult,one=t[1],two=t[2]))
    assert len(tests)==rec['negative']
    rec['recovered']=sum(Q(u['two'])>0 for u in tests)
    rec['negative_cases']=tests
print(json.dumps(out,indent=2))
