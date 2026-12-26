"""Exploratory exact tests. From this directory run python3 verify_dense.py."""
from math import comb, factorial
from random import Random
from collections import Counter
from itertools import combinations,product
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import csv,sys,json

seed=2026122409
rng=Random(seed)
def fall(m,p):
    return factorial(m)//factorial(m-p)

def count(rows,m):
    mask=(1<<(2*m))-1
    slots=[x for a in rows for x in (a,mask^a)]
    @lru_cache(None)
    def cnt(used):
        j=used.bit_count()
        if j==len(slots): return 1
        avail=slots[j]&~used
        ans=0
        while avail:
            low=avail&-avail
            ans+=cnt(used|low)
            avail-=low
        return ans
    return cnt(0)
def poly(m,defects,b):
    def coeff(z):
        return F(comb(2*b,b+abs(z)),comb(2*b,b))
    states=Counter({(0,0):1})
    for row in defects:
        new=states.copy()
        for (used,z),v in states.items():
            avail=[c for c in row if not used>>c&1]
            for c in avail:
                key=used|1<<c
                new[key,z]-=v
                new[key,z+(1 if c<m else -1)]+=v
            for c,d in combinations(avail,2):
                key=used|1<<c|1<<d
                sign=(c<m)+(d<m)-1
                new[key,z+sign]+=(-2 if sign else 2)*v
        states=new
    ans=Counter()
    for (used,z),v in states.items():
        k=used.bit_count()
        p=(used&((1<<m)-1)).bit_count()
        ans[k]+=v*coeff(z)/(fall(m,p)*fall(m,k-p))
    return ans
def verify(m,defects):
    s=len(defects)
    b=m-s
    rows=[((1<<m)-1)^sum(1<<c for c in d) for d in defects]
    r=[len(d)//2 for d in defects]
    R=sum(r)
    h={}
    rho={}
    C=P=E=0
    for i,j in combinations(range(s),2):
        d=(rows[i]^rows[j]).bit_count()//2
        h[i,j]=2*d*(m-d)
        rho[i,j]=F(m-2*d,m)
        c=len(defects[i]&defects[j])
        C+=2*r[i]*r[j]-c
        P+=r[i]*r[j]
        E+=c*(2*r[i]+2*r[j]-c)
    Q=F(sum(h.values()),m*m*(m-1))
    T=0
    for i,j,k in combinations(range(s),3):
        tr=[rows[i],rows[j],rows[k]]
        pairs=[(i,j),(i,k),(j,k)]
        direct=F(sum(h[a] for a in pairs),m*m*(m-1))+(m-2)*(F(count(tr,m),fall(m,3)**2)-1)
        x,y,z=(rho[a] for a in pairs)
        det=1+2*x*y*z-x*x-y*y-z*z
        z0=(rows[i]^rows[j]^rows[k]).bit_count()-m
        assert direct==(m**3*det/2-z0**2)/(m*m*(m-1)**2*(m-2))
        T+=direct
    assert T<=F(6*s*C,m*(m-1)**2*(m-2))
    f=F(count(rows,m),fall(m,s)**2)
    fk=poly(m,defects,b)
    assert f==sum(fk.values())
    assert Q+(b+1)*(fk[1]+fk[2])==F(6*C,(b+2)*fall(m,2))+F(2*E-8*P,m*m*(m-1))
    G=Q+(b+1)*(f-1)-T
    normal=[min(a,((1<<(2*m))-1)^a) for a in rows]
    kinds=Counter(normal)
    exc=max(kinds.values())>=s-1
    if len(kinds)==2:
        a,b2=kinds.keys()
        exc=exc or (a^b2).bit_count() in [2,2*m-2]
    assert G>=0 and (G==0)==exc
    return [m,s,b,R,C,str(f),str(G),int(exc),','.join(str(a) for a in rows)]
def cases():
    # Up to permuting the four rows. Each row has zero or one exchanged pair.
    types=[set()]+[{a,d} for a in range(4) for d in range(4,8)]
    from itertools import combinations_with_replacement
    for defs in combinations_with_replacement(types,4):
        yield 4,defs
    for m in range(5,9):
        for s in range(4,m+1):
            for _ in range(10):
                defs=[]
                for i in range(s):
                    n=rng.randrange(0, min(m//2,2)+1)
                    defs.append(set(rng.sample(range(m),n)+rng.sample(range(m,2*m),n)))
                yield m,defs
            for n in range(2,s):
                yield m,[{0,m}]*n+[set()]*(s-n)
            yield m,[set(range(m//2))|set(range(m,m+m//2))]+[set()]*(s-1)
            yield m,[set(range(m//2))|set(range(m,m+m//2)),{0,m+1}]+[set()]*(s-2)
            yield m,[{0,m}]*(s-1)+[{0,m+1}]
def main():
    assert __debug__
    out=Path(__file__).with_name('dense_checks.csv')
    n=ex=0
    bs=Counter()
    with out.open('w',newline='') as file:
        writer=csv.writer(file)
        writer.writerow('m s b R C f G exceptional positive_masks'.split())
        for m,defs in cases():
            entry=verify(m,defs)
            n+=1
            bs[entry[2]]+=1
            ex+=entry[7]
            writer.writerow(entry)
    cfg=dict(status='exploratory',seed=seed,python=sys.version,checks=n,exceptional=ex,by_slack=bs,
             scope='m=s=4 all 4-row multisets with r_i <= 1, then m=5..8, s=4..m, seeded samples and structured cases',
             output=out.name,command='python3 verify_dense.py')
    print(json.dumps(cfg,indent=2))
    out.with_name('dense_run.json').write_text(json.dumps(cfg,indent=2)+'\n')
if __name__=='__main__': main()
