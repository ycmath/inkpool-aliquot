"""Independent counts by inclusion-exclusion on unused slots, with no random input."""
from collections import Counter
from itertools import combinations
from math import comb, prod
from fractions import Fraction as Q
import json

def fall(m,k):
    return prod(m-i for i in range(k))

def direct(columns):
    size=2*len(columns)
    rows=Counter(sum(1<<(2*i+int(v in a)) for i,a in enumerate(columns))
                 for v in range(2*len(columns[0])))
    answer=0
    for mask in range(1<<size):
        # Assign 'size' distinct colors to the allowed slots, possibly with repetitions of slots.
        hist=Counter()
        for word,count in rows.items():
            hist[(word & mask).bit_count()]+=count
        u=[1]+[0]*size
        for b,n in hist.items():
            if b==0:continue
            c=[comb(n,j)*b**j for j in range(min(size,n)+1)]
            u=[sum(c[j]*u[i-j] for j in range(min(i,n)+1)) for i in range(size+1)]
        answer+=(-1)**mask.bit_count()*u[-1]
    return answer

def slack(cuts):
    s,m=len(cuts),len(cuts[0])
    dd=[len(a-b) for a,b in combinations(cuts,2)]
    S=sum(2*d*(m-d) for d in dd)
    F=direct(cuts)
    return F,S,F-fall(m,s)**2+fall(m-2,s-2)*fall(m-1,s-2)*S

def check(cuts,name):
    s,m=len(cuts),len(cuts[0])
    A=lambda j:fall(m,j)*fall(m+1,j)
    assert all(len(c)==m and c<=set(range(2*m)) for c in cuts)
    f,S,g=slack(cuts)
    tri=sum(slack(z)[2] for z in combinations(cuts,3))
    scaled=tri*(A(s)//A(3))
    if m>=256*s:assert 20*g>=9*scaled
    assert g>=0
    return dict(name=name,m=m,s=s,F=f,S=S,G=g,triple_scaled=scaled,ratio=str(Q(g,scaled)) if scaled else None)

A=set(range(4))
B=A-{3}|{4}
results=[check([A,A,A,B],"outlier"),check([A,A,B,B],"exchange")]
assert [row['F'] for row in results]==[360,288]
for ids,expected in [([0,0,15,15,15,2,4,9],72),([0,15,15,15,1,2,4,8],120)]:
    cuts=[{v for v,j in enumerate(ids) if j>>i&1} for i in range(4)]
    row=check(cuts,'four-cut minimum')
    assert row['G']==expected
    results.append(row)

m=1280
A=set(range(m))
results.append(check([A-{i}|{m+i} for i in range(5)],'five distinct, one exchange each'))
m=1536
A=set(range(m))
B=set(range(m//2,m+m//2))
results.append(check([A,A-{1}|{m+1},A-{2}|{m+2},B,B-{m}|{0},B-{m+1}|{1}],'two clusters'))
print(json.dumps(results,indent=2))

