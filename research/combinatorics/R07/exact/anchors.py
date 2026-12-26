"""Even k. Exact checks with two shared colors per group. Python standard library."""
from collections import Counter
from functools import cache
from itertools import product
from math import factorial as fac
from distinct import C
from scaling import derangements
import json
assert __debug__

@cache
def avoid(n,q):
    assert 0<=q<=n
    return sum(C(n-q,i)*derangements(n-i) for i in range(n-q+1))

@cache
def finish(b,q0,q1,mask,P):
    # Assign each remaining shared color to an allowed C slot.
    # q0,q1 surviving private colors by half. P ordinary positive colors.
    q=q0+q1; h=b//2
    if P<0:return 0
    total=0
    ids=[i for i in range(2) if mask>>i&1]
    for signs in product((0,1),repeat=len(ids)): # one for positive
        ap=sum(signs); am=len(ids)-ap
        p=b-P-ap
        if not 0<=p<=q:continue
        g=[i if s else 1-i for i,s in zip(ids,signs)]
        for flags in product((0,1),repeat=len(ids)):
            # Flag means the row still has its private color.
            groups=[(q0,q1)[i] if f else h-(q0,q1)[i] for i,f in zip(g,flags)]
            if 0 in groups: continue
            mult=1
            for t in groups:mult*=t
            same=groups[0] if len(ids)==2 and g[0]==g[1] and flags[0]==flags[1] else 0
            ep=sum(f*s for f,s in zip(flags,signs)); en=sum(flags)-ep
            for count,both in [(mult-same,0),(same,ep*en)]:
                if not count:continue
                blocked=en-both
                for j in range(blocked+1):
                    # j private colors selected whose negative slot is occupied.
                    ways=C(blocked,j)*C(q-ep-blocked,p-j)
                    if ways:
                        total+=count*ways*fac(P)*avoid(b-am,q-en-p+j)
    return total

@cache
def special(a):
    # Fill A slots with some of its own private colors and the four shared colors.
    table=Counter({(0,0,3):1})
    for i in range(a+4):
        new=table.copy()
        for (mask,j,rem),value in table.items():
            for row in range(a):
                pos=(i==row if i<a else row//(a//2)==i-a)
                bit=1<<(2*row+int(pos))
                if mask&bit:continue
                new[mask|bit,j+(i<a),rem if i<a+2 else rem^(1<<(i-a-2))]+=value
        table=new
    out=Counter()
    for (mask,j,rem),value in table.items():
        f=a-sum(mask>>(2*i+1)&1 for i in range(a))
        g=2*a-mask.bit_count()-f
        out[f,g,j,rem]+=value
    return out

@cache
def flags(v,z,cv,cz,f,g):
    # Choose f of +- and g of --. Record consumed private C colors in each half.
    ans=Counter()
    for i in range(f+1):
        for j in range(f-i+1):
            t=C(cv//2,i)*C(cv//2,j)*C(v-cv,f-i-j)
            if not t:continue
            for u in range(g+1):
                for l in range(g-u+1):
                    y=C(cz//2,u)*C(cz//2,l)*C(z-cz,g-u-l)
                    if y:ans[i+u,j+l]+=t*y
    return tuple(ans.items())

def calc(m,k,r,h):
    a=6;b=m-k-a
    assert k%2==0 and m%2==0 and b>0 and r%2==0
    u=r-k+h;v=m-2-r;w=m-2-r-k-h-a;z=r
    assert r>=2**k and m-r-2-2**k>=a
    cv=min(v,b);cz=b-cv
    assert 0<=cz<=z
    answer=0
    for (f,g,j,rem),qty in special(a).items():
        for x in range(f+1):
            for y in range(g+1):
                coeff=C(u,x)*C(w,y)*qty*fac(f)*fac(g)
                if not coeff: continue
                for (ci,cj),num in flags(v,z,cv,cz,f-x,g-y):
                    P=m-2-2*k-j-x-y
                    answer+=coeff*num*finish(b,b//2-ci,b//2-cj,rem,P)
    return answer

def direct_check():
    # Direct C slot injection on small instances to audit the final recurrence.
    tests=0
    for b in [2,4,6]:
        for q0,q1 in product(range(b//2+1),repeat=2):
            private=list(range(q0))+list(range(b//2,b//2+q1))
            for mask in range(4):
                for P in range(2*b-len(private)-mask.bit_count()+1):
                    colors=[[i==row for i in range(b)] for row in private]
                    colors+=[[i//(b//2)==e for i in range(b)] for e in range(2) if mask>>e&1]
                    colors+=[[True]*b]*P+[[False]*b]*(2*b-len(colors)-P)
                    ways={0:1}
                    for color in colors:
                        new=Counter()
                        for m,val in ways.items():
                            for i,x in enumerate(color):
                                z=1<<(2*i+int(x))
                                if not m&z:new[m|z]+=val
                        ways=new
                    assert ways.get((1<<(2*b))-1,0)==finish(b,q0,q1,mask,P)
                    tests+=1
    return tests

if __name__=='__main__':
    history=[]
    for k in (2,4,6):
        for m in (4*2**k+16,16*2**k+32):
            for r in (2**k,m//2):
                x,y,z=[calc(m,k,r,h) for h in (-k,0,k)]
                D=x+z-2*y
                history.append(dict(k=k,m=m,r=r,sign=(D>0)-(D<0),
                    ratio_floor_at_1e15=D*10**15//y))
    print(json.dumps(dict(direct_C=direct_check(),examples=history),indent=1))
