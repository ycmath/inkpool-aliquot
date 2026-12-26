"""Pure integer cross-checks for paired colors. All labels and colors are distinguishable."""
from itertools import combinations, permutations, product
from math import comb as C, perm as fall, prod, factorial
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import json

def direct(B):
    """Count disjoint crossing edges literally."""
    m=len(B[0])
    pairs=[]
    for row in B:
        signs=row+tuple(-u for u in row)
        pairs.append([1<<u|1<<v for u,v in combinations(range(2*m),2) if signs[u]!=signs[v]])
    @lru_cache(None)
    def go(t,mask):
        if t==len(B):return 1
        return sum(go(t+1,mask|e) for e in pairs[t] if not mask&e)
    return go(0,0)

def path_count(B):
    m=len(B[0]);s=len(B)
    P=list(permutations(range(m),s))
    by_label=[]
    for a in P:
        idx={v:i for i,v in enumerate(a)}
        total=0
        for b in P:
            im=[idx.get(q,-1) for q in b]
            done=set()
            ok=True
            for i in range(s):
                if i in done:continue
                j=i;z=1
                while j>=0 and j not in done:
                    done.add(j)
                    z*=B[j][a[j]]*B[j][b[j]]
                    j=im[j]
                if i==j and z==-1:
                    ok=False
                    break
            total+=int(ok)
        by_label.append(total)
    return sum(by_label)

def square(M):
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))*prod(M[i][p[i]] for i in range(3)) for p in permutations(range(3)))**2

def result(m,s,F,S,triple,disjoint):
    denom=fall(m,s)**2
    gap=Q(F,denom)-1+Q(S,m*m*(m-1)*(m-s+1))
    a=Q(m-2,m-s+1)*Q(triple,fall(m,3)**2)
    b=Q(disjoint,6*fall(m,4)**2)
    assert gap>=a+b
    return dict(m=m,s=s,F=F,aligned=denom,S=S,sum_G3=triple,R=disjoint,
                gap=str(gap),triple_term=str(a),rectangle_term=str(b),unused=str(gap-a-b))

def verify(B,path=False):
    m=len(B[0]);s=len(B)
    F=direct(B)
    if path:assert F==path_count(B)
    bad={}
    S=0
    for i,j in combinations(range(s),2):
        hit=[(a,b) for a,b in permutations(range(m),2) if B[i][a]*B[j][a]!=B[i][b]*B[j][b]]
        bad[i,j]=hit
        S+=len(hit)
    triple=sum(square([[B[i][j] for j in cols] for i in rows]) for cols in combinations(range(m),3)
               for rows in combinations(range(s),3))//2
    disjoint=0
    for p,q in combinations(bad,2):
        if set(p).isdisjoint(q):
            disjoint+=sum(len({a,b,c,d})==4 for a,b in bad[p] for c,d in bad[q])
    res=result(m,s,F,S,triple,disjoint)
    assert (Q(res['gap'])==0)==(triple==0 and disjoint==0)
    assert (Q(res['gap'])==Q(res['triple_term']))==(disjoint==0 or s==3)
    return res

def diagonal(m,s):
    """B has a negative diagonal, all other entries +1.
    Expand the rectangular assignment matrix around two complete aligned blocks.
    Cells selected from the difference must come from disjoint rows and columns.
    """
    def fact(a,b):
        return fall(a,b) if 0<=b<=a else 0
    F=0
    for both in range(s+1):
        for one in range(s-both+1):
            factor=C(s,both)*C(s-both,one)*2**both
            for i in range(one+1):
                for j in range(one+1):
                    w=(-1)**(one+i+j)*C(one,i)*C(one,j)
                    F+=factor*w*fact(m-both-j,s-both-i)*fact(m-both-one+j,s-both-one+i)
    S=C(s,2)*4*(m-2)
    tri=C(s,3)*8*(3*m-8)
    disj=3*C(s,4)*16*((m-3)+(m-4)**2)
    return result(m,s,F,S,tri,disj)

def main():
    assert __debug__
    tally=Counter()
    for r in range(512):
        B=[(1,1,1,1)]+[(1,)+tuple(1-2*(r>>(i*3+j)&1) for j in range(3)) for i in range(3)]
        row=verify(B,True)
        tally['paired_4x4']+=1
        tally['zero_gap']+=int(Q(row['gap'])==0)
        tally['zero_disjoint']+=int(row['R']==0)
    for m in range(4,8):
        for s in range(4,m+1):
            B=[tuple(1-2*int(i==j) for j in range(m)) for i in range(s)]
            assert verify(B,s<=4 and m<7)==diagonal(m,s)
            tally['diagonal_small']+=1
    for m,s in [(5,4),(5,5),(6,4),(6,5),(7,5)]:
        for h in range(3):
            B=[tuple(1-2*int(((i+2*j+h**2+i*j)%7)<3) for j in range(m)) for i in range(s)]
            verify(B,m<=5)
            tally['other_small']+=1
    print(json.dumps({'small_checks':tally,'diagonal_examples':[diagonal(45,40),diagonal(80,60)]},indent=2))
if __name__=='__main__':main()

