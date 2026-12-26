"""Endpoint tests for the one-rate local learner in the paper, all exact."""
from active import *
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import repair
def candidates(report,eps,u=F(1,2)):
    if not (0<u<1 and eps>=0):raise ValueError
    return tuple(i for i in I if abs(report-(3+F(5*i,4))*u/(1+10*u))<=eps)
def apply_table(law,mask,k):
    L=[k.get(a,0)for a in X];L[0]=1
    return repair.apply(law,(mask,),L)
def swap_table(i):
    # Coordinate permutation exchanges T and R_i.
    p=list(range(9))
    for a,b in zip(sorted(set(I)-{i}),range(5,9)):
        p[a]=b;p[b]=a
    return {repair.move(x,p):v for x,v in aware((i,)).items()}
def check_out(law,i):
    assert sum(law)==1 and min(law)>=0
    assert all(not w or chi(T,x)==chi(R[i],x)==1 for x,w in enumerate(law))
    moms=repair.fwht(law)
    assert all(not moms[h] for h in LOW)
def run():
    q=probe();cnt=0
    for u in (F(1,20),F(1,2),F(9,10)):
        h=5*u/(4*(1+10*u))
        for i in I:
            a=[(u if chi(T,x)<0 else 1-u) if chi(R[i],x)>0 else F(0) for x in X]
            b,m=apply_table(a,T,q)
            p=sum(w for x,w in enumerate(b)if chi(R[i],x)<0)
            assert m==1+10*u and candidates(p,h/3,u)==(i,)
            assert {x for x,w in enumerate(b)if w}=={x for x in X if chi(T,x)>0}
            c,m=apply_table(b,R[i],swap_table(i))
            check_out(c,i);cnt+=1
            for j in (i-1,i+1):
                if j not in I:continue
                S=candidates(p+(j-i)*h/2,h/2,u)
                assert set(S)=={i,j}
                c,m=apply_table(a,T,aware(S))
                assert m==1+4*u
                check_out(c,i);cnt+=1
            if i in (1,2,3):assert len(candidates(p,h,u))==3
    print('Exact active control cases',cnt,'(15 without rollback, 24 with two-label rollback)')
if __name__=='__main__':run()
