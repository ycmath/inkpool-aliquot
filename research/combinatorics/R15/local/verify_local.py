"""Exact checks for the five local joint certificates. Python 3.10+, no packages."""
from pathlib import Path
import gzip,json
from fractions import Fraction
from math import comb
from itertools import combinations
if not __debug__:raise RuntimeError('Enable assertions')
def mul(A,B):
    # Integer dot products, B stores rows of the transposed right factor.
    m=len(A[0])
    assert all(len(a)==m for T in (A,B) for a in T)
    try:import numpy as np
    except ImportError:
        return [[sum(x*y for x,y in zip(a,b)) for b in B]for a in A]
    assert max(abs(x)for a in A for x in a)*max(abs(y)for b in B for y in b)*m<2**63
    return (np.array(A,dtype=np.int64)@np.array(B,dtype=np.int64).T).tolist()
def chi(x,t):return 1-2*((x&t).bit_count()%2)
def fwht(a):
    a=a[:];i=1
    while i<len(a):
        for j in range(0,len(a),2*i):
            for k in range(j,j+i):
                a[k],a[k+i]=a[k]+a[k+i],a[k]-a[k+i]
        i*=2
    return a
def cubic(t):return (t-3)*(t-5)*(t-7)
def verify(row,index):
    B=row['B'];X=range(512)
    assert B==sorted(set(B)) and len(B)==16 and all(x in X and x.bit_count()%2==0 for x in B)
    assert all((x^y).bit_count() in (4,6)for x,y in combinations(B,2))
    O=[y for y in X if y.bit_count()%2==1 and all((y^b).bit_count()not in (1,9)for b in B)]
    assert len(O)==96
    A=[x for parity in (0,1)for x in X if x.bit_count()%2==parity and x not in B+O]
    assert len(A)==400
    w=fwht([2*int(x in B)+int(x in O)for x in X])
    assert w[0]==128 and all(not w[x]for x in X if x.bit_count() in (1,2,3,4,7))
    assert w[511]==-64 and sum(w[x]**2 for x in X if x.bit_count()==5)==36864
    halves=[x for x in X if x.bit_count()==5 and abs(w[x])==64]
    pair=sum((x&y).bit_count()==2 for x,y in combinations(halves,2))
    assert (len(halves),pair)==[(5,4),(3,0),(9,18),(3,3),(1,0)][index-1]
    P=[[cubic((x^b).bit_count()) for x in B]for b in B]
    R=[[64*(x==b)+10-2*(x^b).bit_count() for x in B]for b in B]
    assert mul(P,R)==[[-7680*(i==j)for i in range(16)]for j in range(16)]
    T=mul([[cubic((x^b).bit_count()) for b in B]for x in A],R)
    assert all(t%96==0 for a in T for t in a)
    Z=[[t//96 for t in a]for a in T] # 80 z_y
    F=[];D=[];g=[];M=[];q5=[];q7=[]
    for x,z in zip(A,Z):
        e=[0]*512
        for b,v in zip(B,z):e[b]=v
        if not x.bit_count()%2:e[x]=80
        F.append(sum(e));D.append(8+8*((511^x)in B)-2*sum(e)//80)
        assert 2*sum(e)%80==0
        g.append([v+80*((511^x)==b)for v,b in zip(z,B)])
        h=fwht(e)
        part=fwht([h[t] if t.bit_count()<=4 else 0 for t in X])
        M.append([-part[y]-20480*(x==y) for y in A[240:]])
        q5.append([2*h[t] for t in X if t.bit_count()==5])
        q7.append([2*h[t] for t in X if t.bit_count()==7])
    f=fwht([w[x] if x.bit_count()==5 else 0 for x in X])
    c0=[576+(-2+chi(x,511))*f[x]for x in X]
    assert all(not c0[x]for x in B+O)
    C=[c0[x]//128 for x in A]
    assert all(c0[x]%128==0 for x in A) and min(C)==4 and min(D)==6
    assert len(M)==400 and len(M[0])==160
    def check(name,T):
        R=row[name]
        assert len(R)==400 and all(len(r)==160 and all(type(u)==int for u in r)for r in R)
        U=mul(R,M)
        gap=min(U[i][j]+U[j][i]-640*T[i][j] for i in range(400)for j in range(i,400))
        assert gap>0
        return Fraction(gap,640*6400)
    Q5=mul(q5,q5)
    for i,line in enumerate(Q5):
        for j,v in enumerate(line):
            line[j]=v-20000*(C[i]+C[j])
    gap5=check('C9',Q5)
    J=mul(Z,Z);G=mul(g,g)
    Q10=[[1024*(J[i][j]+6400*int(i==j and i<240))+512*max(-G[i][j],0)
          -4*F[i]*F[j]-6400*(4*(D[i]+D[j])+16) for j in range(400)]for i in range(400)]
    if index==3:
        A7=mul(q7,q7)
        for i,line in enumerate(Q10):
            for j in range(400):line[j]-=A7[i][j]
    gap10=check('C10',Q10)
    print(index,'C9 margin',gap5,'C10 margin',gap10,flush=True)
if __name__=='__main__':
    records=json.loads(gzip.decompress(Path(__file__).with_name("local_duals.json.gz").read_bytes()))
    assert len(records)==5
    for i,r in enumerate(records,1):verify(r,i)
