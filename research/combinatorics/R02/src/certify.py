"""Integer-only certificate. python3 src/certify.py results. Local scale 120."""
import csv,sys,json
from pathlib import Path
from collections import Counter
from math import comb
from fractions import Fraction as F
from tree import forced

S=120
b={
 2:(2,[(0,15),(120,-15),(-60,0),(0,0),(-420,0),(-240,0)]),
 3:(5,[(45,0),(60,60),(600,-30),(-120,60),(-660,90),(-1840,0),(-960,-240)]),
 4:(8,[(40,0),(360,0),(1020,240),(800,0),(-1560,528),(-3400,-240),(-1368,-576),(0,-720)]),
 5:(12,[(480,0),(720,0),(1440,720),(-3600,0),(-5280,960),(0,-2160)])
}
beta={(m,t):a for m,(start,v) in b.items() for t,a in enumerate(v,start)}
def check_coeff(p):
    count=Counter()
    with (p/'hist.csv').open() as f:
        rows=csv.reader(f);next(rows)
        for row in rows:
            m,i,j,l,*v=map(int,row)
            count[m]+=1
            assert len(v)==21
            for t,x in enumerate(v):
                if m==6:
                    def q(a,c):return int(2*a+12<=t)+int(2*c+12<=t)-2*int(a+c+12<=t)
                    assert x==12*(q(2,3)*i+q(3,4)*j+q(2,4)*l)
                else:
                    a,d=beta.get((m,t),(0,0))
                    assert x*S>=a*(i+l)+d*(j+l),(m,i,j,l,t,x)
    assert count=={2:11,3:113,4:802,5:113,6:11}
    return dict(count)
def eig(w):
    suffix=0; out=[]
    for j in reversed(range(1,len(w)+1)):
        out.append((w[j-1]<<j)+suffix)
        suffix+=w[j-1]<<(j-1)
    return out[::-1]
def weights(k):
    n=6*k+6
    table=[[]for _ in range(n)]
    for h in range(1,k+1):
        d=forced(k,h)
        for m in range(2,7):
            assert sum(v for (a,c),v in d.items()if a==m)==comb((1<<k)-2,m-2)
        W=[ [0]*n for _ in range(7)]
        for (m,c),v in d.items():W[m][c]=v
        def at(m,c):return W[m][c] if 0<=c<n else 0
        for T in range(n):
            z=T-12
            x,y,g,u=(at(6,z-i)for i in range(4,8))
            q23,q34,q24=x-y,g-u,x+y-g-u
            e=min(0,q24-q23-q34)
            a=(q23+e)*12*S; f=(q34+e)*12*S
            for (m,t),(aa,ff) in beta.items():
                v=at(m,T-t)
                a+=aa*v;f+=ff*v
            table[T].append((a,f,q23,q34,q24))
    return table

def run(p):
    counts=check_coeff(p)
    simple={}
    with (p/'local.csv').open() as f:
        rows=csv.reader(f);next(rows)
        for m,t,a,d,*_ in rows:
            if int(m)<=5 and int(a):
                v=F(int(a),int(d))*S
                assert v.denominator==1
                simple[int(m),int(t)]=v.numerator
    summary=Counter()
    with (p/'certificate.csv').open('w') as o,(p/'spectra17.csv').open('w') as w,(p/'one_distance.csv').open('w')as u:
        print('k,T,proof,min_M_120,min_H_120,min_lower_Q,max_upper_Q,root23,root34,root24',file=o)
        print('T,j,w_M_120,w_H_120,eigen_M_120,eigen_H_120,Q23,Q34,Q24,eigen_minQ,eigen_maxQ',file=w)
        print('T,min_eigen_120,first_min_level,certifies_nonnegative',file=u)
        for k in range(16,34):
            for T,rows in enumerate(weights(k)):
                if k==16 and T!=34:continue
                if T<=k:continue
                wm,wh,a,c,l=map(list,zip(*rows))
                M=eig(wm);H=eig(wh)
                low=eig([min(z[2:]) for z in rows]); high=eig([max(z[2:])for z in rows])
                if k==17:
                    for j,r in enumerate(rows):
                        print(T,j+1,r[0],r[1],M[j],H[j],*r[2:],low[j],high[j],sep=',',file=w)
                    single=eig([12*S*min(z[2:])+sum(v*simple.get((m,T-c0),0)for (m,c0),v in forced(k,h).items()) for h,z in enumerate(rows,1)])
                    print(T,min(single),single.index(min(single))+1,int(min(single)>=0),file=u,sep=',')
                if T<=2*k:
                    d=T-k
                    assert all((v>0 if j<d else v==0) for j,v in enumerate(M,1)),(k,T,M)
                    assert all((v>0 if j<=d and j!=d-1 else v==0)for j,v in enumerate(H,1)),(k,T,H)
                    tag='block'
                elif T==2*k+1:
                    tag='split_by_child'
                elif T==2*k+2:
                    assert min(M)>0 and min(H[:-1])>0 and H[-1]==0,(k,T,M,H)
                    tag='matching'
                elif T<=6*k-12:
                    assert min(M)>0 and min(H)>0,(k,T,min(M),min(H))
                    tag='two_metrics'
                elif T<=6*k-2:
                    assert min(low)>0,(k,T,min(low))
                    tag='pair_min'
                elif T<=6*k:
                    assert a[-1]<0<c[-1]
                    tag='saddle'
                elif T==6*k+1:
                    assert max(high)<0
                    tag='pair_max'
                elif T<=6*k+3:
                    assert max(c)<=0 and max(l)<=0 and all(x==0 for x in a) and max(c[-1],l[-1])<0
                    tag='cut_min'
                else:
                    assert all(x==0 for x in a+c+l)
                    tag='tie'
                summary[tag]+=1
                print(k,T,tag,min(M),min(H),min(low),max(high),a[-1],c[-1],l[-1],file=o,sep=',')
            print(k,'ok',flush=True)
    result=dict(seed=None,k='17..33 plus k16,T34',scale=S,profiles=counts,rows=dict(summary),total=sum(summary.values()))
    (p/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
if __name__=='__main__':
    if not __debug__: raise ValueError('Run without -O')
    run(Path(sys.argv[1]))

