"""Exact verification by lifted block sums. Use --find to regenerate rational LP candidates."""
from fractions import Fraction as F
from itertools import product
from math import comb,prod
from pathlib import Path
from collections import Counter
import json,sys
def blocks(N,t,r,u):
    k=(t+r-u)//2
    return (k,t-k,r-k,N-t-r+k)
def tests(ns,step):
    ranges=list(product(*(range(n+1) for n in ns)))
    E=[];C=[]
    for x in ranges:
        a,b,c,d=x
        if ((a+b)%2 and step==1) or (step==2 and (a+c)%2 and not (a+b)%2):
            E.append(x)
        if sum(x) not in (2,4):continue
        dt=ns[0]+ns[1]+sum(x)-2*(a+b)
        dr=ns[0]+ns[2]+sum(x)-2*(a+c)
        du=ns[1]+ns[2]+sum(x)-2*(b+c)
        if (step==1 and dt>=6) or (step==2 and min(dr,du)>=6):C.append(x)
    return E,C
def val(n,a,b):
    return F(sum((-1)**k*comb(b,k)*comb(n-b,a-k) for k in range(a+1)),comb(n,a))
def row(ns,u,v):
    return prod(val(n,a,b) for n,a,b in zip(ns,u,v))
def up(F0):return F(float(F0)).limit_denominator(10**6)
def optimize(ns,step):
    from scipy.optimize import linprog
    E,C=tests(ns,step)
    A=[[row(ns,u,v) for v in E] for u in C]
    b=[1]*len(C)
    result=linprog([1]*len(E),A_eq=A,b_eq=b)
    assert result.success
    dual=list(map(up,result.eqlin.marginals))
    if step==1:
        A.append([(-1)**(v[0]+v[2]) for v in E])
        b.append(0)
        result=linprog([1]*len(E),A_eq=A,b_eq=b)
        assert result.success
    witness=list(map(up,result.x))
    pack=lambda X,Z:[[*x,str(q)] for x,q in zip(X,Z) if q]
    return [pack(E,witness),pack(C,dual)]
def verify(ns,step,entry):
    E,C=tests(ns,step)
    extract=lambda Z:{tuple(x[:-1]):F(x[-1]) for x in Z}
    W,D=map(extract,entry)
    assert W.keys()<=set(E) and D.keys()<=set(C)
    assert min(W.values())>0
    assert all(sum(q*row(ns,u,v) for v,q in W.items())==1 for u in C)
    assert all(sum(q*row(ns,u,v) for u,q in D.items())<=1 for v in E)
    if step==1:assert sum(q*(-1)**(v[0]+v[2]) for v,q in W.items())==0
    q=sum(W.values())
    assert q==sum(D.values())
    return q
def types():
    for N in (10,11):
        for t,r,u in product(range(6,N+1,2),repeat=3):
            if r<=u and min(blocks(N,t,r,u))>=0:yield N,t,r,u
def plane_check(ns):
    N=sum(ns)
    coords=[i for i,m in enumerate(ns) for _ in range(m)]
    mask=lambda L:sum(1<<j for j,c in enumerate(coords) if c in L)
    T=mask([0,1]);R=mask([0,2]);H=[0,T,R,T^R]
    W=[x for x in range(1<<N) if not x.bit_count()%2 and x==min(x^h for h in H) and min((x^h).bit_count() for h in H)>=6]
    z=mask([3])
    assert all(x&z==z for x in W)
    assert not W or ns[3]>=1
    eyes=[x for x in range(1<<N) if not x.bit_count()%2 and x==min(x,x^T) and min(x.bit_count(),(x^T).bit_count())>=6]
    if N+N-T.bit_count()<14:
        assert len(eyes)>=2 and all(x&~T==((1<<N)-1)^T for x in eyes)
    return len(W),len(eyes)
def main():
    table=Path(__file__).with_name('proof.json')
    find='--find' in sys.argv
    data={} if find else json.loads(table.read_text())
    print('N,t,r,u,q1,q2,uniform_cost,minimax_cost,next_cosets,after_first_cosets')
    assert len(list(types()))==10
    for N,t,r,u in types():
        tag=f'{N}-{t}-{r}-{u}'
        ns=blocks(N,t,r,u)
        if find:data[tag]=[optimize(ns,h) for h in (1,2)]
        q1,q2=[verify(ns,h,e) for h,e in enumerate(data[tag],1)]
        nw,n0=plane_check(ns)
        assert nw==(27 if N==11 and t+r+u==18 else 18 if N==11 and t+r+u==20 else 0)
        assert q1==(11 if N==10 or t==6 else 15)
        assert q1*(1+q2)>=2*q2
        print(N,t,r,u,q1,q2,(1+q1)*(1+q2)/4,q1*(1+q2)/2,nw,n0,sep=',')
    if find:table.write_text(json.dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__':main()
