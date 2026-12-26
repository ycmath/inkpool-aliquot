"""Integer Walsh transforms verifying local k=4 and 6. Python 3.12, numpy; no seed."""
from math import factorial,lcm
from itertools import permutations,combinations
import numpy as np
import json

def cycles(k,j):
    if j==22:
        for v in range(1,4):
            a,b=sorted({1,2,3}-{v})
            p=[0]*4
            p[v],p[0]=0,v
            p[a],p[b]=b,a
            yield tuple(p)
    else:
        for base in combinations(range(k),j):
            for tail in permutations(base[1:]):
                c=(base[0],)+tail
                p=list(range(k))
                for a,b in zip(c,c[1:]+c[:1]): p[a]=b
                yield tuple(p)

def hadamard(v):
    l=1
    while l<len(v):
        x=v.reshape(-1,2,l)
        a=x[:,0].copy()
        b=x[:,1].copy()
        x[:,0]=a+b
        x[:,1]=a-b
        l*=2

def table(k,r,counts):
    A=tuple(i for i,n in enumerate(counts) for _ in range(n))
    perms=list(permutations(range(k)))
    def bits(t):
        return sum(1<<((k-1)*(i-max(1,r))+a-1) for i,a in enumerate(t) if i>=max(1,r) and a)
    masks={t:bits(t) for t in perms}
    def K(t,u):
        if r==0:return 1
        a,b=A[t[0]],A[u[0]]
        if r==1:return int(a==b)
        c,d=A[t[1]],A[u[1]]
        return int(a==b and c==d)-int(a==c and b==d)-int(a==d and b==c)+2*int(a==b==c==d)
    n=2**((k-1)*(k-max(1,r)))
    ops={j:list(cycles(k,j)) for j in ((2,3,4,22) if k==4 else (3,6))}
    den=lcm(*(len(ops[j]) for j in ops))*factorial(k)
    arr={}
    for j,op in ops.items():
        v=np.zeros(n,dtype=np.int64)
        scale=den//(len(op)*factorial(k))
        for t in perms:
            for p in op:
                u=tuple(t[i] for i in p)
                v[masks[t]^masks[u]]+=scale*K(t,u)
        hadamard(v)
        assert np.abs(v).max()<=den
        arr[j]=v
    # 6 den times (k/3)(1-C3) - (1-Ck)
    raw=2*k*(den-arr[3])-6*(den-arr[k])
    out=dict(k=k,r=r,counts=counts,N=n,scale=6*den,min_raw=int(raw.min()),n_negative=int((raw<0).sum()))
    if k==4:
        # 6 den times (2/3) w
        raw+=den-2*arr[2]+arr[22]
    out.update(min_gap=int(raw.min()),argmin=int(raw.argmin()),n_negative_final=int((raw<0).sum()))
    return out
def main():
    data=[table(4,0,())]
    for k in (4,6):
        for r in ((1,2) if k==4 else (2,)):
            for a in range(k-2,0,-1):
                for b in range(min(k-a-1,a),0,-1):
                    c=k-a-b
                    if 1<=c<=b:
                        data.append(table(k,r,(a,b,c)))
    print(json.dumps(data,indent=2))
    assert all(row['min_gap']>=0 for row in data)
if __name__=='__main__':main()
