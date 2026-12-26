import numpy as np,itertools,sys
from scipy.optimize import linprog
from scipy.linalg import hadamard
def problem(A):
 m=len(A); k=max(A).bit_length()
 assert A[:k+1]==[0]+[1<<i for i in range(k)]
 r=m-(k+1)
 B=[]
 for b in range(2**r):
    x=b<<(k+1)
    for i,a in enumerate(A):
        if x>>i&1:x^=a<<1
    x|=x.bit_count()%2;B.append(x)
 w=np.array([x.bit_count() for x in B])
 H=hadamard(len(B))
 low=H[w<=4]
 return low,[H[(w==6)&np.array([bool(b>>i&1)for b in B])]for i in range(m)],B,w
def hit(A,T=12):
 C,F,B,w=problem(A)
 print(A,len(B),len(C),len(B)-len(C),list(map(len,F)),flush=True)
 b=np.zeros(len(C));b[0]=1
 best=0
 for i,U in enumerate(F):
    for tt in range(T):
        if not len(U):continue
        c=U.T@np.random.normal(size=len(U)) if tt else U.T@np.ones(len(U))
        for _ in range(6):
            r=linprog(-c,A_eq=C,b_eq=b,options={'threads':1})
            v=U@r.x; V=v@v
            if V>best+1e-7:
                best=V
                print('record',V,i,np.round(v,3),[(j,round(t,6))for j,t in enumerate(r.x)if t>1e-6][:21],flush=True)
            if np.allclose(c,U.T@v):break
            c=U.T@v
if __name__=='__main__':
 import warnings
 warnings.simplefilter('ignore');np.random.seed(77)
 A=[0,1,2,4,8,5,6,9,10,15]
 for S in (A,A+[3],A+[7],A+[0],list(range(16))):
    if len(S)<16:hit(S,4)

