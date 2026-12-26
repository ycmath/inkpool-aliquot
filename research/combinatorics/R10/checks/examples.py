"""Independent direct counts. Numerical examples do not prove an infinite range."""
from math import prod, factorial, comb
from itertools import combinations
from fractions import Fraction as F
import sys,json,subprocess

def chi(S,x):
    return (-1)**((S&x).bit_count())
def ff(m,k):
    return prod(m-i for i in range(k))
def rise(m,k):
    return prod(m+i for i in range(k))
def Q(l,m):
    if not l:return 1
    return -2*m*sum(comb(l-1,k-1)*factorial(2*k-1)*Q(l-k,m) for k in range(1,l+1))
def H(t,k,m):
    return sum(comb(k,i)*comb(k-i,j)*rise(t,2*i)*rise(t,2*j)*Q(k-i-j,m)
               for i in range(k+1) for j in range(k-i+1))
def B(t,r,m):
    return sum(comb(r,k)*F(-1,4)**k*H(t,k,m)*ff(m-t-k,r-k)*
               ff(m-t-k-F(1,2),r-k) for k in range(r+1))
def variable(s,m,n):
    v=[F(sum(a*chi(z,x) for x,a in enumerate(n)),2*m) for z in range(1<<s)]
    assert all(not v[k] for k in range(1,len(v)) if k.bit_count()<=4)
    V={t:sum(v[j]**2 for j in range(len(v)) if j.bit_count()==t) for t in range(5,s+1)}
    total=sum(B(t,s-t,m)*V[t]*F((-1)**t*factorial(t-1)**2,2**(t-1)) for t in V)
    pairs=[i for i in range(len(v)) if i.bit_count()==5 and v[i]]
    U=sum(v[i]*v[j]*v[i^j] for i,j in combinations(pairs,2) if (i^j).bit_count()==6)
    var=m*m*(total-2160*m*U)
    return var,dict(V={k:str(z) for k,z in V.items()},U=str(U))
cases=[]
for s in range(5,9):
    full=(1<<s)-1
    m=1<<(s-1)
    def use(label,rule):
        h=[rule(x) for x in range(1<<s)]
        assert sum(h)==2*m and min(h)>=0
        cases.append((s,m,label,h))
    use('uniform',lambda x:1)
    for t in range(5,s+1):
        use('parity'+str(t),lambda x:1+chi((1<<t)-1,x))
    if s==7:
        use('selector',lambda x:1+chi(full,x)*(chi(3,x)+chi(9,x)+chi(6,x)-chi(12,x))//2)
    if s==8:
        use('two_parities',lambda x:(1+chi(31,x))*(1+chi(227,x)))
        use('selector',lambda x:1+chi(127,x)*(chi(3,x)+chi(9,x)+chi(6,x)-chi(12,x))//2)
payload=''.join(' '.join(map(str,(s,m,*n)))+'\n' for s,m,_,n in cases)
answers=list(map(int,subprocess.run([sys.argv[1]],input=payload,text=True,check=True,capture_output=True).stdout.split()))
assert len(answers)==len(cases)
out=[]
for (s,m,name,n),count in zip(cases,answers):
    if name=='uniform':base=count
    var,v=variable(s,m,n)
    assert count-base==var,(s,m,name,count-base,var)
    if s==5 and name=='parity5':assert base-count==36*m*m
    out.append(dict(rows=s,half_size=m,rule=name,F=count,difference=count-base,**v))
print(json.dumps(dict(seed=None,method='direct injection DP',tests=out),indent=2))

