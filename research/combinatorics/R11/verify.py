"""Exact verification of R11 with Python 3.10+, independent of any optimizer."""
from fractions import Fraction as Q
from math import comb,prod
from itertools import product, combinations
from pathlib import Path
import csv,json,sys
if not __debug__:raise RuntimeError("Re-run without -O")
root=Path(__file__).resolve().parent
out=Path(sys.argv[1]);out.mkdir(exist_ok=True,parents=True)
def write(name,header,rows):
    with (out/(name+'.csv')).open('w',newline='',encoding='utf8') as f:
        c=csv.writer(f,lineterminator='\n')
        c.writerow(header.split());c.writerows(rows)
def K(n,i,x):
    return Q(sum((-1)**k*comb(x,k)*comb(n-x,i-k) for k in range(i+1)),comb(n,i))
def dot(v,w):return sum(a*b for a,b in zip(v,w,strict=True))
def index(ns):return list(product(*(range(z+1) for z in ns)))
def values(rows,domain,positive=False):
    a={tuple(r[:-1]):Q(r[-1]) for r in rows}
    assert len(a)==len(rows) and set(a)<=set(domain)
    if positive:assert all(v>=0 for v in a.values())
    return [a.get(x,Q(0)) for x in domain]
def matrixrow(ns,idx,shifts):
    return [prod(K(n,i,x) for n,i,x in zip(ns,idx,z))for z in shifts]
def optimum(A,b,c,x,y):
    assert all(v>=0 for v in x) and len(A)==len(b)==len(y)
    assert [dot(row,x) for row in A]==b
    assert all(dot(col,y)<=ci for col,ci in zip(zip(*A),c,strict=True))
    assert dot(b,y)==dot(c,x)
    return dot(c,x)

mass={};single=[]
for line in (root/'stencils.jsonl').read_text().splitlines():
    z=json.loads(line);n,t=z['n'],z['t'];ns=t,n-t
    shifts=[u for u in index(ns) if u[0]%2]
    ind=[(i,j) for i,j in index(ns) if 1<=i+j<=4 and t-i+j>4]
    x=values(z['K'],shifts,True);y=values(z['dual'],ind)
    A=[matrixrow(ns,a,shifts) for a in ind]
    q=optimum(A,[1]*len(ind),[1]*len(shifts),x,y)
    assert q==(11 if n==9 or t<=6 else 15)
    mass[n,t]=q
    sq=sum(comb(t,i)*comb(n-t,j)*(1-dot(matrixrow(ns,(i,j),shifts),x))**2
           for i,j in index(ns) if i+j==5)
    if n==9:
        assert sq<=504 and (10*Q(1415,1000)+Q(22450,1000))<37
        assert Q(1415,1000)**2>2 and Q(22450,1000)**2>504
    else:assert sq<(54-2*(q-1))**2 and (t!=5 or sq<27**2)
    single.append((n,t,q,sq,len(ind),len(shifts)))
assert len(mass)==len(single)==11
write('single','n t min_mass squared_error constraints shifts',single)
allpairs={};pairrows=[]
for line in (root/'pairs.jsonl').read_text().splitlines():
    z=json.loads(line);n,t,r,i,kind=[z[k] for k in ('n','t','r','i','kind')]
    ns=[i,t-i,r-i,n-t-r+i];idx=index(ns)
    shifts=[u for u in idx if (u[0]+u[1])%2 and (kind!='aware' or (u[0]+u[2])%2==0)]
    ind=[u for u in idx if 1<=sum(u)<=4 and t+sum(u)-2*(u[0]+u[1])>4 and
         (kind!='aware' or t+r-2*i+sum(u)-2*(u[1]+u[2])>4)]
    A=[matrixrow(ns,a,shifts) for a in ind];b=[1]*len(ind)
    x=values(z['K'],shifts,True);y=values(z['dual'],ind)
    if kind=='min':
        A.append([1]*len(shifts));b.append(mass[n,t]);y.append(Q(z['mu']))
    else:assert Q(z['mu'])==0
    d=[(u[0]+u[2])%2 for u in shifts]
    c=[1]*len(d) if kind=='aware' else d
    opt=optimum(A,b,c,x,y)
    key=n,t,r,i
    assert kind not in allpairs.setdefault(key,{})
    allpairs[key][kind]=opt,sum(x),Q(z['mu'])
    if t==r==5 and kind=='free':assert opt==[0,3,1][i]
    if kind=='aware':assert dot(d,x)==0
for n in (9,10):
    for t in range(5,n+1):
        for r in range(5,n+1):
            for i in range(max(0,t+r-n),min(t,r)+1):
                if t+r-2*i<5:continue
                a=allpairs[n,t,r,i]
                pairrows.append((n,t,r,i,t+r-2*i,mass[n,t],a['min'][0],a['free'][0],a['free'][1],a['aware'][0]))
assert len(pairrows)==len(allpairs)==47
assert allpairs[9,5,5,2]['min']==(Q(9,4),11,Q(-5,8))
assert allpairs[9,5,5,2]['free'][:2]==(1,13)
assert [allpairs[9,5,5,i]['aware'][0] for i in (1,2)]==[4,4]
write('pairs','n t r overlap xor_size q_min d_at_q_min d_free q_at_free_witness q_aware',pairrows)


# Every tested monomial uses at most four outside coordinates.
for i in range(3):
    ns=[i,5-i,5-i,4]
    C={(a,b,c,j)for a,b,c,j in index(ns) if 1<=a+b+c+j<=4 and a+b<=c+j}
    H={(a,b,c,j) for a,b,c,j in C if (a,5-i-b,5-i-c,j) in C}
    G={(a,b,c,j) for a,b,c,j in C if (i-a,b,5-i-c,j) in C}
    if i==0:assert not H
    if i==1:
        assert H=={(0,2,2,0)} and {(0,0,2,0),(1,0,2,0)}<=G
        for x,y,z in product(range(2),range(5),range(5)):
            if (x+y)%2==(x+z)%2==1:
                assert (3*K(4,2,y)+(-1)**x-1)*K(4,2,z)<=1
    if i==2:assert (0,1,1,0) in H
    for a,b,c,j in H|G:
        if i==0:v=0
        if i==1:
            v=3*(-1)**a*(j==0)*(Q((b%2==0)*(c%2==0),4)+Q(3,4)*K(4,b,2)*K(4,c,2))
        if i==2:v=(-1)**(a//2)*(a!=1)*((a//2+b+c+j)%2==0)
        assert v==int((a,b,c,j) in H)
    print("overlap",i,"H",sorted(H),"G",sorted(G))
steps=[]
for i,q,d in [(1,11,Q(3)),(2,11,Q(9,4)),(2,13,Q(1)),(0,11,Q(0))]:
    for v in [Q(1,2),Q(1,1000000)]:
        x=v
        for k in range(21):
            gain=d*d;h=(q-1)*(d+1)
            closed=gain**k*v/(1+h*v*sum(gain**j for j in range(k)))
            assert x==closed
            steps.append((i,q,d,v,k,x,1+(1-2*x)**2))
            for _ in range(2):x=d*x/(1+(q-1)*x)
write('dynamics','overlap q d initial cycles violation V5',steps)

S=Q(16,3);R=Q(1,135);ell=Q(2,45);polys=[]
for n,a,c,delta in [(9,Q(1,2),Q(5,18),Q(2,25)),(10,Q(2,5),Q(7,20),Q(9,100))]:
    N=n+1;gamma=22-2*n;L=12//gamma;C=2*L
    assert Q(2**(N-5),C)==S
    p2=1-Q(comb(N-2,2),comb(N,2));p4=Q(6,comb(N,2))
    beta=Q(5,comb(N,4))/p4;w=Q(10,comb(N,2))-beta*p2
    lam=w+beta
    assert w>=0 and lam==Q(30,N*(N-1))
    # Check diameters of representative Bessel families (permutations carry the others).
    for m,h,js in [(N,0,(2,)),(N,2,(2,4)),(10,0,(0,1,2)),(10,1,(0,1,2,3))]:
        family=[set(I) for j in js for I in combinations(range(m),j) if len(set(I)^set(range(h)))<=2]
        assert all(len(I^J)<=4 for I in family for J in family)
    p=Q(7,36)
    u=[4,4,16] if n==9 else [16*Q(10,3)/(1-p),16*Q(5)/(1+4*p),64,64]
    alpha=a+(1-a)*lam
    ct=[2*t-n-(12-n)*(-1)**t for t in range(7,n+1)]
    b=[Q(2*v,gamma)-2*(t%2) for t,v in enumerate(ct,7)]
    costs=[2*c*C]+[gamma*(alpha*x-ell*C*y)/z+(1-alpha)*gamma**2*delta*y*y/z**2 for x,y,z in zip(u,b,ct)]
    bound=R*C*C/max(costs)
    assert (n==9 and bound==delta and costs[0]>max(costs[1:])) or (n==10 and bound>delta)
    print('bound',n,lam,alpha,ct,list(map(str,b)),list(map(str,costs)),bound)
    lo=(c+ell-2*(1-a)/9)/(2*a); hi=(c+ell+2*(1-a)/15)/(2*a)
    assert 0<lo<hi<1
    for k in range(1,int(S/(1-hi))+1):
        X=min(max(1-lo,(4*a+4*(1-a)/9-2*ell)/(6*a)),S-k*(1-hi),S/(k+1))
        def P(x):
            z=1-(S-x)/k;r=x/S
            return 4*(a+(1-a)*r)*(z*z-ell*z-R+r*c*(1-x-z))-r*(2*z-ell-c)**2
        f,g,h,j=[P(X*t/3) for t in range(4)]
        v,w=27*g-8*f-j,27*h-f-8*j
        B=[f,(2*v-w)/18,(2*w-v)/18,j]
        assert X>0 and min(B)>=0 and min(B[1:])>0 and (B[0]==0)==(k in (5,6))
        for t in (Q(1,5),Q(2,7),Q(1,2),Q(4,5)):
            assert P(X*t)==sum(B[d]*comb(3,d)*t**d*(1-t)**(3-d) for d in range(4))
        polys.append((n,k,X,*B))
assert len(polys)==21
write('bernstein','n k X B0 B1 B2 B3',polys)
print("OK: 11 single and 141 paired primal-dual equalities, 21 cubic polynomials, 168 trajectory records.")

