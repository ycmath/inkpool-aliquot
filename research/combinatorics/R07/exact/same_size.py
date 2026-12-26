"""Two settings on the SAME 47 rows. Direct count and an exterior prediction."""
from distinct import check_structure,C,fac,end_count,Counter,product,plain
from functools import cache
from scaling import count
import json
assert __debug__
a=6;b=38;m=47;k=3

def build(r):
    v=m-1-r
    # Cell 0=++,1=+- private C,2=-+,3=--,4=-+ private A,5=-- private C
    y=[]
    for core in product((1,-1),repeat=3):
        for t in [1,-1]:
            y.append((core,(t,)*a,(1,)*b,0 if t>0 else 2,t*core[0]*core[1]*core[2]))
    for t,n in [(0,r-8),(1,v),(2,v-8-a),(3,r+2-b+v),(4,a),(5,b-v)]:
        assert n>=0 and n%2==0
        for j in range(n):
            core=(1-2*(j%2),)*3
            A=tuple(1 if t in (0,1) or (t==4 and i==j) else -1 for i in range(a))
            B=tuple(1 if t in (0,2,4) or (t==1 and i==j) or (t==5 and i==j+v) else -1 for i in range(b))
            y.append((core,A,B,t,0))
    return y

@cache
def rest(u,v,w,z,t,q):
    # v and q are the two remaining parts of the C private pool.
    assert u+v+w+z+t+q==2*(a+b)
    s=0
    for p in range(t+1):
        for i in range(p+1):
            f,g=a-i,a-p+i
            base=(-1)**(p-i)*C(t,p)*C(p,i)*fac(f)*fac(g)
            for x in range(f+1):
                for y in range(g+1):
                    jump=b-u-w-t+p+x+y
                    part=base*C(u,x)*C(w+t-p,y)*C(v,f-x)
                    if part:
                        for l in range(g-y+1):
                            s+=part*C(q,l)*C(z,g-y-l)*end_count(b,v-f+x+q-l,jump)
    return s

def direct(colors,step):
    dp={(0,(0,)*6):1}
    totals=[0]*6
    for core,_,_,t,sign in colors:
        for _ in range(1+step*sign):
            totals[t]+=1
            options=sum(1<<(2*i+(v<0)) for i,v in enumerate(core))
            nxt=dp.copy()
            for (used,counts),val in dp.items():
                rem=options&~used
                if rem:
                    new=counts[:t]+(counts[t]+1,)+counts[t+1:]
                    while rem:
                        z=rem&-rem; rem-=z
                        key=used|z,new
                        nxt[key]=nxt.get(key,0)+val
            dp=nxt
    return sum(val*rest(*(x-y for x,y in zip(totals,counts))) for (mask,counts),val in dp.items() if mask==63)

def independent(u,v,w,z,t,q):
    # Select all the private switches that contribute their correction term.
    # Sum over the split of C switches between the two base cells.
    s=0
    for p in range(t+1):
        for h in range(v+1):
            for j in range(q+1):
                T=h+j
                pref=C(t,p)*C(v,h)*C(q,j)
                table=u,v-h,w+t-p,z+q-j
                for l in range(p+1):
                    for i in range(T+1):
                        s+=pref*C(p,l)*C(T,i)*(-1)**(p+T-l-i)*plain(table,a-l,a-p+l,b-i,b-T+i)
    return s

def run(r):
    colors=build(r)
    support=check_structure(colors,m)
    F=[direct(colors,step) for step in (-1,0,1)]
    v=m-1-r
    W=[]
    for h in (-3,0,3):
        args=r-k+h,v,v-k-h-a,r+2-b+v,a,b-v
        w=rest(*args)
        assert w==count(k,m,r,h)==independent(*args)
        W.append(w)
    change=-16*(W[0]+W[2]-2*W[1])
    assert F[0]==F[2]==F[1]+change and (change<0)==(r==8)
    return dict(m=m,r=r,support=support,F=F,W=W,triple_histograms=C(m,3),
                endpoint_change=change,direction='decrease' if change<0 else 'increase')
if __name__=='__main__':print(json.dumps([run(r) for r in (8,24)],indent=2))
