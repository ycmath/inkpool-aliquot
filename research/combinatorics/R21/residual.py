"""Exact rational residual certificate for ten normalized tilings.
Standard Python 3.10+.
"""
from fractions import Fraction as F
from coordinates import covers,Z,K,T,W,weights,freedom,residual35,residual4,tr,mm,dot,inv,integerize
if not __debug__:raise RuntimeError("enable assertions")

EL0=(83,5,21,-10,23,13,-17,-11,10,23,14,7,-17,-15,-20,-5)
Q0=(5,-3,-1,-2,-2,0,-2,-2,2,-1,0,-4,1,-2,-2,-3)
EL1=(36,1,4,-10,-5,-8,-4,-5,4,4,8,-9,-7,-5,2,-6)
def active(r,k):return all((t[0]^k) not in t for t in r)

def enumerate_cases(mu=F(3,4)):
    for case,R in enumerate(covers(set(Z)-set(K))):
        if not(active(R,2) and active(R,4)):continue
        V=[freedom(t)[1]for t in R]
        F5=[freedom(t)[2]for t in R]
        L,d=integerize(mm(inv(mm(V,tr(V))),V))
        assert mm(L,tr(V))==[[d*int(i==j)for j in range(6)] for i in range(6)]
        cost,ell=weights(R)
        for b,t in enumerate(T+R):
            r,s,n=residual35(t)
            z4=residual4(K if b<2 else t)
            alpha=mm(r,tr(L))
            scale=(n*d)**2
            off=mm(alpha,F5)
            E=[[w*d-x for w,x in zip(sr,fr)]for sr,fr in zip(s,off)]
            rv=mm(alpha,V)
            perp=[[w*d-x for w,x in zip(sr,fr)]for sr,fr in zip(r,rv)]
            # D_bz := old D_bz - mu (e_1 tensor (I-VJ) r3_bz).
            delta=mu**2-2*mu*int(b==1)
            def DD(i,j):
                h=d*d*dot(r[i],r[j])+4*dot(alpha[i],alpha[j])
                if b>=2:
                    h-=d*(alpha[i][b-2]*dot(r[j],V[b-2])+alpha[j][b-2]*dot(r[i],V[b-2]))
                return h+delta*dot(perp[i],perp[j])
            if b<2:
                h=DD(b,b)
                ratio=F(dot(E[b],E[b]),8*h)
                assert 0<=ratio<1
            for z in Z:
                if b<2:
                    mixed=DD(b,z)
                    err=[x*h-y*mixed for x,y in zip(E[z],E[b])]
                    fifth=F(dot(err,err),8*scale*h*h)/(1-ratio)
                else:
                    fifth=F(dot(E[z],E[z]),8*scale)
                full=F(DD(z,z),scale)+z4[z]+fifth
                price=cost[b][z]
                if b==0:
                    u=F(dot(W[z],EL0),24)
                    q=F(dot(W[z],Q0),24)
                elif b==1:
                    u=F(dot(W[z],EL1),8)
                    q=F(0)
                else:
                    u=ell[b][z]
                    q=F(0)
                if z in t:
                    assert price==u==q==full==0
                    continue
                assert price>0 and u>0 and full>=0
                if b==z==0:
                    assert F(DD(z,z),scale)==288 and z4[z]==0
                    assert F(dot(E[z],E[z]),8*scale)==64 and dot(perp[z],perp[z])==0
                yield case,b,z,price,u,q,full

def main():
    best={};count=0;seen=set()
    for case,b,z,p,u,q,full in enumerate_cases():
        seen.add(case)
        for factor in ([1,-15] if b==0 and z!=0 else [1]):
            v=2*p-u-factor*q
            assert v>0
            ratio=full/(F(729,50)*u*v)
            assert ratio<F(7,8),(case,b,z,factor,float(ratio))
            key=(min(2,b),factor)
            best[key]=max(best.get(key,F(0)),ratio)
            count+=1
    assert len(seen)==10 and max(best.values())==F(51706000,59108049)
    assert count==10*(2*27+6*28+26)
    print('ten tilings, strict checks',count)
    for k,r in sorted(best.items()):
        print('group',k,'maximum',r)
    print('PASS')
if __name__=='__main__':main()
