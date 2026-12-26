"""R15. Exact integer grids, no seed. Reuses R14 lower-envelope formula."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt,prod
Q=17*1000*420*9*(1<<40)
assert __debug__, "Use plain python3 without -O"
assert Q%3000==0 
def whole(v):
    assert v==int(v)
    return int(v)
def phi(c,l):
    J,E=whole(Q*c),whole(Q*l)
    assert (J+E)%2==0
    B=(J+E)//2
    T=Q-B
    assert 0<J<Q and abs(E)<Q and Q//2<=T<Q and 3*J+E<=2*Q
    @cache
    def lower(S):
        assert 0<=S<=3*Q
        if S<=T:return S*(J*(Q-S)-B*B)
        best=1000*Q**3
        for k in range(1,S//T+1):
            v=S*(k*Q-S)*(k*(Q-E)-S)//(k*k)
            best=min(best,v)
            # Interior light entry, larger derivative root only.
            A=2*Q-E+J*k
            D=A*A+3*(-B*B+J*(Q-2*S)-(Q-E)*Q)
            if D>=0:
                Z=(A+isqrt(D))//3
                X=S-k*Z
                if Z>=T-1 and 0<=X<=T+k:
                    v=X*(J*(Q-X)-B*B)+k*Z*(Q-Z)*(Q-Z-E)
                    best=min(best,v-200*k*Q**2)
        return best
    return lower
from pathlib import Path
import tempfile, subprocess, os
def cost(T,tau,R):
    N=512
    scale=10**10
    sl=[F(i,80) for i in (-20,-18,-16,-15,-14,-13,-12,-10,-8,-6,-4,-2,0,2,4,6,8,10,12,14,16,18,20)]+[F(i,200)for i in (-45,-44,-43,-42,-41,-40,-39,-37)]
    lines=[str(N),str(len(sl))]
    for l in sl:
        K=max(4-12*l,(16-24*l)/T)
        c=K/12
        f=phi(c,l)
        assert Q%(3*N)==0 and (4*R*Q/(3*N)).denominator==1
        thresholds=[int(1+scale*(tau+48*(2-l)/K*R**2*7/(4*F(n*n)))*64) for n in (8,16,32,64,128,256,512)]
        values=[27*scale*f(whole(4*(N+R*j)*(Q//(3*N))))//(K*Q**3) for j in range(-N,N+1)]
        assert all(abs(x)<2**55 for x in thresholds+values)
        lines.append(' '.join(map(str,thresholds+values)))
    return chr(10).join(lines)+chr(10)

def main():
    import rows
    rows.check()
    # Force the second signed graph bound with the same R14 dual.
    T=F(17,5)
    assert F(391,2000)/45<F(1,15)**2
    target=F(369,2000)
    w=(F(391,2000)-target)/(T-3)
    assert w==F(11,400)
    assert (target-3*w)/45<F(1,20)**2
    with tempfile.TemporaryDirectory()as temp:
        root=Path(__file__).resolve().parent
        exe=Path(temp)/"test"
        subprocess.run([os.getenv("CXX","c++"),"-std=c++17","-O3","-o",str(exe),str(root/"boxes.cpp")],check=True)
        for t,tau,radius in [(T,F(391,2000),F(61,75)),(F(3),target,F(81,100))]:
            for sign,R in [(1,radius),(-1,F(1))]:
                print("T",t,"target",tau,"sign",sign,"R",R,flush=True)
                subprocess.run([str(exe),str(sign)],input=cost(t,tau,R),text=True,check=True)
    delta=F(773,2000)
    Y=(F(391,200)-5*delta)*F(5,2)
    assert Y==F(9,160)>F(237,1000)**2
    A=F(1805,9)
    B=4*A-320
    assert 960<8*A and B>0
    assert 87**2>32**2*F(22,3) and 61**2>80**2*6*delta/4
    upper=A*(2*delta-10*Y)+960*Y-480*F(237,1000)+148**2/(4*B)
    print("second shell",upper)
    assert upper<0
    print("M9 <",3-target,"M10 <",6-delta)

if __name__=="__main__":main()
