"""Integer and rational certificate for the three-background switching theorem.
Run python3 switch3.py > fresh.json with assertions enabled.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, perm
from collections import Counter
import json

def weights(M,t):
    """M=m-5 and t=m-6-h, where h is the number of previous copies."""
    r=Q(6*t*(M+4),(M-1)*(t+5)) if M>=2 else Q(0)
    r4=r*Q(10*(t-1)*(M+5),3*(M-2)*(t+6)) if M>=3 else Q(0)
    T2=Q(M*(M+4)*(t+2),t+5)
    T3=T2*Q(6*(t+1)*(M+5),M*(t+6))
    return r,r4,T2,T3

def check_ratios():
    def K(b,h,j):
        return (b-h+1)*Q(perm(b+j,h)*perm(b-j,h),perm(b,h)**2)
    def L(b,h,j):
        return K(b,h+2,j)-2*K(b,h+1,j)+K(b,h,j)
    count=0
    for M in range(1,40):
        b=M+1
        for t in range(M):
            h=M-1-t
            r,r4,T2,T3=weights(M,t)
            l=L(b,h,2)
            assert l>0
            for j,z in [(3,r),(4,r4)]:
                if j<=b:
                    assert L(b,h,j)==l*z
                    count+=1
            for j,z in [(2,T2),(3,T3)]:
                assert (b+1)**2*L(b+1,h,j)==l*z
                count+=1
    return count

def limits(a):return sorted(set((max(0,a-3),min(3,a))))

def small_cases():
    counts=Counter()
    failures=[]
    minimum=None
    for M in range(1,8):
        m=M+5
        for t in range(M):
            r,r4,T2,T3=weights(M,t)
            for d in range(m//2+1):
                def g(u):return u*(M+1-u)
                U={}
                for a in range(6):
                    u=d-a
                    if not 0<=u<=M: continue
                    for c in range(min(d,1)+1):
                        v=d-c
                        assert 0<=v<=M+4
                        w=(M-u)*(M+4-v)+u*v+r*u*(M-u)-T2
                        l=max(0,a-3)
                        q=max(0,2-a)
                        grant=l*g(u+1)+q*g(u)+(2-l-q)*min(g(u),g(u+1))
                        U[a,c]=w+Q(M+4,2*(M+1))*grant
                        counts["before_repair_negative"]+=U[a,c]<0
                V=dict(U)
                for (a,c),value in U.items():
                    if value>=0:continue
                    u=d-a
                    assert M>=2
                    if u==0:
                        assert a>=4
                        V[a-1,c]+=Q(6-a,(a-3)*M)*value
                    else:
                        assert u==M and a<=1
                        V[a+1,c]+=Q(a+1,(2-a)*M)*value
                    V[a,c]-=value
                counts["level2_states"]+=len(V)
                assert min(V.values())>=0
                for a in range(7):
                    u=d-a
                    if not 0<=u<=M-1:continue
                    n2=d*(m-d)
                    n3=(M-1-u)*(m-d)+u*d
                    n4=u*(M-1-u)
                    w=n2+r*n3+r4*n4-T3
                    for j0,j1 in product(limits(a),repeat=2):
                        credit=0
                        for c,j in enumerate((j0,j1)):
                            multiplicity=d if c else m-d
                            if not multiplicity:continue
                            if j:credit+=multiplicity*j*V[a-1,c]
                            if 3-j:credit+=multiplicity*(3-j)*V[a,c]
                        score=w+Q(credit,M)
                        counts["level3_endpoint_tests"]+=1
                        if score<0:
                            assert (M,t,d,a)==(1,0,3,3)
                            failures.append([M,t,d,a,j0,j1,str(score)])
                        else:
                            minimum=score if minimum is None else min(minimum,score)
    assert failures
    # At m=6,d=3 all level-two states have nonnegative raw weight.
    for c in range(2):
        for u in range(2):
            assert (1-u)*(5-3+c)+u*(3-c)-2==(u!=c)
    # Count a lower bound on successful two-step switches in that instance.
    minimum_paths=min(i*(6-j)+j*(6-i)-6 for i in range(1,6) for j in range(1,6))
    assert minimum_paths==4 and 6*minimum_paths>=12
    return {"counts":dict(counts),"minimum_after_excluding_special":str(minimum),
            "coarse_failures_before_two_step":failures,
            "minimum_paths_per_ordered_pair_special":minimum_paths}

def polynomial(M,t,u,a,j0,j1):
    """2(M+1)M * (M−1)(M−2)(t+5)(t+6) times the coarse level-three bound."""
    d=a+u
    den=(M-1)*(M-2)*(t+5)*(t+6)
    r=6*t*(M+4)*(M-2)*(t+6)
    T2=M*(M+4)*(t+2)*(M-2)*(M-1)*(t+6)
    T3=6*(t+1)*(M+5)*(M+4)*(t+2)*(M-2)*(M-1)
    r4=20*t*(M+4)*(t-1)*(M+5)
    def low(p,c):
        v=d-c
        y=d-p
        w=((M-y)*(M+4-v)+y*v-2)*den+r*y*(M-y)-T2
        l=max(p-3,0)
        q=max(2-p,0)
        grant=2*y*(M+1-y)+l*(M-2*y)-(2-l-q)*max(5-2*p,0)
        return w*2*(M+1)+grant*(M+4)*den
    n2=d*(M+5-d)
    n3=(M-1-u)*(M+5-d)+u*d
    n4=u*(M-1-u)
    w3=n2*den+r*n3+r4*n4-T3
    credit=0
    for c,j in enumerate((j0,j1)):
        credit+=(j*low(a-1,c)+(3-j)*low(a,c))*(d if c else M+5-d)
    return w3*M*2*(M+1)+credit

def transformed(M,a,j0,j1):
    # Substitute u=(M+5-2a)V/(2(1+V)) and t=(M-1)W/(1+W).
    # Clear denominators with 48(1+V)^3(1+W)^2.
    S=M+5-2*a
    def row(t):
        z=[polynomial(M,t,i,a,j0,j1) for i in range(4)]
        c=[6*z[0],2*z[3]-9*z[2]+18*z[1]-11*z[0],
           3*(2*z[0]-5*z[1]+4*z[2]-z[3]),z[3]-3*z[2]+3*z[1]-z[0]]
        return [sum(c[i]*2**(3-i)*S**i*comb(3-i,k-i) for i in range(k+1)) for k in range(4)]
    left,right,at1=row(0),row(M-1),row(1)
    mid=[]
    for l,r,z in zip(left,right,at1):
        q,rem=divmod((M-1)**2*(z-l)-(r-l),M-2)
        assert rem==0
        mid.append(2*l+q)
    # Sanity check an interior value in transformed coordinates.
    v,w=2,3
    full=sum(v**j*w**i*z for i,L in enumerate([left,mid,right]) for j,z in enumerate(L))
    assert full==48*(1+v)**3*(1+w)**2*polynomial(M,Q(w*(M-1),1+w),Q(v*S,2*(1+v)),a,j0,j1)
    return left+mid+right

def large_cases():
    stats=[]
    for a in range(7):
        for j0,j1 in product(limits(a),repeat=2):
            # Degree in M at most eight. Extra zero difference as a check.
            vals=[transformed(M,a,j0,j1) for M in range(8,18)]
            co=[]
            for k in range(9):
                co.extend(vals[0])
                vals=[[z-u for u,z in zip(x,y)] for x,y in zip(vals,vals[1:])]
            assert not any(vals[0])
            assert min(co)>=0
            stats.append({"a":a,"j0":j0,"j1":j1,"count":len(co),
                          "positive":sum(z>0 for z in co),"minimum":min(co),
                          "minimum_nonzero":min(z for z in co if z)})
    return {"polynomials":len(stats),"total_coefficients":sum(s["count"] for s in stats),
            "minimum":min(s["minimum"] for s in stats),"details":stats}

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run with assertions enabled")
    result={"config":{"seed":None,"arithmetic":"exact integers and fractions",
                      "small_M":[1,7],"large_M_start":8,"output":"switch3.json"},
            "ratio_sanity":check_ratios(),"small":small_cases(),"large":large_cases()}
    print(json.dumps(result,indent=2))
