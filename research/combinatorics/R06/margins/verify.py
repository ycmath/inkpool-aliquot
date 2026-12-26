"""Exact test of the margin law. Integer slot DP. No orbit reduction, no seed."""
from itertools import combinations_with_replacement
from math import factorial
from collections import Counter
import json

def sgn(x,i):
    return 1-2*((x>>i)&1)

def family(s,parity):
    return tuple(w for w in range(1<<s) if w.bit_count()%2==parity)

def stats(s,words):
    # Each color can fill at most one still-empty slot. All copies are distinct.
    f=[0]*(1<<(2*s)); f[0]=1
    h=[0]*(1<<s); h[0]=1
    for w in words:
        slots=sum(1<<(2*i+((w>>i)&1)) for i in range(s))
        for j in range(len(f)-2,-1,-1):
            if f[j]:
                rem=slots&~j
                while rem:
                    v=rem&-rem; rem-=v
                    f[j+v]+=f[j]
        for j in range(len(h)-1,0,-1):
            rem=j
            while rem:
                v=rem&-rem; rem-=v
                h[j]+=h[j-v]*sgn(w,v.bit_length()-1)
    return f[-1],h[-1]

def test(s,X,q=1):
    p=X+family(s,0)*q
    n=X+family(s,1)*q
    for i in range(s):
        assert Counter(w&~(1<<i) for w in p)==Counter(w&~(1<<i) for w in n)
    fp,hp=stats(s,p); fn,hn=stats(s,n); hx=stats(s,X)[1]
    g=q*factorial(s-1)
    assert fp-fn==-g*hx
    assert hp+hn==2*hx and hp-hn==(-1)**(s-1)*(1<<s)*g
    assert (fp-fn)*(2<<s)==(-1)**s*(hp*hp-hn*hn)
    return dict(s=s,q=q,n=len(p),common=list(X),H_X=hx,H_plus=hp,H_minus=hn,
                F_plus=fp,F_minus=fn,gap=fp-fn)

def example(s):
    if s%2==0: return (0,(1<<s)-1)*(s//2)
    abc=(0,3,5,6)+(0,7)*((s-3)//2)
    return tuple((w%2)*((1<<(s-2))-1)+(w//2)*(1<<(s-2)) for w in abc)

def main():
    out=[]
    for s,cap in [(2,10),(3,8),(4,6),(5,4)]:
        for r in range(0,cap+1,2):
            val=[]
            for x in combinations_with_replacement(range(1<<s),r):
                if not all(sum(sgn(w,i) for w in x)==0 for i in range(s)): continue
                val.append(test(s,x)['gap'])
            out.append(dict(s=s,common_size=r,balanced_histograms=len(val),different=sum(v!=0 for v in val),
                            max_abs_gap=max(map(abs,val))))
            if r<=s+1: assert any(val)==(r>=s)
    witnesses=[]
    for s in range(2,7):
        w=test(s,example(s))
        assert w['n']==(1<<(s-1))+2*((s+1)//2)
        assert abs(w['H_X'])==(factorial(s) if s%2==0 else 8*factorial(s-2))
        witnesses.append(w)
    curvature=[]
    for s in range(2,7):
        u=test(s,family(s,0))
        v=test(s,family(s,1))
        assert u['F_minus']==v['F_plus']
        assert u['gap']==-v['gap']==(-1)**s*(1<<(s-1))*factorial(s-1)**2
        curvature.append((s,u['F_plus'],u['F_minus'],v['F_minus'],u['gap']))
    stress=[]
    for s in range(2,6):
        for q in [1,2,3]:
            x=tuple((i*i+2*i+q)%(1<<s) for i in range(s+3))
            stress.append(test(s,x,q))
    print(json.dumps(dict(histogram_checks=out,total=sum(v['balanced_histograms'] for v in out),
        minimum_witnesses=witnesses,curvature_s_2even_mixed_2odd_delta=curvature,
        additional_checks=stress),indent=2,sort_keys=True))
if __name__=='__main__': main()
