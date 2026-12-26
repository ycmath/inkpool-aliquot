"""R22. One exact operator for each of the two families of tie types.

Imports only R21 coordinates.py and the standard library. D, E*sqrt(8)
and U are computed with integer numerators and a common denominator.
"""
from collections import Counter
from fractions import Fraction as F
from math import lcm
from coordinates import (flip, K, T, W, Z, covers, weights, tr, inv, dot, mm,
                         integerize, residual35, residual4, freedom)

if not __debug__:
    raise RuntimeError('enable assertions')

BOUND = F(161,200)
KAPPA = F(729,50)


def data(R):
    V = [freedom(t)[1] for t in R]
    F5 = [freedom(t)[2] for t in R]
    L,d = integerize(mm(inv(mm(V,tr(V))),V))
    assert mm(L,tr(V)) == [[d*int(i==j) for j in range(6)] for i in range(6)]
    den = d*lcm(*(residual35(t)[2] for t in T+R))
    rows = []
    for b,t in enumerate(T+R):
        r,s,n = residual35(t)
        Z4 = residual4(K if b<2 else t)
        alpha = mm(r,tr(L))
        rp = mm(alpha,V)
        ep = mm(alpha,F5)
        block = []
        scale = den//(n*d)
        for z in Z:
            D = [0]*160
            D[20*b:20*b+20] = [x*d*scale for x in r[z]]
            for i,a in enumerate(alpha[z]):
                for j,v in enumerate(V[i]):
                    D[20*(i+2)+j] -= a*v*scale
            U = [(x*d-y)*scale for x,y in zip(r[z],rp[z])]
            E = [(x*d-y)*scale for x,y in zip(s[z],ep[z])]
            assert all(dot(U,v)==0 for v in V)
            block.append((D,U,E,Z4[z]))
        rows.append(block)
    return den,rows


# Pair-polynomial coefficients, in [1,U2] order.
L0 = (145,4,47,-3,30,24,-29,-23,22,34,40,1,-23,-34,-32,1)   # /44
Q0 = (14,-11,-2,-1,-9,-3,-9,-12,11,-1,-1,-12,2,-2,-10,-6)   # /44
L1 = (36,1,4,-10,-5,-8,-4,-5,4,4,8,-9,-7,-5,2,-6)            # /8
M = (16,0,4,0,3,1,-3,-3,4,2,3,1,-3,-3,-3,-3)                     # /4


def bound(R,tight,results):
    den,rows = data(R)
    price,ell = weights(R)
    # D' = D - ((a e_0 + b e_1) tensor U)/8
    #        - sum_j k_j <U,U_j> D_j / 2048
    a,b = (0,2) if tight else (1,1)
    terms = [(1,1,5)] if tight else [(0,0,5),(1,1,5),(0,5,12),(1,8,12)]
    factor = 2048*den**2
    def shift(D,U):
        Y = [x*factor for x in D]
        for j,v in enumerate(U):
            Y[j] -= a*v*(factor//8)
            Y[20+j] -= b*v*(factor//8)
        for i,z,k in terms:
            ref,u = rows[i][z][:2]
            coef = k*dot(U,u)
            for j,x in enumerate(ref):
                Y[j] -= coef*x
        return Y
    scale2 = (den*factor)**2
    worst = max_theta = F(0)
    positives = 0
    for bidx,t in enumerate(T+R):
        D = [shift(x,u) for x,u,e,z4 in rows[bidx]]
        E = [[x*factor for x in e] for d,u,e,z4 in rows[bidx]]
        if bidx<2:
            h = dot(D[bidx],D[bidx])
            theta = F(dot(E[bidx],E[bidx]),8*h)
            assert 0 <= theta < 1
            max_theta = max(max_theta,theta)
        for z in Z:
            if bidx<2:
                m = dot(D[bidx],D[z])
                err = [x*h-y*m for x,y in zip(E[z],E[bidx])]
                fifth = F(dot(err,err),8*scale2*h*h)/(1-theta)
            else:
                fifth = F(dot(E[z],E[z]),8*scale2)
            norm = F(dot(D[z],D[z]),scale2)+fifth+rows[bidx][z][3]
            p,w,q = price[bidx][z],ell[bidx][z],F(0)
            if tight:
                if bidx==0:
                    w,q = F(dot(W[z],L0),44),F(dot(W[z],Q0),44)
                    if z==0:
                        assert not any(rows[0][0][1])
                        assert p==F(40,9) and norm==288 and fifth==0
                        assert F(dot(E[z],E[z]),8*scale2)==64
                if bidx==1:
                    w = F(dot(W[z],L1),8)
            else:
                p += F(int(z in K)-int(bidx<2),8)
                if bidx<2:
                    w = F(dot(W[flip(z) if bidx else z],M),4)
            if z in t:
                assert p == w == q == norm == 0
                continue
            assert p>0 and w>0 and norm>=0
            for c in ([1,-15] if tight and bidx==0 and z!=0 else [1]):
                v = 2*p-w-c*q
                assert v>0
                rate = norm/(KAPPA*w*v)
                assert rate < BOUND, (R,tight,bidx,z,c,rate)
                key = min(2,bidx),c
                results[key] = max(results.get(key,F(0)),rate)
                worst = max(worst,rate)
                positives += 1
    assert positives == (248 if tight else 222)
    return worst,max_theta


def main():
    count = Counter()
    worst = {True:{},False:{}}
    theta = {True:F(0),False:F(0)}
    for R in covers(set(Z)-set(K)):
        axes = {k for k in (1,2,4,8,16,31) if all((t[0]^k) not in t for t in R)}
        if axes == {2,8}:
            count['reflected'] += 1
            continue
        tight = axes == {2,4}
        count[tight] += 1
        v,t = bound(R,tight,worst[tight])
        theta[tight] = max(theta[tight],t)
    assert (count[True],count[False],count['reflected']) == (10,64,10)
    assert BOUND < F(199,246) < F(13,16)
    print('Direct tilings 10 + 64, reflected tilings',count['reflected'])
    print('Direct atoms',74*256,'strict off-support tests',10*248+64*222)
    for tight in (True,False):
        print('Tight' if tight else 'Nontight','max theta',theta[tight])
        for k,r in sorted(worst[tight].items()):print('group',k,r)
        print('Uniform maximum',max(worst[tight].values()))
    print('PASS')


if __name__ == '__main__':
    main()
