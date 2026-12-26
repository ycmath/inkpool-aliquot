"""R22A. Check the filtration, rank intervals, integer ranks, and detours.
No boundary-matrix black box. Uses the interval lemma proved in the text.
"""
from fractions import Fraction as F
from math import comb, factorial
from coordinates import P, S, Z, score

if not __debug__:
    raise RuntimeError('enable assertions')


def level(m,k):
    t = F(7*k,32+7*m)
    assert abs(t)<1 and 144*t == 7*(k+(16-m)*t)
    height = (m+(16-m)*t*t)/16-F(7,9)*((k+(16-m)*t)/16)**2
    assert height == (m-k*t)/16
    return height


def count(j,p):
    # j free coordinates, p fixed positive positions
    return comb(16,j)*comb(16-j,p)


def core(a,j):
    # j-skeleton on ranks a,...,16-a
    return [sum(count(d,p) for p in range(a,17-a-d)) if d<=j else 0
            for d in range(4)]


def profile():
    critical = sorted({level(m,k) for m in range(17)
                        for k in range(-m,m+1,2) if level(m,k)>=F(161,200)},reverse=True)
    assert len(critical)==12
    print('level, ranges of lowest ranks (vertices/edges/squares/cubes), reduced b0 b1 b2 b3')
    expected = [
        (12869,0,0,0), (35749,0,0,0), (51765,0,0,0),
        (16016,170171,0,0), (0,314315,0,0), (8736,314315,0,0),
        (8736,144144,241669,0), (8736,0,818245,0),
        (0,87360,818245,0), (0,0,1211365,0),
        (0,0,393120,1103675), (3640,0,393120,1103675)]
    for lam,target in zip(critical,expected,strict=True):
        rows = {}
        for j in range(17):
            p = [q for q in range(17-j) if level(16-j,2*q-16+j)>=lam]
            if not p:
                continue
            assert p==list(range(p[0],17-p[0]-j)) and j<=3
            rows[j]=p
        cells = [sum(count(j,p) for p in rows.get(j,[])) for j in range(4)]
        ranks = [1]
        for j in range(1,4):
            # Boundary of the j-faces: within their own rank interval the
            # j-skeleton has zero reduced homology in all smaller degrees.
            if j in rows:
                c=core(rows[j][0],j)
                assert c[j]==cells[j]
                r=1
                for d in range(j):
                    r=c[d]-r
                assert r>=0
                ranks.append(r)
            else:
                ranks.append(0)
        ranks.append(0)
        betti=tuple(cells[j]-ranks[j]-ranks[j+1] for j in range(4))
        assert betti==target and rows[0]
        # Nesting ensures a free complement in integral homology.
        assert all(rows[j][0]>=rows[j-1][0] for j in rows if j)
        print(lam,' '.join(f'{p[0]}-{p[-1]}' for p in rows.values()),'|',*betti)
    assert 5760*20*factorial(8)==4644864000


def detour():
    b2=F(200,161)
    u=F(17,80)
    top=(2+3*b2)/(1-b2/2)
    smax=F(541,10000)
    assert 0<5-14*smax and (5-14*smax)**2<18
    assert top==F(922,61) and smax*smax*top < u*u and 72*smax*smax<1
    assert F(3,2)+10*u-14*u*u==F(9577,3200)<3
    assert 2+4*u-4*u*u==F(4271,1600)<3
    assert 10-28*u>0 and 4-8*u>0
    B=((0,1,3,7),(2,6,10,11))
    for X in (S,P):
        for v in (F(0),u):
            gaps=[]
            for i in range(2):
                row=[((1-v*(1+int(X==S)))*a+v*(b*int(X==S)+c))/4
                     for a,b,c in zip(score(X[i]),score(P[i]),score(B[i]))]
                gaps.append(min(row[z] for z in X[i])-max(row[z] for z in Z if z not in X[i]))
            assert min(gaps)>0
            print('T' if X==S else 'L',v,'score gaps',*gaps)
    print('direction bound',top)


if __name__=='__main__':
    profile()
    detour()
    print('PASS')
