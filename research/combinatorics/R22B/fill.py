"""R22B: a uniform null-homotopy before reaching the C=0 set.
All distances use the four moving blocks of the nonactive half.
No attempt to enumerate the signed tangent cone in the asymptotic theorem.
"""
from fractions import Fraction as F
from itertools import permutations
from escape import can, cuts, score, cycles, cost4

if not __debug__:
    raise RuntimeError('enable assertions')


def squared(R,U):
    d = 0
    for t,q in zip(R,U):
        a,b=score(t),score(q)
        d += sum(a[x]-b[x] for x in t)-sum(a[x]-b[x] for x in q)
    return F(d,16)


def main():
    targets = [u for q in cuts(set(range(16)),0) for u in permutations(q)]
    assert len(targets)==720
    time = F(3,50)
    assert 2*time*time==F(9,1250) and F(9,4)*F(541,10000)**2<2*time*time
    rows = set()
    for R in sorted({can(r) for r in cuts(set(range(16)),12)}):
        active = tuple(t for t in R if cost4(t))
        e = min(cycles(u)[0] for k in (2,3) for u in permutations(active,k))
        d,U = min((squared(R,u),u) for u in targets)
        assert d>=4 and (d-3)-2*d*time>0
        err = (d-3)*time-d*time*time
        assert err < e
        rows.add((e,d,err))
        print('start',R,'target',U,'B',d,'extra cost',err,'escape',e)
    assert len(rows)==6
    for e,d,extra in sorted(rows):
        print('escape',e,'B',d,'upper',extra,'gap at least',e-extra)
    print('PASS')


if __name__=='__main__':
    main()
