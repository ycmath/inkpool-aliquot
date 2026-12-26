"""Exact face thresholds and combinatorics. Standard Python, no sampling."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")
q = F(128, 137)
r = F(51706000, 59108049)
second = F(7, 8)


def mu(m, k):
    t = F(7*k, 32+7*m)
    assert abs(t) < 1
    assert 144*t == 7*(k+(16-m)*t)
    val = F(m+(16-m)*t*t, 16)-F(7, 9)*((k+(16-m)*t)/16)**2
    assert val == (m-k*t)/16
    return val


def face_table(level):
    ans = {}
    for m in range(17):
        for p in range(m+1):
            k = 2*p - m
            if mu(m, k) >= level:
                ans[16-m, k] = comb(16, m)*comb(m, p)
    return ans


def band_check():
    assert r < second < q
    vals = {mu(m, k) for m in range(17) for k in range(-m, m+1, 2)}
    print("face levels >=7/8", *sorted(x for x in vals if x >= second))
    assert mu(15,1) == q and mu(14,0) == second
    assert mu(14,2) < r and mu(15,5) < r
    assert mu(15,3) < q
    assert mu(15,3) > second
    assert mu(15,1)-mu(15,3) > 0
    assert max(x for x in vals if x < second) < r
    assert F(14,16) < F(128,137) < F(2153,2304)
    assert mu(15,1) == F(1) - F(9,137)
    b2 = F(8, 7)
    norm2 = (2 + 3*b2)/(1-b2/2)
    assert norm2 == F(38,3)
    # s=(5-3sqrt(2))/14 < 1/18. Compare using squared integers.
    assert (90-14)**2 < 2*54**2
    assert norm2 < F(18,5)**2 and 72 < 18**2
    u = F(1,5)
    assert F(3,2) + 10*u - 14*u*u == F(147,50) < 3
    assert 2+4*u-4*u*u == F(66,25) < 3
    assert 10-28*u > 0 and 4-8*u > 0
    print("uniform detour bound",norm2,"residual rate",r,"strict margin",second-r)


def main():
    band_check()
    t = face_table(q)
    assert set(t) == {(0,k) for k in (-4,-2,0,2,4)} | {(1,1),(1,-1)}
    vertices = t[0,0]+2*t[0,2]
    edges = t[1,1]+t[1,-1]
    cycles = edges-vertices+1
    assert (vertices,edges,cycles) == (35750,205920,170171)
    assert face_table(second)[2,0] == comb(16,8)*8*8//2 == 411840
    assert {a for a in face_table(second) if a[0]>=2} == {(2,0)}
    print("first component", vertices, edges, "cycle rank",cycles)
    print("squares",face_table(second)[2,0],"second homology rank",face_table(second)[2,0]-cycles)
    # Midpoints of the minimising tilted sections for every ordered free bit.
    assert 16 * 2 * comb(15,7) == edges
    # Johnson graph. For each distance, symmetry reduces to a single base point.
    universe = set(range(16))
    root = set(range(8))
    def distance(s):
        return len(s-root)
    def neighbors(s):
        for i in s:
            for j in universe-s:
                yield (s-{i})|{j}
    count=0
    for d in range(1,9):
        a = set(range(8-d)) | set(range(8,8+d))
        assert distance(a)==d
        low = [v for v in neighbors(a) if distance(v)<d]
        assert len(low)==d*d
        for v in neighbors(a):
            if distance(v)==d:
                assert any(len(z-v)==1 for z in low)
            for w in neighbors(a):
                if len(v-w)==1:
                    assert len(a&v&w)==7 or len(a|v|w)==9
                    count+=1
        for v,w in combinations(low,2):
            assert len(v-w)==1 or any(len(z-v)==len(z-w)==1 for z in low)
    print("Johnson ordered neighbor triangles in eight representative links",count)
    print('PASS')


if __name__=="__main__":
    main()
