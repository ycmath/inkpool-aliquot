"""Exact checks for the two printed tables and selected inequalities."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import barrier
if not __debug__:raise RuntimeError('Run without -O.')
A=((0,1,6,7),(2,3,10,11),(4,5,12,13),(8,9,24,25),(14,15,16,17),
    (18,19,22,23),(20,21,28,29),(26,27,30,31))
B=((0,1,6,7),(2,10,18,26),(3,11,19,27),(4,12,20,28),(5,13,21,29),
    (8,9,24,25),(14,15,16,17),(22,23,30,31))
def check(P,j):
    assert sorted(sum(P,()))==list(range(32))
    assert 2 in barrier.aligned(P[1:])
    rows=[list(map(int,s.split()))for s in Path(__file__).with_name('words.txt').read_text().splitlines()]
    words=[]
    for block,T in zip(rows,P):
        for x in block:
            for z in T:
                # Sign in Y2 and overall product must have product X1.
                y=z if (z.bit_count()^(z>>1)^x)&1==0 else z^63
                assert (y.bit_count()^(y>>1)^x)&1==0
                words.append(x+(y<<15))
    assert len(words)==len(set(words))==512
    assert Counter(x>>15 for x in words)==Counter({z:8 for z in range(64)})
    # Each bit position of a large integer represents one outcome. XOR
    # computes products of sign columns simultaneously on the 512 rows.
    col=[sum(((x>>k)&1)<<i for i,x in enumerate(words))for k in range(21)]
    scores=[0]*6
    for size in range(1,6):
        for indices in combinations(range(21),size):
            v=0
            for k in indices:v^=col[k]
            val=512-2*v.bit_count()
            if size<=4:assert val==0
            else:scores[sum(k>=15 for k in indices)]+=val**2
    scores=[F(v,512**2)for v in scores]
    assert scores==[42,0,F(115,4),F(17,4),0,0]
    result=barrier.cert(P,barrier.recipes[j])
    assert result and max(h for c,u,h in result)==[F(3),F(61,18)][j==3]
    print('table','B' if j==3 else 'A','words',len(words),'scores',*scores,'V',sum(scores))
    for c,u,h in result:print('  cost at end, peak time, cost at peak',c,u,h)

def main():
    check(A,0)
    check(B,3)
    for T,want in [((0,1,2,3),(6,0)),((0,1,2,4),(F(9,2),F(3,2))),
                   ((0,1,3,7),(4,2)),((0,1,6,7),(4,2))]:
        v=barrier.vec(T)
        def score(z):return F(sum(a*b for a,b in zip(v,barrier.vec([z]))),4)
        inside=min(score(z) for z in T)
        outside=max(score(z)for z in range(32)if z not in T)
        assert (inside,outside)==want
        print('inside min and outside max',T,inside,outside)
        if T==barrier.T:
            assert {z for z in range(32) if z not in T and score(z)>0}=={2,3,4,5}
    for a in product([1,-1],repeat=4):
        k=(4-abs(sum(a)))//2
        e=sum((i*(-1)**k-F(sum(a),4))**2 for i in a)
        assert e==[0,7,4][k]
    assert F(7,9)*F(25,49)+F(35,288)==F(1045,2016)
    assert F(2,3)-F(5,4)*F(1045,2016)==F(151,8064)>F(2,110)
    assert F(2,3)*F(25,49)+F(35,288)<F(1,2)
    for t in [F(5,4),F(2)]:
        margin=F(40,9)*(2*t-2-F(25,147)*t*t)-t**3/2
        assert margin>F(1,20)
        print('concave lower at',t,margin)
    assert F(1,40)>F(2,110)
    assert (26+208*F(1,6)**2)/8==F(143,36)<4-F(1,440)
    for m,L,goal in [(F(1),[8,8,10],F(3)),(F(10,9),[8,10,10],F(61,18))]:
        costs=[2+m*l/4-m*m*v/32 for l,v in zip(L,[20,32,36])]
        assert min(costs)==goal
        assert 2+F(7,3)*m-F(3,4)*m*m>goal
        print('cut m and three two-cycle lower bounds',m,*costs)
    q=F(83,40)
    assert F(32,25)*F(1045,2016)<F(2,3)
    assert F(2,3)*F(25,49)+F(35,288)==F(6515,14112)
    for t,expected in [(F(32,25),F(62074,1378125)),(q,F(38983025,7225344))]:
        v=8*(2-t/6)*(2*t-q-F(25,147)*t*t)-3*F(6515,14112)*t**3
        assert v==expected and v>0
        print("free target, t and margin",t,v)
    assert F(8,6)*F(25,147)<3*F(6515,14112)
    assert (q-F(3,2))/3==F(23,120)
    assert 24+216*F(23,120)**2==F(6387,200)<32
    assert 2+F(1,2)-F(9,32)==F(71,32)>q
    print('all exact checks passed')
if __name__=='__main__':main()
