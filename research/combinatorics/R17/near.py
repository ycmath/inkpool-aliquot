"""R17 near-zero constants. Run python3 near.py > near.out. Python 3.10+, no RNG."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter
if not __debug__:raise RuntimeError("Enable assertions")
a=F(1,400)
assert 2+F(25,36)*(2+9*a)<F(7,2)
assert 20+27*F(5,2)<126
assert 6-(F(268,3)+27)*a>F(21,4)
assert F(268,3)+36<126
assert 28>464*21*a
print('clipping',a,6-(F(268,3)+27)*a,28-464*21*a)
a=F(1,40); g=F(47,10)
assert (g-3*a)**2/(g*(1+a)**2)>F(17,4)
print('minimum H', (g-3*a)**2/(g*(1+a)**2))
counter=Counter()
for rest in combinations(range(1,32),3):
    words=(0,*rest)
    vals=tuple(sorted(F(sum((6-2*(i^j).bit_count())**2-6 for j in words),8)for i in words))
    H=sum(vals)/4
    if H>F(17,4):counter[(H,vals)]+=1
assert set(counter)=={(5,(4,4,6,6)),(6,(6,6,6,6)),(F(21,4),(F(9,2),)*3+(F(15,2),))}
for (H,vals),n in sorted(counter.items()):
    B=H-min(vals);W=15+H-2*min(vals)
    assert (4-B)**2 > W*(H-g+8*a)
    assert 2*(4-B)>2*W*a
    print('H, dot values, normalized count, eta test margin',H,*vals,n,(4-B)**2-W*(H-g+8*a))
margin=34-8*a-(25+F(3,2)*F(21,4)+32*a+F(25,8)*a)
assert margin>0
assert 6-g+8*a==F(3,2)
assert 48*a/(3-F(25,24))==F(144,235)<F(5,8)
coef=8-F(10,3)*a-(10+F(25,36))*F(5,8)
assert coef>F(6,5)
assert F(20,3)*a==F(1,6)
assert 28>F(464,36)
assert 31*4+4*4+2*4+4*4==164
print('graph margin, D coefficient, final margin',margin,coef,28-F(464,36))
print('all exact checks OK')
