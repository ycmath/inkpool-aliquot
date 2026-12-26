"""Integer and rational checks in LATTICE.md and rigid.md."""
from fractions import Fraction as Q
from math import comb
from itertools import product

if not __debug__:raise RuntimeError("Enable assertions")

for m in [10,11]:
    for i in [0,6,8,10]:
        assert (12-m)+(m-2*i)=={0:12,6:0,8:-4,10:-8}[i]
    for j in [0]+list(range(5,m)):
        lift=j+j%2
        c=m-2*lift+(12-m)*(-1)**j
        if m==10:
            c+={7:8,8:4,9:12}.get(j,0)
        else:
            c+={8:4,10:8}.get(lift,0)+2*int(j in [7,9])
        assert c==(12 if j==0 else (-2*(12-m) if j==5 else 0))
for j in range(5,11):
    assert sum((-1)**i*comb(j,i)for i in range(5))==comb(j-1,4)
    assert comb(j-1,4)%2==int(j<=8)
print("adjacency budgets and moment congruences verified")
for k in [9,11]:
    assert 6-Q(375,k*k)<4
assert 3-Q(81,81)<Q(9,4)
assert [s for s in range(283)if 4*s>=121*9 and (s-126)%8==0]==[278]
assert 4*(121*3-278)-8*36-4*9==16
assert all((h-1)*(h-17)>=-64*int(h==9)for h in range(-45,46)if (h-1)%8==0)
assert 45<18*Q(45,11)-17-64*Q(1,22)
print("odd multipliers 9 and 11 verified")
P=lambda d:(d-3)*(d-4)*(d-6)*(d-7)
assert min(P(d)for d in range(10))==0
assert sum(comb(9,d)*P(d)for d in range(10))*56==512*P(0)
assert Q(160,56)<3
q=lambda h:Q((h-3)*(h-7),32)
for h in range(-300,8):
    if (h+1)%4==0:
        assert q(h)>=int(h<0)
for V,c in product(range(5,22,2),range(-5,6)):
    assert (V+4*c*c-10*Q(V+2*c*c,5)+21)/32==Q(21-V,32)
    ub=Q(8,5)*(1+Q(21-V,32))-Q(max(0,9-V),25)
    assert ub<=Q(56,25)<Q(9,4)
for V in range(5,22):
    assert Q(8,5)*(1+Q(21-V,32))-Q(max(0,9-V),25)<=Q(56,25)
from itertools import combinations
for m in (10,11):
    for r in range(m):
        for I in combinations(range(m),8):
            B=set(range(m))-set(I)
            assert (len(set(I)-{r})==7)==(r not in B)
            assert len(B-{r})==(m-8)-int(r in B)
print("160 rows, nine signs complement incidence verified")
assert 3*18<55<=3*19
for V in range(19,76):
    assert 150-2*V-Q(45-V,2)<=99<100
print("160 rows, ten signs triple incidence verified")
assert [(k,l)for k in range(1,5)for l in range(1,k+1)if k*l==4]==[(2,2),(4,1)]
assert 512%6 and Q(12+4,6-2)==4 and Q(12-4,6+2)==1
print("rigidity alternatives verified")
