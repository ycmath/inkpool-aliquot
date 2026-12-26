"""Exact condition number at n=15. Run next to dimension.py with Python 3.10+."""
from dimension import F,choose,frequency,dot,shapes
if not __debug__:raise RuntimeError("enable assertions")
h=(-55,29,-15,5,25,-275)
assert all(dot(h,frequency(s))>=0 for s in shapes(15))
p=dot(choose(15),[max(v,0) for v in h])
q=dot(choose(15),[max(-v,0) for v in h])
ratio=F(q,p)
w={(1,1,2,11):F(4005,24128),(1,2,6,6):F(13905,48256),
   (2,4,4,5):F(17085,7424),(3,3,4,5):F(176955,48256),(3,4,4,4):F(313995,193024)}
vals=[sum(b*frequency(s)[j] for s,b in w.items())/c for j,c in enumerate(choose(15))]
assert vals==[1,ratio,1,ratio,ratio,1]
print('negative positive condition',q,p,ratio)
print('eigenvalues',*vals)
