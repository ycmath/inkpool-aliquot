"""Test second differences on coordinate faces, including vanishing curvature."""
from math import factorial
from verify import stats
import json

def test(t,r,X):
    # Moving coordinates first. The outside word is all positive.
    E=tuple(w for w in range(1<<t) if w.bit_count()%2==0)
    O=tuple(w for w in range(1<<t) if w.bit_count()%2==1)
    a,b,c=[stats(t+r,X+B)[0] for B in (E+E,E+O,O+O)]
    d=2**t-2*t
    outside=tuple(w>>t for w in X)+(0,)*d
    f=stats(r,outside)[0]
    assert a+c-2*b==(-2)**t*factorial(t-1)**2*f
    return dict(t=t,r=r,background=list(X),counts=[a,b,c],completion=f,second=a+c-2*b)
cases=[test(3,2,()),test(3,2,(0,8,16,24)),test(4,1,(0,16,31)),test(4,2,(0,48,63,16,32)),
       test(5,1,()),test(5,1,(0,32,63)),test(5,1,tuple(range(32,64)))]
print(json.dumps(cases,indent=1))
