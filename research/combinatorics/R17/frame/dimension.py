"""Python 3.10+, standard library. No randomness, no LP solver.
Run python3 dimension.py > dimension.out in this file's directory.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb
if not __debug__:raise RuntimeError("enable assertions")

def shapes(n):
    return [s for s in combinations_with_replacement(range(1,n),4) if sum(s)==n]

def choose(n):
    return [comb(n,k) for k in range(4,n+1,2)]

def frequency(s):
    f=[1]
    for m in s:
        q=[0]*(m+len(f))
        for i,v in enumerate(f):
            for j in range(1,m+1,2):q[i+j]+=comb(m,j)*v
        f=q
    if min(s)>0:assert sum(f)==2**(sum(s)-4)
    else:assert not any(f)
    return f[4::2]

def down(n,w):
    new=defaultdict(F)
    for s,c in w.items():
        p=frequency(s)
        whole=[0]*len(choose(n-1))
        for i,m in enumerate(s):
            t=tuple(sorted((*s[:i],m-1,*s[i+1:])))
            if min(t)>0:new[t]+=c*F(m,n)
            for j,a in enumerate(frequency(t)):whole[j]+=m*a
        assert whole==[(n-4-2*j)*p[j]for j in range(len(whole))]
    return new

def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))
def check(n,w):
    assert set(w)==set(shapes(n)) and min(w.values())>0
    total=[sum(w[s]*frequency(s)[j]for s in w)for j in range(len(choose(n)))]
    assert total==choose(n)
    print('tight',n,'shapes',len(w),'min',min(w.values()),'sum',sum(w.values()),'coverage',*total)

def main():
    w0={(1,3,5,5):10657,(2,2,5,5):12229,(2,4,4,4):22519,
        (3,3,3,5):1335,(3,3,4,4):48255}
    w={s:F(w0.get(s,10),12032) for s in shapes(14)}
    for n in range(14,3,-1):
        check(n,w)
        if n>4:w=down(n,w)
    h=(-55,29,-15,5,25,-275)
    counts=Counter()
    for s in shapes(15):
        p=frequency(s)
        z=dot(h,p)
        print('dual',*s,'freq',*p,'dot',z)
        assert z>=0
        counts[z]+=1
    print('dual histogram',sorted(counts.items()),'target',dot(h,choose(15)))
    assert sum(counts.values())==27 and dot(h,choose(15))==-4190

if __name__=='__main__':main()
