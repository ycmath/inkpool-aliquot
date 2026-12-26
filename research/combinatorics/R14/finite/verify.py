"""Exact finite calculations accompanying ETF.md. Stdlib only. Run with python3 verify.py."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")


def chi(x, t):
    return 1 - 2 * ((x & t).bit_count() % 2)


def transform(a):
    w = a[:]
    k = 1
    while k < len(w):
        for j in range(0, len(w), 2*k):
            for i in range(j, j+k):
                w[i], w[i+k] = w[i]+w[i+k], w[i]-w[i+k]
        k *= 2
    return w


def denominators():
    for m in (10, 11):
        assert [n for n in range(1,129) if n%16==0 and 2**(m-1)*(12-m)<=12*n]==[96,112,128]
        q = Q(7,8)
        assert q*q*(1+Q(28,49)) > 2*q*(1+q)/3
        q = Q(3,4)
        assert 9*(2*q*(1+q)/3/(q*q)-1)==5
        assert q*(1+2+Q(2,3)) < 3
        ns = comb(m,8)
        overlaps = comb(m-6,2)
        for v in range(9*m//(16-m)+1):
            for f in range(v//9 + 1):
                rhs = 5*ns+4*f-v
                assert rhs%overlaps or (12-m)*rhs//overlaps+(16-m)*v>9*m
        print('lift',m,'first admissible denominator 128')


def shells():
    assert (128*11-2*11**2-126)//8 == 130
    assert 130 > 126
    choices = []
    for a in range(127):
        for b in range(127-a):
            c = 126-a-b
            if (200+16*a+4*b==1280 and 20000+256*a+16*b==128*280):
                choices.append((a,b,c))
    assert choices==[(60,30,36)]
    print('folded ten shell counts',choices[0])


def folded(x):
    return min(x,x^1023)


def nine():
    T = [x for x in range(16) if (x&3==3)==(x&12==12)]
    assert T==[0,1,2,4,5,6,8,9,10,15]
    B = [folded(sum(1<<i for i,a in enumerate(T) if chi(a,t)<0))for t in range(16)]
    assert len(set(B))==16 and all(x.bit_count()%2==0 for x in B)
    assert all((x^y).bit_count() in (4,6)for x,y in combinations(B,2))
    assert all(sum(chi(x,t)for x in B)==0 for t in range(1024)if t.bit_count()==2)
    covered = [folded(x^(1<<i))for x in B for i in range(10)]
    assert len(set(covered))==160
    w = [int(x.bit_count()%2)+2*int(x in B)-int(x in covered)for x in range(512)]
    assert Counter(w)=={0:400,1:96,2:16} and sum(w)==128
    lift = transform([w[folded(x)]for x in range(1024)])
    assert all(lift[x]==0 for x in range(1,1024)if x.bit_count() not in (6,10))
    assert Counter(lift[x]for x in range(1024)if x.bit_count()==6)=={128:15,0:195}
    assert lift[1023]==-128
    for i in range(10):
        law=[0]*512
        for x,z in enumerate(w):
            y=x^(1023 if (x>>i)&1 else 0)
            y=(y&((1<<i)-1))|((y>>(i+1))<<i)
            law[y]+=z
        a=transform(law)
        assert a[0]==128 and all(a[t]==0 for t in range(1,512)if t.bit_count()<=4)
        assert max(map(abs,a[1:]))==64
        assert Counter(a[t]for t in range(512)if t.bit_count()==5)=={64:9,0:117}
        assert sum(Q(a[t],128)**2 for t in range(512)if t.bit_count()==5)==Q(9,4)
        if i==9: print('reference 9 nonzero order-five masks',[x for x in range(512)if x.bit_count()==5 and a[x]])
    print('all ten references, V5 = 9/4, no nonconstant fixed product')


def ten():
    w=[int(all(chi(x,g)==1 for g in (937,818,964)))for x in range(1024)]
    a=transform(w)
    assert a[0]==128 and all(a[t]==0 for t in range(1,1024)if t.bit_count()<=4)
    assert sorted(x.bit_count()for x in range(1,1024)if a[x])==[5,5,5,5,6,6,8]
    assert sum(Q(a[t],128)**2 for t in range(1024)if t.bit_count()==5)==4
    print('ten signs, V5 = 4')


if __name__=='__main__':
    denominators()
    shells()
    nine()
    ten()
