"""Exact barrier levels below C=3, after the connectivity checks in access.py and switch.py."""
from fractions import Fraction as R
from access import alltiles,byxor,count,F,mask,sig,swaps,xor,Counter

def peak(c,d,r):
    # Endpoint costs c,d are scaled by four, the returned value is unscaled.
    b=2*r*(6-r)
    if abs(c-d)>=b:return R(max(c,d),4)
    return R(2*b*(c+d)+b*b+(c-d)**2,16*b)
assert peak(0,6,3)==2
assert peak(6,6,3)==R(21,8)
assert peak(0,8,2)==R(9,4)
assert peak(6,8,1)==R(12,5)
assert peak(6,8,3)==R(26,9)
assert peak(0,10,3)==R(49,18)
assert peak(8,10,1)==R(29,10)

def strata(k):
    a=alltiles[k][0]
    strata_counts=Counter()
    for b in byxor[k,xor(a),-sig(a)]:
        if set(a)&set(b):continue
        n=count(F^mask(a+b))
        if not n:continue
        outcomes={(shape,d) for shape,d,u,v in swaps(a,b)}
        if k==3:
            assert outcomes<= {((0,0),3),((4,4),1),((4,4),3)}
            if ((0,0),3) in outcomes:
                barrier=R(2)
            else:
                assert ((4,4),1) not in outcomes
                barrier=R(21,8)
        else:
            if ((0,0),2) in outcomes:
                assert outcomes<={((0,0),2),((3,3),1),((3,3),3),((3,7),1)}
                barrier=R(9,4)
            elif outcomes:
                assert outcomes=={((3,3),3)}
                barrier=R(26,9)
            else:barrier=None
        if barrier is not None:strata_counts[barrier]+=n*len(alltiles[k])//2
    return strata_counts
if __name__=='__main__':
    for k,expected in ((3,{R(2):271680,R(21,8):99840}),(4,{R(9,4):864000,R(26,9):846720})):
        data=strata(k)
        assert data==expected
        for B,n in sorted(data.items()):print('SS' if k==3 else 'LL',B,n)
