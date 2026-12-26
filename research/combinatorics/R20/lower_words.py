"""R20: independently evaluate all 1..5 moments of seven vertices on old X.
Expects lower.py and R19 words.txt next to this script. No numerical approximation.
"""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from fractions import Fraction as F
from collections import defaultdict
from lower import K,D,L,B,T,Z,Q,extremum

if not __debug__:raise RuntimeError("Run without optimizations.")
raw=Path(__file__).with_name("words.txt").read_bytes()
assert sha256(raw).hexdigest()=="d9f7fb6cef1760121c62ae45fa0f1cc10687bc3808bd3fe9af7d67249e904908"
rows=[list(map(int,line.split())) for line in raw.decode().splitlines()]
assert len(rows)==8 and all(len(row)==16 for row in rows)
# All probabilities are stored as two integers in units 1/(128*8*140).
DEN=128*8*140
TOTAL=DEN*DEN
def chips(j,i,z):
    # x and signed mass in units of 1/140 = 1/lcm(10,14)
    d,l,b,t,n,q=(int(z in p[i])for p in (D,L,B,T,Z,Q))
    def sign(k): return -1 if (z.bit_count()+(z>>(k-1)))%2 else 1
    u=d*sign(2); h=d*(sign(2)+sign(3))//2; v=q*sign(3)
    if j==0:return (140*q,0,140*v,0)
    if j in (1,2):return (126*(n if j==1 else t)+14*q,0,14*v,0)
    if j==3:
        w=l+b-2*t
        return (140*t+50*w,-30*w,50*h,-30*h)
    if j==4:return (140*l+50*(b-l),-30*(b-l),50*h,-30*h)
    if j==5:return (140*l+50*(d-l),-30*(d-l),50*u,-30*u)
    assert j==6
    return (140*d,0,140*u,0)

def direct(j):
    bits=[0]*21
    weights=defaultdict(int)
    for i,row in enumerate(rows):
        for x in row:
            base=64*(16*i+row.index(x))
            for y in range(64):
                z=y if y<32 else y^63
                a,b,u,v=chips(j,i,z)
                flip=1-2*((y>>5)^(x&1))
                r,s=a+u*flip,b+v*flip
                if not(r or s):continue
                assert K(r,s)>0
                t=1<<(base+y)
                weights[r,s]|=t
                word=x+(y<<15)
                for k in range(21):
                    if (word>>k)&1:bits[k]|=t
    assert sum(r*m.bit_count()for (r,s),m in weights.items())==DEN
    assert sum(s*m.bit_count()for (r,s),m in weights.items())==0
    def num(I):
        p=0
        for k in I:p^=bits[k]
        a,b=DEN,0
        for (r,s),m in weights.items():
            h=2*(m&p).bit_count()
            a-=h*r;b-=h*s
        return a,b
    assert num(range(15,21))==(0,0)
    assert all(num(I)==(0,0)for n in range(1,5)for I in combinations(range(21),n))
    R=[[]for _ in range(6)]
    for I in combinations(range(21),5):R[sum(k>=15 for k in I)].append(num(I))
    return R
def ip(A,B):
    assert len(A)==len(B)
    a=b=0
    for (x,y),(z,t) in zip(A,B):
        a+=x*z+2*y*t
        b+=x*t+y*z
    return K(a,b)/TOTAL
def main():
    data=[]
    for j in range(7):
        V=direct(j)
        scores=[ip(v,v)for v in V]
        assert scores[0]==42 and scores[1]==scores[4]==scores[5]==0
        c=48-8*scores[2]/5
        h=scores[3]
        print("vertex",j,"uniform up to 4, gamma 0, C",c,"H",h)
        data.append((c,h,V[2],V[3]))
    assert data[0][0]==0 and data[0][1]==4
    assert data[6][0]==2 and data[6][1]==F(17,4)
    floor=K(387,-270)/784
    for j,((c,h,g,v),(d,k,w,u))in enumerate(zip(data,data[1:])):
        kp=96-c-d-16*ip(g,w)/5
        kh=h+k-2*ip(v,u)
        assert kp>=0 and kh>=0
        # Check the full edge without relying on vertex sampling.
        peak=extremum(c,d,kp,True)[1]
        low=extremum(h,k,-kh,False)[1]
        assert peak<=3 and low>=floor
        if j in (3,5):assert peak==3
        if j in (2,3,4):assert low==floor
        print("edge",j,j+1,"max C",peak,"min H",low)
    print("PASS")
if __name__=='__main__':main()
