"""Build optimal extensions of the 15-sign base. Bit zero is the first sign.
Outputs one CSV table to stdout. No network or outside data. 
Example: python3 construct.py 5 --matching 1 --order 0,1,2,3,4,5,6,7
"""
import argparse,csv,sys
from pathlib import Path
from collections import Counter
from itertools import islice
from math import comb
from fractions import Fraction
from matchings import matching
def base():
    rows=(Path(__file__).resolve().parent/'checks/chain.out').read_text().splitlines()[-8:]
    return [list(map(int,row.split()))for row in rows]
def build(m=5,label=0,order=tuple(range(8)),flip=False):
    """Return rows (nonnegative integer bit mask, block, numerator, denominator).
    m=6 implements the parity-optimal continuation (not a free global claim).
    flip changes the sign of the sixth addition. order permutes assignments.
    """
    if m not in range(7) or sorted(order)!=list(range(8)) or label not in range(705):
        raise ValueError('m=0..6, label=0..704, order a permutation of 0..7')
    if m<5 and label!=0:raise ValueError('matching only applies when m>=5')
    if flip and m!=6:raise ValueError('flip is used only for m=6')
    T=next(islice(matching(set(range(16))),label,None))if m>=5 else None
    rows=[]
    for b,B in enumerate(base()):
        k=order[b]
        if m==0:S=[0]
        elif m<5:
            x=k%(1<<(m-1));S=[x,x^((1<<m)-1)]
        else:
            x,y,_=T[k];S=[x,y,x^31,y^31]
            if m==6:S=[z+32*((z.bit_count()+int(flip))%2)for z in S]
        rows.extend((x+(y<<15),b,1,len(S)*128) for x in B for y in S)
    return rows
def score(m,rows):
    n=15+m
    assert len(set(a for a,*_ in rows))==len(rows)
    assert all(w==1 and d==len(rows) for a,b,w,d in rows)
    dist=Counter((x^z).bit_count()for x,*_ in rows for z,*_ in rows)
    def energy(k):
        return Fraction(sum(c*sum((-1)**i*comb(t,i)*comb(n-t,k-i)for i in range(k+1))
                        for t,c in dist.items()),len(rows)**2)
    assert all(energy(k)==0 for k in range(1,5))
    v=energy(5); assert v==[42,42,47,57,72,72,77][m]
    return v
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('m',type=int)
    parser.add_argument('--matching',default=0,type=int)
    parser.add_argument('--order',default='0,1,2,3,4,5,6,7')
    parser.add_argument('--flip',action='store_true')
    a=parser.parse_args(); rows=build(a.m,a.matching,list(map(int,a.order.split(','))),a.flip)
    print('rows',len(rows),'V5',score(a.m,rows),file=sys.stderr)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['mask','block','numerator','denominator']+['sign_%d'%i for i in range(1,16+a.m)])
    for x,b,w,d in rows:out.writerow([x,b,w,d]+[1-2*((x>>i)&1)for i in range(15+a.m)])

