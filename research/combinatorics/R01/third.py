"""Two independent finite calculations of the mixed third difference."""
from itertools import product,combinations
import json
E=list(combinations(range(8),2))
A={0,1,2,3}
B={0,1,4,5}
C={0,1,2,4}

def crosses(e,S):
    return int(len(set(e)&S)==1)

def calc():
    T=[(e,f,g) for e,f,g in product(E,repeat=3) if len(set(e+f+g))==6]
    raw={}
    for i,j,k in product([0,1],repeat=3):
        raw[f'{i}{j}{k}']=sum(crosses(e,(A,B)[i])*crosses(f,(A,B)[j])*crosses(g,(A,C)[k]) for e,f,g in T)
    diff=sum((-1)**u.count('0')*w for u,w in raw.items())
    # Independent subset-mask multiplication using signed pair coefficients
    d={0:1}
    for S in (B,B,C):
        new={}
        for e in E:
            bit=sum(1<<i for i in e)
            b=crosses(e,S)-crosses(e,A)
            for mask,n in d.items():
                if not mask&bit:
                    new[mask|bit]=new.get(mask|bit,0)+n*b
        d=new
    assert diff==sum(d.values())==-32
    # Fixed prefixes 000,010,100. Five cells maximize the upper cost
    # precisely when depth-2 occupies 4 prefixes and depth-3 occupies 5.
    prefixes=[(i,j) for i,j in combinations([1,3,5,6,7],2) if len({0,1,2,i//2,j//2})==4]
    assert len(prefixes)==7
    return dict(raw=raw,mixed=diff,prefix_pairs=prefixes,
                gain_at_k17=-2*diff*len(prefixes)*2**28,
                exact_order_two_T=[t for t in range(91,106)])
if __name__=='__main__':
    if not __debug__: raise ValueError('enable assertions')
    print(json.dumps(calc(),indent=2))
