"""Independent zero-sum word enumeration. A direct injection recurrence for a maximizing witness."""
from fractions import Fraction as Q
from math import factorial,comb
import csv,json
assert __debug__
counts=[0]*16;pairs=[0]*32768
for mask in range(32768):
    v=0
    for i in range(15):
        if mask>>i&1:v^=i+1
    if v:continue
    k=mask.bit_count();counts[k]+=1
    if k==3:
        for i in range(15):
            if mask>>i&1:pairs[mask^(1<<i)]+=1
assert sum(counts)==2048 and counts[3]==35 and all(pairs[i]==1 for i in range(32768) if i.bit_count()==2)
q=Q(1,420);t=Q(1,140)
assert q+35*t<=1
def injection(mask):
    h={0:1}
    for i in range(15):
        if mask>>i&1:
            nxt={}
            for state,num in h.items():
                for x in range(16):
                    if state>>x&1:continue
                    y=state|1<<x
                    nxt[y]=nxt.get(y,0)+num*(-1 if (x&(i+1)).bit_count()%2 else 1)
            h=nxt
    return abs(sum(h.values()))*factorial(16-mask.bit_count())
with open('run/spectrum.csv') as f: rows=list(csv.DictReader(f))
assert len(rows)==16
ratios=[]
for k,j in enumerate(rows):
    d,b,m,w=map(int,j.values())
    assert d==k and counts[k]==b
    if b:
        assert w.bit_count()==k and injection(w)==m
    else:assert m==0
    x=Q(m,factorial(16));ratios.append(x)
    if k:
        assert x<=q+(t if k==3 else 0)
        if k%2==0:assert q+(t if k==2 else 0)<=Q(comb(8,k//2),comb(16,k))
assert ratios[3]==Q(1,105) and max(ratios[4:])==Q(1,455)
print(json.dumps(dict(zero_sum=sum(counts),lines=counts[3],pair_coverage=1,
        max_order_ge_4=str(max(ratios[4:])),blocked_single_group=[str(Q(1,105)),str(Q(7,1287))],
        used_probability=str(q+35*t)),indent=2))
