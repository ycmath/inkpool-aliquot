"""Direct word-by-word test of actual kernels, unrelated to dual verification."""
import sys,json,csv
from math import comb,lcm,prod
from fractions import Fraction as Q
from pathlib import Path
root=Path(__file__).resolve().parent
def chi(x,m):
    return (-1)**((x&m).bit_count()%2)
def moments(v):
    a=v[:]
    h=1
    while h<len(a):
        for i in range(0,len(a),h*2):
            for j in range(i,i+h):
                a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
        h*=2
    assert all(t==0 for m,t in enumerate(a) if 1<=m.bit_count()<=4)
    return Q(sum(t*t for m,t in enumerate(a) if m.bit_count()==5),a[0]**2)
def shifts(k,blocks):
    w={tuple(r[:-1]):Q(r[-1])/prod(comb(b.bit_count(),v) for b,v in zip(blocks,r[:-1])) for r in k}
    scale=lcm(*(x.denominator for x in w.values()))
    tab={s:int(w[idx]*scale) for s in range(1<<sum(b.bit_count()for b in blocks))
         if (idx:=tuple((b&s).bit_count() for b in blocks)) in w}
    return tab,scale
def apply(v,blocks,k):
    T,R=blocks[0]|blocks[1],blocks[0]|blocks[2]
    tab,scale=shifts(k,blocks)
    q=Q(sum(tab.values()),scale)
    d=Q(sum(a for z,a in tab.items() if chi(z,R)<0),scale)
    assert all(chi(z,T)<0 for z in tab) and all(chi(x,R)>0 for x,a in enumerate(v) if a)
    w=[0]*len(v);z=Q(0)
    for x,a in enumerate(v):
        if not a:continue
        if chi(x,T)>0:w[x]+=a*scale
        else:
            z+=Q(a,sum(v))
            for s,b in tab.items():w[x^s]+=a*b
    z1=Q(sum(b for y,b in enumerate(w) if chi(y,R)<0),sum(w))
    assert all(chi(y,T)>0 for y,b in enumerate(w) if b)
    assert z1==d*z/(1+(q-1)*z)
    assert moments(w)==1+(1-2*z1)**2
    return w,z1
rows=[]
for line in (root/'pairs.jsonl').read_text().splitlines():
    rec=json.loads(line)
    if rec['t']!=5 or rec['r']!=5:continue
    n,i=rec['n'],rec['i']
    a=(1<<i)-1;b=31^a;c=b<<(5-i);e=((1<<n)-1)^(a|b|c)
    T,R=a|b,a|c
    for den in (2,1000000):
        z=Q(1,den)
        v=[(den-1 if chi(x,T)>0 else 1) if chi(x,R)>0 else 0 for x in range(1<<n)]
        assert moments(v)==1+(1-2*z)**2
        for j in range(2):
            v,z1=apply(v,(a,b,c,e),rec['K'])
            v,z2=apply(v,(a,c,b,e),rec['K'])
            rows.append((n,i,rec['kind'],den,j+1,z1,z2,moments(v)))
            if rec['kind']=='aware':assert not z1 and not z2
assert len(rows)==60
with (Path(sys.argv[1])/'words.csv').open('w',newline='') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow('n overlap method inverse_initial cycles first second V5'.split())
    w.writerows(rows)
print("Direct checks: 60 round trips, both intermediate histograms verified each time.")

