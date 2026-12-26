"""Unfold primal and dual certificates to complete word-level probability distributions."""
from repair import *
from math import lcm
import csv,sys
if not __debug__:raise RuntimeError('Enable assertions')
def integerize(v):
    d=lcm(*(F(x).denominator for x in v))
    return [int(x*d)for x in v],d
def verify(row,ref):
    n,B=row['n'],row['B'];size=1<<n;X=range(size);H=span(B);m=len(H);g=size//m
    low={a for a in X if 1<=a.bit_count()<=4}
    forbidden={a^b for a in low for b in H}-low
    assert not low.intersection(H)
    s=[tuple(1-2*((h&x).bit_count()&1)for h in sorted(H[1:],key=lambda h: lift(h,n)))for x in X]
    S=sorted(set(s));assert len(S)==m
    P=S[-1];assert P==(1,)*(m-1)
    K=expand(row);a,d=integerize(K);v=fwht(a)
    assert all(not v[j] for j in forbidden)
    assert all(K[x]==int(x==0) for x in X if s[x]==P)
    q={t:sum(K[x] for x in X if s[x]==t) for t in S}
    assert all(t>0 for t in q.values()) and min(K)>=0
    mode=row['kind'];cost=F(row['cost'])
    assert (sum(q.values())/m if mode=='uniform' else max(q.values()))==cost
    if row.get('bound')=='from_uniform':
        assert mode=='max' and cost==(m*F(ref['cost'])-1)/(m-1)
        dual=ref
    else:dual=row
    blocks=groups(n,B)
    keys=[tuple((lift(x,n)&b).bit_count()for b in blocks)for x in X]
    c=Counter(keys);co={tuple(z[:-1]):F(z[-1])for z in dual['Y']}
    assert len(co)==len(dual['Y']) and set(co)<=set(c)
    y=[co.get(z,F(0))/c[z]for z in keys]
    assert all(not a or j in forbidden for j,a in enumerate(y))
    ints,den=integerize(y);pol=[F(x,den)for x in fwht(ints)]
    w=[F(1)]*(m-1) if dual['kind']=='uniform' else [-F(t)for t in dual['extra']]
    assert len(w)==m-1 and min(w)>=0 and sum(w)==(m-1 if dual['kind']=='uniform' else 1)
    weights=dict(zip(S,w+[max(pol[x]for x in X if s[x]==P)]))
    f=[weights[s[x]]-pol[x]for x in X]
    assert min(f)>=0, (B,min(f))
    b,_=integerize(f);vf=fwht(b)
    assert all(not z or j in forbidden or j in H for j,z in enumerate(vf))
    mass={t:sum(b[x] for x in X if s[x]==t)for t in S}
    assert g*b[0]-mass[P]==sum(q[t]*mass[t] for t in S[:-1])
    if mode=='uniform':
        assert len({mass[t] for t in S[:-1]})==1 and mass[S[0]]>0
        lb=(1+F(g*b[0]-mass[P],mass[S[0]]))/m
    else:lb=F(g*b[0]-mass[P],sum(b)-mass[P])
    assert lb==cost
    return q,b,(n,'/'.join(map(str,key(n,B)[1])),mode,cost,len(forbidden),g,F(b[0],sum(b)),F(mass[P],sum(b)),lb)
def test_apply(n,B,kind):
    hidden=[int(f'{x:0{n}b}'[::-1],2) for x in B]
    b,log,K=plan(n,lambda v:any((v&h).bit_count()%2 for h in hidden),kind)
    assert span(b)==span(hidden)
    D=[1]*(1<<n)
    for density in [D,[2+(-1)**((x&31).bit_count()) for x in range(1<<n)]]:
        out,cost=apply(density,b,K)
        assert sum(out)==1 and min(out)>=0 and all(not v or not syndrome(x,hidden)for x,v in enumerate(out))
        assert all(not v for j,v in enumerate(fwht(out)) if 1<=j.bit_count()<=4)
        if density is D:assert len(set(out))==2 and cost==sum(K)/len(span(hidden))
        else:assert cost>0
    return len(log)
def run(out):
    rows=[];laws=[]
    tbl=records()
    assert len(tbl)==26
    for (n,p,mode),r in sorted(tbl.items()):
        q,b,row=verify(r,tbl[n,p,'uniform'])
        steps=test_apply(n,r['B'],mode)
        rows.append((*row,steps))
        laws.append(dict(n=n,B=r['B'],kind=mode,q=list(map(str,q.values())),input_weights=b))
    (out/'witness_laws.jsonl').write_text(''.join(json.dumps(z)+'\n'for z in laws))
    with (out/'joint.csv').open('w',newline='')as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('n profile mode upper forbidden pass_words witness_atom witness_pass lower probe_count'.split())
        w.writerows(rows)
    print('Exact primal operations, dual probability laws, and transported plans checked:',len(tbl))
if __name__=='__main__':run(Path(sys.argv[1]))

