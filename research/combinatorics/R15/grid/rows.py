"""Exact signed-graph dual and matching law for the eight-sign panel selection lemma."""
from itertools import combinations
from fractions import Fraction as F
import json
from pathlib import Path

assert __debug__, "Use plain python3 without -O"
edges=list(combinations(range(8),2))
def bit(x,j):return x>>j&1
def evals(u):
    b=(-1)**u.bit_count()
    return [b*(-1)**(bit(u,i)+bit(u,j)) for i,j in edges]+[b]
O=[evals(i)for i in range(128)] # fix sign number 7 to +1

def graphs():
    # Normalized even-degree graphs on 0,...,6. Choose the graph on 0,...,5 freely.
    for h in range(1<<15):
        x=0
        for j,(a,b)in enumerate(combinations(range(6),2)):
            if bit(h,j):
                for e in [(a,b),(a,6),(b,6)]:x^=1<<edges.index(e)
        yield x

def permcode(q):
    def idx(i,j):return edges.index(tuple(sorted((q[i],q[j]))))
    return [(idx(i,j),idx(i,7),idx(j,7),1<<k)for k,(i,j)in enumerate(edges)if j!=7]
swaps=[permcode([j+1 if i==j else j if i==j+1 else i for i in range(8)])for j in range(7)]
def orbit(x):
    todo=[x];seen={x}
    while todo:
        x=todo.pop()
        for p in swaps:
            y=sum(b for i,j,k,b in p if ((x>>i)^(x>>j)^(x>>k))&1)
            if y not in seen:seen.add(y);todo.append(y)
    return seen

def check():
    pending=set(graphs());assert len(pending)==32768
    dual=json.loads(Path(__file__).with_name('dual.json').read_text())
    for key,weights in dual.items():
        x=int(key)
        assert x in pending
        A=orbit(x);assert A<=pending;pending-=A
        w=[F(0)]*136
        for i,v in weights:w[i]=F(v)
        assert min(w)>=0 and sum(w[:128])<=F(61,75) and sum(w[128:])==1
        assert sum(w[:128])+abs(sum(w[i]*O[i][-1] for i in range(128)))/15<=F(61,75)
        assert sum(w[:128])+abs(sum(w[i]*O[i][-1] for i in range(128)))/20<=F(81,100)
        for j,(a,b)in enumerate(edges):
            assert -(1-2*bit(x,j))*sum(w[i]*O[i][j] for i in range(128))>=w[128+a]+w[128+b]
    assert not pending
    print('eight signs: 32768 normalized graphs,',len(dual),'classes, row bound 61/75 for |m8|<=1/15')

    # Exact extremizer within the class of all positive row products.
    x=305712
    m=[97,97,37,37,49,49,61,37,97,49,37,49,61,49,97,49,37,61,49,97,37,61,37,97,61,97,61,61]
    assert len(m)==28 and min(m)>0
    for i in range(8):
        assert sum(bit(x,j)for j,e in enumerate(edges)if i in e)%2==0
        assert sum(m[j]for j,e in enumerate(edges)if i in e)==427
    for v in O:
        assert 525-35*v[-1]+sum(t*v[j]*(1-2*bit(x,j))for j,t in enumerate(m))>=0
    print('matching density verified for all 128 antipodal pairs')
if __name__=='__main__':check()
