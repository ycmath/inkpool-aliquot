"""Compose the anonymous decoder with the R23A subset search.
Only a Gram matrix and a partition enter infer(). No labelled features.
"""
from blind import fixture,cases
from ternary import observe,solve
from fractions import Fraction as F
from collections import defaultdict

if not __debug__:
    raise RuntimeError("enable assertions")


def infer(M,gram):
    """For each length minimize D^2/(4G) over simple cycles when all D>0.
    Each outgoing label goes to the next label's block. This is a local test.
    """
    n = len(M)
    owner = {z:i for i,row in enumerate(M) for z in row}
    assert len(owner) == 4*n == 32 and set(owner) == set(range(32))
    curv = [[(15-v)//2 for v in row] for row in gram]
    S = [[sum(gram[z][x] for z in row) for x in range(32)] for row in M]
    loss = [[S[owner[x]][x]-S[owner[y]][x] for y in range(32)] for x in range(32)]
    best, count = {}, 0
    for first in range(n-1):
        avail = ((1<<n)-1) ^ ((1<<(first+1))-1)
        for start in M[first]:
            current = {(1<<first,start):{0:(0,(start,))}}
            for size in range(1,n-first+1):
                after = defaultdict(dict)
                for (mask,x), options in current.items():
                    high = -1
                    for d,(g,path) in sorted(options.items()):
                        if g <= high:
                            continue
                        high = g
                        count += 1
                        if size >= 2:
                            D4, G = d+loss[x][start],g+curv[x][start]
                            if D4 <= 0:
                                raise ValueError("not a strict start")
                            if size not in best or D4*D4*best[size][1] < best[size][0]**2*G:
                                best[size] = D4,G,path
                        rem = avail & ~mask
                        while rem:
                            add = rem & -rem
                            rem ^= add
                            for y in M[add.bit_length()-1]:
                                entry = after[mask|add,y]
                                d1,g1 = d+loss[x][y],g+curv[x][y]
                                if d1 not in entry or entry[d1][0] < g1:
                                    entry[d1] = g1,path+(y,)
                current = after
    return {k:(F(d*d,64*g),F(d,4*g),p) for k,(d,g,p) in best.items()},count



def compose(read,buttons):
    M,models,E,S,_=solve(*observe(read,buttons))
    K,=models
    costs,states=infer(M,K)
    lower,t,v=min(costs.values(),key=lambda r:(r[0],len(r[2])))
    assert 0<t<1
    names=[tuple(sorted(S[i])[:2]) for i in v]
    return lower,t,names,states


def audit(M,W,v):
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    p={x:j for j,r in enumerate(M) for x in r}
    assert len(set(p[x] for x in v))==len(v)
    X=[tuple(sum(W[x][k] for x in r) for k in range(15)) for r in M]
    start=48-F(sum(dot(r,r) for r in X),16)
    Y=X[:]
    for x,y in zip(v,v[-1:]+v[:-1]):
        Y[p[x]]=tuple(a-b+c for a,b,c in zip(X[p[x]],W[x],W[y]))
    assert sum(dot(r,r) for r in Y)==48*16
    U=[tuple(b-a for a,b in zip(x,y)) for x,y in zip(X,Y)]
    d=-sum(dot(x,u) for x,u in zip(X,U))
    q=sum(dot(u,u) for u in U)
    return start,F(d*d,16*q),F(d,q)


if __name__=='__main__':
    for i,(name,M) in enumerate(cases()):
        if i>=7:
            break
        read,truth,W,counts=fixture(M,20261227+i)
        rise,t,names,states=compose(read,len(truth))
        v=[]
        for p,q in names:
            x,=set(truth[p])&set(truth[q])
            v.append(x)
        start,val,frac=audit(M,W,v)
        expected=4 if name in ('A','B') else int(name[1:])
        assert len(names)==expected and rise==val and t==frac
        assert rise==(F(1,2) if i<=1 else F(1,2*expected))
        print(name,'readings',sum(counts.values()),'prefixes',states,
              'inferred',len(names),'peak',start+val,'fraction',frac)
        print('  send to NEXT owner by button intersections',names,'audit labels',v)
    print('PASS')
