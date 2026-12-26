"""Infer the first rotation from a partition alone, without the intended order.
Exact integer scores (4*D,G). No catalogue or witnesses enter infer().
"""
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations
import arity
import four

if not __debug__:
    raise RuntimeError('enable assertions')


def infer(M):
    """For each length minimize D^2/(4G) over simple cycles when all D>0.
    Each outgoing label goes to the next label's block. This is a local test.
    """
    n = len(M)
    owner = {z:i for i,row in enumerate(M) for z in row}
    assert len(owner) == 4*n == 32 and set(owner) == set(range(32))
    W = [tuple(1-2*(((z>>i)^(z>>j))&1) for i,j in combinations(range(6),2))
         for z in range(32)]
    gram = [[sum(a*b for a,b in zip(v,w)) for w in W] for v in W]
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


def examples():
    yield 'A', four.A+arity.CLEAN[4:], [F(9,10),F(2,3),F(1,2)]
    yield 'B', four.B+arity.CLEAN[4:], [F(9,16),F(9,16),F(1,2)]
    for n in range(4,9):
        s = arity.EVEN[:n//2]+arity.ODD[:n-n//2]
        yield f'P{n}', arity.start(s), [F(1,2*k) for k in range(2,n+1)]


def main():
    print('Each point sends to the next owner. Width, local barrier, fraction, points')
    for name,M,expected in examples():
        rays, count = infer(M)
        caps = [min(rays[k][0] for k in range(2,j+1)) for j in range(2,9)]
        assert caps == expected + [expected[-1]]*(7-len(expected))
        k = caps.index(caps[-1])+2
        print(name,'nondominated prefixes',count,'selected width',k)
        for i in range(2,k+1):
            e,t,p = rays[i]
            print(i,e,t,p)
            assert 0<t<1
        e,t,p = rays[k]
        target = four.turn(M,p[::-1])
        assert four.cost(target)==0
        diff = four.cost(M)-four.cost(target)
        assert diff == e*(1-2*t)/(t*t)
        print('direct endpoint',target)
    print('PASS')


if __name__=='__main__':
    main()
