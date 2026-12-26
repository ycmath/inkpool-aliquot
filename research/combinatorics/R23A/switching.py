"""Exact finite staircases and selected layers of the C1 construction on A."""
from fractions import Fraction as F
from four import A, GRAM, L, turn, cycles, gap

if not __debug__:
    raise RuntimeError('enable assertions')

V=(3,5,12,10)                   # a row receives the next point
I=tuple(next(j for j,row in enumerate(A) if x in row) for x in V)
N=turn(A,V)
critical=F(1,4)
best=F(9,2)


def energy(rows):
    return 24-sum(sum(p*q*GRAM[x^y] for x,p in row.items() for y,q in row.items())
                  for row in rows)/16


def state(t):
    return [{z:(1-t)*int(z in p)+t*int(z in q) for z in set(p+q)}
            for p,q in zip(A,N)]


def staircase(a,b,n):
    assert 0<=a<b<=1 and n>0
    dt=(b-a)/n
    M=state(a)
    h=cost=energy(M)
    for k in range(n):
        for j in range(3):
            x,y=V[0],V[j+1]
            for row,r,s in [(M[I[j]],x,y),(M[I[j+1]],y,x)]:
                row[r]-=dt
                row[s]=row.get(s,0)+dt
                assert all(0<=w<=1 for w in row.values()) and sum(row.values())==4
            c=energy(M)
            q=2*L[x^y]*dt*dt/4
            u=max(0,min(1,(c-cost+q)/(2*q)))
            h=max(h,cost*(1-u)+c*u+q*u*(1-u))
            cost=c
        assert all(row.get(z,0)==target.get(z,0) for row,target in zip(M,state(a+(k+1)*dt))
                   for z in row.keys()|target.keys())
    return h


if __name__=='__main__':
    print('Uniform finite staircases: N, pair steps, excess over 9/2')
    for n in (1,4,16,64,256):
        h=staircase(F(0),F(1),n)
        assert 0<h-best<=F(60,n)
        print(n,3*n,h-best)
    print('One-sided layers: side, j, mesh, slack at nearest end, actual maximum')
    for radius,side in [(critical,-1),(1-critical,1)]:
        for j in (0,1,2,16,1024):
            a,b=sorted(critical+side*radius/u for u in (j+1,j+2))
            margin=8*(radius/(j+2))**2
            mesh=(b-a)/64
            assert 60*mesh<margin
            h=staircase(a,b,64)
            assert h<best
            print(side,j,mesh,margin,h)
    assert all(gap(t)==2 for t in A)
    assert min(F(d*d,4*g) for j in (2,3,4) for d,g,v in cycles(A,j) if v!=V)==F(2,3)
    assert all(F((2*j+4)**2,36*j)>F(2,3) for j in range(2,9))
    print('Truncated layers: J, pair steps, exact excess, lower bound, upper bound')
    for J in (1,2,4,8):
        peak=F(0)
        for radius,side in [(critical,-1),(1-critical,1)]:
            for j in range(J):
                a,b=sorted(critical+side*radius/u for u in (j+1,j+2))
                peak=max(peak,staircase(a,b,64))
            a,b=sorted((critical,critical+side*radius/(J+1)))
            peak=max(peak,staircase(a,b,J))
        n=390*J
        lo,hi=F(1,512*n*n),F(45,J*(J+1))
        assert lo<=peak-best<=hi
        print(J,n,peak-best,lo,hi)
    print('PASS')
