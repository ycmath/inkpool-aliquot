"""One exact perturbation per graph, using true sign words of larger dimension."""
from fractions import Fraction as F
from girth import ring, example, detect
from minimax import solve, neighbors

if not __debug__:
    raise RuntimeError("enable assertions")


def test(n):
    edges = ring(n)
    m,Y,M = example(edges)
    K,tags,E,B,d = detect(m,Y,M)
    R = 1024
    repeats = ((1<<(m*R))-1)//((1<<m)-1)
    # One actual sign entry in one label is flipped after repetition.
    W = [y*repeats ^ int(i==0) for i,y in enumerate(Y)]
    K2 = [[(R*m-2*(x^y).bit_count())**2//2 for y in W] for x in W]
    eta = max(abs(K2[i][j]-K[i][j]*R*R) for i in range(len(Y)) for j in range(len(Y)))
    rho = 32*n*eta
    assert 0<2*rho<F(R*R*d*d,B)
    assert all((K2[i][j]>B*R*R//4)==(tags[i]==tags[j])
               for i in range(len(Y)) for j in range(len(Y)))
    rays = []
    for I,z in neighbors(M,n):
        D=Q=0
        for i,x,y in zip(I,z,z[-1:]+z[:-1]):
            D+=sum(K2[a][x]-K2[a][y] for a in M[i])
            Q+=K2[x][x]+K2[y][y]-2*K2[x][y]
        t = max(0,min(1,F(D,Q)))
        rays.append((2*t*D-t*t*Q,len(I),I,z))
    h,k,I,z = min(rays)
    assert k==n and all(k1==n for h1,k1,*_ in rays if h1==h)
    assert abs(h-F(n*R*R*d*d,B))<=rho
    assert all(h1>h for h1,k1,*_ in rays if k1<n)
    # Check that a winning first rotation extends by the second layer.
    A=list(M)
    def total():
        return sum(K2[x][y] for t in A for x in t for y in t)
    start=total()
    for step in range(2):
        d1=q1=0
        base=start-total()
        for i,x,y in zip(I,z,z[-1:]+z[:-1]):
            d1+=sum(K2[a][x]-K2[a][y] for a in A[i])
            q1+=K2[x][x]+K2[y][y]-2*K2[x][y]
            A[i]=tuple(sorted((set(A[i])-{x})|{y}))
        t1=max(0,min(1,F(d1,q1)))
        assert base+2*d1-q1==start-total()
        assert base+2*t1*d1-t1*t1*q1<=h
        if not step:
            z=tuple(next(y for y in A[i] if tags[y]==tags[x]) for i,x in zip(I,z))
    def pure(state):
        return all(len({tags[z] for z in row})==1 for row in state)
    assert pure(A)
    if n==3:
        assert solve(K2,M,pure,n)[0]==h
    print('cycle',n,'sign length',m*R,'eta',eta,'2rho',2*rho,'gap',F(R*R*d*d,B),
          'winning width',k,'height',h,'rays',len(rays))


if __name__=='__main__':
    for n in [3,4,5]:
        test(n)
    print('PASS')
