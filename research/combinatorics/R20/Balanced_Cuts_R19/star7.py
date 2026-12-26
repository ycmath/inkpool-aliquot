"""Exact local checks for the reachable star + 7/4 case. Python 3.10+, no dependencies."""
from fractions import Fraction
from itertools import combinations
if not __debug__:raise RuntimeError('Enable assertions')
Z=range(32)
I=range(6)
Y=[[1-2*((z>>i)&1) for i in I] for z in Z]
P=[(-1)**z.bit_count() for z in Z]
triples=list(combinations(I,3))
def ip(y,z):
    r=(y^z).bit_count()
    return (15,5,-1,-3)[min(r,6-r)]
def pattern(z,t):
    i,j,k=t
    return Y[z][i]*Y[z][j],Y[z][i]*Y[z][k]
def check(A,coreN,minGap,extra,M=None,bound=None):
    score=[Fraction(sum(ip(a,z) for a in A),4)for z in Z]
    inside=min(score[a]for a in A)
    present={t:frozenset(pattern(a,t) for a in A)for t in triples}
    core={t for t in triples if len(present[t])==4}
    assert len(core)==coreN
    assert all(any(t not in core for t in combinations(q,3)) for q in combinations(I,4))
    outside=set(Z)-set(A)
    n={z:sum(pattern(z,t) not in present[t] for t in triples) for z in outside}
    d={z:inside-score[z] for z in outside}
    assert min(d.values())==minGap
    excess=max(n[z]-2*d[z] for z in outside)
    assert excess<=extra
    print(A, 'core', sorted(core), 'min gap', minGap, 'max n-2d', excess)
    if M is None:return
    def res(z):
        return Fraction(sum((6*P[z]*Y[z][j]-sum(Y[z][i]*M[i][j]for i in I))**2 for j in I),36)
    assert not any(res(a)for a in A)
    peak=max(res(z)for z in outside)
    assert peak<=bound
    print('max squared residual',peak)
# M equals 6 times the interpolation matrix. Each row of Y acts on M from the left.
star=[
    [0,6,6,6,6,6],[6,0,6,6,6,6],[6,6,0,6,6,6],
    [-2,-2,-2,-4,-4,-4],[-2,-2,-2,-4,-4,-4],[-2,-2,-2,-4,-4,-4]]
seven=[
    [0,-6,6,-6,6,6],[0,3,-3,0,0,0],[0,-3,3,0,0,0],
    [-6,-6,6,0,6,6],[0,0,0,0,3,3],[0,0,0,0,3,3]]
if __name__=='__main__':
    check((0,1,2,3),4,6,0)
    check((0,1,2,4),1,3,2,star,96)
    check((3,5,10,11),0,1,3,seven,64)
    ell=Fraction(1,4)
    total=25+8*ell*(1+5*ell/2)+(30+16)*ell**2
    assert total==Fraction(249,8)<32
    print('H upper bound',total/8)
