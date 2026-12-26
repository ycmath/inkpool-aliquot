"""Check the two detour score gaps and the full vector version of (3)."""
from fractions import Fraction as F
from coordinates import P,S,K,T,Z,covers,score
from residual import enumerate_cases,active
from alternative import cols,atom_vectors

if not __debug__:
    raise RuntimeError('enable assertions')


def detour():
    B=((0,1,3,7),(2,6,10,11))
    for j in (0,1):
        assert set(B[j]) == set(0 if t==6 else 6 if t==0 else t for t in P[j])
    for X in (S,P):
        for u in (F(0),F(1,5)):
            gaps=[]
            for i in range(2):
                row=[(1-u*(1+int(X==S)))*a/4 + u*(b*int(X==S)+c)/4
                     for a,b,c in zip(score(X[i]),score(P[i]),score(B[i]))]
                gaps.append(min(row[z] for z in X[i])-max(row[z] for z in Z if z not in X[i]))
            if X==S:
                assert gaps==([F(1),F(11,5)] if u else [3,3])
            else:
                assert gaps==([F(6,5)]*2 if u else [2,2])
            print('T' if X==S else 'L',str(u),'row gaps',*gaps)
    assert F(147,50)>F(26,9)


def direct():
    norm={(case,b,z):v for case,b,z,p,u,q,v in enumerate_cases()}
    assert len(norm)==2220
    cases=tests=0
    for case,R in enumerate(covers(set(Z)-set(K))):
        if not (active(R,2) and active(R,4)):
            continue
        cases+=1
        data=cols(R)
        for b,t in enumerate(T+R):
            if b>=2:
                assert min(score(t)[z] for z in t)-max(score(t)[z]for z in Z if z not in t)==24
            actual,theta=atom_vectors(b,t,*data,tilt=F(3,4))
            assert 0<=theta<1
            for z in Z:
                assert actual[z]==norm.get((case,b,z),0)
                tests+=1
    assert cases==10 and tests==2560
    print('Full vectors match the Gram expansion on all',tests,'atoms.')
    print('PASS')


if __name__=='__main__':
    detour()
    direct()
