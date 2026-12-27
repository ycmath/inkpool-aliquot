"""Overwrite adjacent address bits 0 and 1 by a known donor, normalized to 00."""
from loops import *
TT=bytes(range(16,256))

def dist(U,m):
    M=models(U)
    goal=[g for g in G if all(act(g,x)==x^m for x in U)]
    @cache
    def steps(A):return [(tuple(sorted(v)),N,turn(v)+TT) for v,N in moves(A,M)]
    seen={I:()}
    layer={I:R}
    for d in range(1,9):
        new={}
        for p,A in layer.items():
            for v,N,t in steps(A):
                h=p.translate(t)
                if h not in seen:
                    seen[h]=seen[p]+(v,)
                    new[h]=N
        layer=new
        found=[]
        for p in layer:
            pt=p+TT
            for g in goal:
                q=g.translate(pt)
                if q in seen:
                    found.append(seen[q]+seen[p][::-1])
                h=invv[g].translate(pt)
                if h in seen:
                    found.append(seen[p]+seen[h][::-1])
        if found:
            w=min(found,key=lambda w:(len(w),w))
            a,g,h=run(w,M)
            assert a==R and h<=17 and g in goal
            return w
    raise AssertionError("radius too small")

invv={g:inv(g)for g in G}

def check_lengths():
    ans={}
    for U in (face,(0,4,8),(0,12),(0,4)):
        row=[]
        for m in (1,2,3):
            w=dist(U,m)
            row.append(len(w))
            print(U,m,len(w),w)
        ans[U]=row
    assert ans=={face:[8,8,14],(0,4,8):[8,8,14],(0,12):[8,8,10],(0,4):[5,5,6]}

questions=tuple(sum(1<<x for x in I if q in S[x]) for q in Q)
INF=99

@cache
def length(B):
    U=[x for x in I if B>>x&1]
    if not U:
        return 0
    if len({x&3 for x in U})>1:
        return INF
    m=U[0]&3
    if m==0:
        return 0
    if len(U)==1 or (len(U)==2 and (U[0]^U[1]).bit_count()==1):
        return 4+m.bit_count()
    if m!=3:
        return 8
    return 10 if len(U)==2 else 14

@cache
def adaptive(B,k):
    ans=length(B)
    if k and ans>0:
        for z in questions:
            C=B&z
            if 0<C<B:
                ans=min(ans,max(adaptive(C,k-1),adaptive(B^C,k-1)))
    return ans

def fixed(qs):
    parts=[65535]
    for q in qs:
        parts=[t for B in parts for t in (B&q,B&~q) if t]
    return max(map(length,parts))

def witness(B,k,lim):
    if length(B)<=lim:
        return tuple(x for x in I if B>>x&1)
    assert k>0
    z=next(z for z in questions if 0<(B&z)<B and
           max(adaptive(B&z,k-1),adaptive(B&~z,k-1))<=lim)
    return [Q[questions.index(z)],witness(B&z,k-1,lim),witness(B&~z,k-1,lim)]

def check():
    check_lengths()
    print("three-question adaptive tree [pair, yes, no] with leaf addresses",witness(65535,3,8))
    for k in range(7):
        a=adaptive(65535,k)
        h,ii=min((fixed(tuple(questions[i]for i in jj)),jj)
                 for jj in combinations(range(16),k))
        assert (a,h)==([(99,99)]*3+[(8,14)]+[(6,6)]*3)[k]
        print("queries",k,"adaptive",a,"fixed",h,"example",tuple(Q[i]for i in ii))
    print("PASS")

if __name__=='__main__':
    check()
