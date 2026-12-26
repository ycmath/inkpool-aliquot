"""Independent finite checks for binary-character edge counts. Standard library only.
Run python3 binary.py | cmp - binary.json to reproduce the checks.
Each edge tuple (u,v,a,b) requires a·c_u XOR b·c_v = g_e in F_2.
The offset includes any sign reversals and the target crossing bit.
All counts distinguish edge labels. No seed, sampling or external data.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import cache
from math import factorial,perm,prod
import json
assert __debug__

def dot(x,y):return (x&y).bit_count()&1

def fwht(h):
    a=list(h);n=len(a);d=1
    while d<n:
        for b in range(0,n,2*d):
            for i in range(b,b+d):
                u,v=a[i],a[i+d]
                a[i],a[i+d]=u+v,u-v
        d*=2
    return a

def xor_sum(L):
    v=0
    for a in L:v^=a
    return v

def basis(words):
    piv={}
    for x in words:
        while x:
            d=x.bit_length()
            if d not in piv:
                piv[d]=x;break
            x^=piv[d]
    return tuple(piv.values())

def span(B):
    U={0}
    for b in B:U|={x^b for x in U}
    return U

def masks(bits):
    out=[0]
    for i in bits:out += [x|(1<<i) for x in out]
    return out

@cache
def local(n,A):
    """Direct recursion through all ordered injections, with a bit histogram."""
    assert n>1 and n&(n-1)==0 and all(0<a<n for a in A)
    h=[0]*(1<<len(A))
    table=[[dot(a,c)<<j for c in range(n)] for j,a in enumerate(A)]
    def go(j,free,x):
        if j==len(A):
            h[x]+=1;return
        rest=free
        while rest:
            bit=rest&-rest;rest^=bit
            go(j+1,free^bit,x|table[j][bit.bit_length()-1])
    go(0,(1<<n)-1,0)
    assert sum(h)==perm(n,len(A))
    # Independent moment calculation via deletion of one row and inclusion-exclusion.
    @cache
    def numerator(T):
        if not T:return 1
        a=T[0];R=T[1:]
        return (n*numerator(R) if a==0 else 0)-sum(
            numerator(R[:i]+(b^a,)+R[i+1:]) for i,b in enumerate(R))
    z=[]
    for t,coef in enumerate(fwht(h)):
        T=tuple(a for j,a in enumerate(A) if t>>j&1)
        moment=Q(numerator(T),perm(n,len(T)))
        assert moment==Q(coef,sum(h))
        assert bool(moment)==(xor_sum(T)==0)
        z.append(moment)
    return tuple(h),tuple(z)

def experiment(name,ranks,edges,expected_k,ladder=None,circuit=None):
    n=[1<<r for r in ranks];s=len(edges);N=1<<s
    ports=[[] for _ in n]
    for i,(u,v,a,b) in enumerate(edges):
        assert u!=v
        ports[u].append((i,a));ports[v].append((i,b))
    D=prod(perm(n[j],len(z)) for j,z in enumerate(ports))
    hist={0:1}
    gamma=[Q(1)]*N
    K=set(range(N))
    for j,slots in enumerate(ports):
        ids=[e for e,a in slots];A=tuple(a for e,a in slots)
        assert len(slots)<=n[j]
        h,H=local(n[j],A)
        lift=masks(ids);local_weight=[(lift[i],z) for i,z in enumerate(h) if z]
        # Combine the assignments by XOR convolution, without using transforms.
        nxt=Counter()
        for x,p in hist.items():
            for y,q in local_weight:nxt[x^y]+=p*q
        hist=nxt
        for x in range(N):
            pattern=sum(((x>>i)&1)<<b for b,i in enumerate(ids))
            typ=xor_sum(a for i,a in slots if x>>i&1)
            if typ:K.discard(x)
            gamma[x]*=H[pattern]
    F=[hist.get(g,0) for g in range(N)]
    G=fwht(F)
    assert sum(F)==D and set(x for x,z in enumerate(G) if z)==K
    assert all(Q(G[x],D)==gamma[x] for x in range(N))
    assert all(z==N*f for z,f in zip(fwht(G),F))

    # For every subprofile J, erase the edge i from a previously computed
    # parent. Each partial assignment has (n_u-d_u(J))(n_v-d_v(J)) extensions.
    # Integer marginalisation is separate from the predicted Fourier support.
    inc=[sum(1<<e for e,a in slots) for slots in ports]
    sub={N-1:F}
    cases=0
    for J in range(N-1,-1,-1):
        deg=[(J&v).bit_count() for v in inc]
        total=prod(perm(a,b) for a,b in zip(n,deg))
        if J!=N-1:
            i=((N-1)^J).bit_length()-1
            u,v,_,_=edges[i]
            ext=(n[u]-deg[u])*(n[v]-deg[v])
            old=sub[J|(1<<i)];new=[]
            pos=(J&((1<<i)-1)).bit_count();bit=1<<pos
            for t in range(len(old)//2):
                h=(t&(bit-1))|((t>>pos)<<(pos+1))
                val,rem=divmod(old[h]+old[h+bit],ext)
                assert not rem
                new.append(val)
            sub[J]=new
        info=sub[J]
        assert sum(info)==total
        M=masks(i for i in range(s) if J>>i&1)
        assert all(y*D==G[x]*total for x,y in zip(M,fwht(info)))
        if J.bit_count()<expected_k and (ladder or circuit):
            assert min(info)==max(info)
        cases+=len(info)
    assert cases==3**s
    # Subset inversion extracts each signed coefficient at offset zero.
    inv=[Q(sub[J][0]*(1<<J.bit_count()),prod(perm(a,(J&b).bit_count()) for a,b in zip(n,inc)))
         for J in range(N)]
    for i in range(s):
        for J in range(N):
            if J>>i&1:inv[J]-=inv[J^(1<<i)]
    assert inv==gamma

    # Uniform offsets. Aggregate actual full counts within each observed
    # functional class and check the conditional mean and global squared error.
    # Constant subcounts add no information. Compare observed and predicted
    # equivalence classes at every k, even where no new basis vector enters.
    varying=[J for J,H in sub.items() if min(H)!=max(H)]
    trace=[];seen=-1
    for k in range(s+1):
        B=basis(sorted(x for x in K if x.bit_count()<=k))
        U=span(B)
        groups=defaultdict(list)
        observed={}
        rows=[(sub[J],[i for i in range(s) if J>>i&1])
              for J in varying if J.bit_count()<=k]
        for g in range(N):
            code=sum(dot(b,g)<<j for j,b in enumerate(B))
            values=tuple(H[sum(((g>>i)&1)<<j for j,i in enumerate(ids))]
                         for H,ids in rows)
            assert observed.setdefault(values,code)==code
            groups[code].append(g)
        assert len(observed)==len(groups)==1<<len(B)
        if len(B)==seen:continue
        seen=len(B)
        estimated=fwht([v if i in U else 0 for i,v in enumerate(G)])
        for C in groups.values():
            y=sum(F[g] for g in C)*N
            assert all(y==len(C)*estimated[g] for g in C)
        mse=Q(sum((F[g]*N-estimated[g])**2 for g in range(N)),D*D*N)
        assert mse==sum(gamma[x]**2 for x in K-U)
        trace.append(dict(k=k,dimension=len(B),normalized_mse=str(mse)))
    assert trace[-1]['k']==expected_k and U==K, (name, trace)
    out=dict(case=name,ranks=ranks,edges=edges,total_injection_count=D,offsets=N,
             subprofile_offsets=cases,full_count_histogram=dict(sorted(Counter(F).items())),
             kernel_dimension=seen,threshold=expected_k,filtration=trace)
    if name=='triangle_repeated':
        assert gamma[-1]==-Q(1,3*7*15) and F[0]<F[1]
    if ladder:
        t=ladder
        assert len(edges)==3*t and K=={0,N-1}
        assert F[0]==72**t+8**t and F[1]==72**t-8**t
        assert gamma[-1]==Q(1,9**t)
        # Ordinary cycles are generated by two doubled-rung pairs and t-1 squares.
        Z={x for x in range(N) if not any(dot(m,x) for m in inc)}
        B=basis(sorted(x for x in Z if x.bit_count()<=4))
        assert len(B)==t+1 and span(B)==Z
        out['ordinary_dimension']=len(B)
        out['ordinary_generators_le_4']=B
    if circuit:
        r=circuit
        assert K=={0,N-1} and gamma[-1]==Q(factorial(r),perm((1<<r)-1,r))**2
    return out

def ladder(t):
    G=[(i,i+t) for i in range(t)]+[(0,t),(t-1,2*t-1)]
    G+=[(a+i,a+i+1) for a in (0,t) for i in range(t-1)]
    degrees=Counter();E=[]
    for u,v in G:
        degrees[u]+=1;degrees[v]+=1
        E.append((u,v,degrees[u],degrees[v]))
    assert len(degrees)==2*t and set(degrees.values())=={3}
    return experiment('ladder_'+str(t),[2]*(2*t),E,3*t,ladder=t)

def parallel(name,r,A,k,circuit=None):
    return experiment(name,[r,r],[(0,1,a,a) for a in A],k,circuit=circuit)

def main():
    cases=[parallel('four_equal',2,[1]*4,2)]
    for r in (2,3,4):
        axes=[1<<i for i in range(r)]+[(1<<r)-1]
        cases.append(parallel('axes_plus_sum_'+str(r),r,axes,r+1,circuit=r))
    for r in (3,4):
        cases.append(parallel('repeated_and_triple_'+str(r),r,[1,1,2,4,6],3))
    # An odd cycle of pairs gives a negative coefficient at the full set.
    cases.append(experiment('triangle_repeated',[2,3,4],
                 [(0,1,1,1),(1,2,1,1),(2,0,1,1)],3))
    # The initial trial with [1,2,3,4,7] has nonzero total XOR and one
    # common nontrivial kernel word. Retain it as a negative control.
    for name,B,k in [('mixed_3_4_short', [1,2,3,4,7], 3),
                     ('mixed_3_4_short_b', [1,2,4,8,12], 3),
                     ('mixed_3_4_zero', [1,2,4,8,13], 0),
                     ('mixed_3_4', [1,2,4,8,15], 5)]:
        cases.append(experiment(name,[3,4],[(0,1,a,b) for a,b in zip(
               [1,1,2,4,6],B)],k))
    cases.extend(ladder(t) for t in (2,3,4))
    print(json.dumps(dict(seed=None,convention='characters XOR to the prescribed offset',
        cases=cases,total_offsets=sum(e['offsets'] for e in cases),
        total_subprofile_offsets=sum(e['subprofile_offsets'] for e in cases)),indent=2))
if __name__=='__main__':main()
