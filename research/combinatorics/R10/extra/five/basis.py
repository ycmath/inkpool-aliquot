"""Incremental lifting for minimal balanced multisets of binary columns."""
from itertools import product,permutations
from collections import Counter
from itertools import combinations
def lifts(a,j):
    for b in product((0,1<<j),repeat=len(a)):
        yield tuple(sorted(x|y for x,y in zip(a,b)))
def transforms(n,fix=False):
    m=1<<n
    for p in permutations(range(n-int(fix))):
        if fix:p=p+(n-1,)
        perm=[sum(((w>>v)&1)<<i for i,v in enumerate(p)) for w in range(m)]
        for k in range(m):
            yield bytes(a^k for a in perm)+bytes(256-m)
def lift(atoms,n,verbose=False):
    bit=1<<(n-1)
    s={bytes(a) for u in atoms for a in lifts(u,n-1)}
    group=list(transforms(n,True))
    def orbit(a):
        return {bytes(sorted(a.translate(g))) for g in group}
    def h(a):
        return len(a)//2-sum(w<bit for w in a)
    def portion(a):
        assert a and max(Counter(a).values())<16
        return sum(1<<(5*w) for w in a)
    while True:
        assert all(len(x)%2==0 and abs(h(x))<=3 for x in s)
        assert all(len(x)<1<<6 for x in s)
        visited=set()
        reps=[]
        for a in sorted(s):
            if a not in visited:
                visited.update(orbit(a))
                if h(a):reps.append(a)
        if verbose:print('n',n,len(s),len(reps),sorted(Counter(h(x) for x in s).items()),flush=True)
        more=set()
        for a in reps:
            for b in s:
                if h(b)*h(a)<0:more.add(bytes(sorted(a+b)))
        s0=len(s)
        visited=set()
        neg=sum(1<<(5*i+4) for i in range(bit*2))
        def subset(x,y):
            return (((y|neg)-x)&neg)==neg
        lists={d:[portion(a) for a in sorted(s,key=len) if 0<=h(a)<=d] for d in range(4)}
        for c in sorted(more,key=lambda v:(len(v),v)):
            assert len(c)%2==0 and abs(h(c))<=3
            if c in visited or c in s:continue
            d=h(c)
            x=portion(c if d>=0 else [v^bit for v in c])
            if any(subset(t,x) for t in lists[abs(d)]):
                continue
            r=orbit(c);visited.update(r);s.update(r)
            for a in r:
                if h(a)>=0:
                    for i in range(h(a),4):lists[i].append(portion(a))
        if s0==len(s):
            assert all(bytes(sorted(a.translate(g))) in s for a in s for g in group)
            break
    return sorted((a for a in s if not h(a)),key=lambda v:(len(v),v))
if __name__=='__main__':
    a=[(0,1)]
    for i in range(2,6):
        a=lift(a,i,True)
        print('atoms',len(a),sorted(Counter(map(len,a)).items()),flush=True)
        print('orbits',flush=True)
        seen=set()
        gg=list(transforms(i))
        for u in a:
            if u not in seen:
                z={bytes(sorted(u.translate(g))) for g in gg}
                def balanced(v):
                    return all(2*sum(w>>j&1 for w in v)==len(v) for j in range(i))
                assert balanced(u) and not any(balanced(v) for k in range(2,len(u),2) for v in combinations(u,k))
                print(len(z),list(u),flush=True)
                seen.update(z)
        assert seen==set(a)
    open('atoms.txt','w').write('\n'.join(' '.join(map(str,u)) for u in a)+'\n')

