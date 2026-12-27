"""Extract shortest contexts; compare with the universal quotient criterion."""
from itertools import combinations
from collections import deque
from nonlinear import universal,refines

if not __debug__:
    raise RuntimeError("enable assertions")


def detect(views,f):
    n=len(f)
    todo=deque()
    seen=set()
    for i,j in combinations(range(len(views)),2):
        q=universal(n,[views[i],views[j]])
        for x,y in combinations(range(n),2):
            if q[x]==q[y] and (x,y) not in seen:
                todo.append((x,y,(i,j),(x,y),()))
                seen.add((x,y))
    ops=[]
    for i,(a,b) in enumerate(views):
        idx={k:j for j,k in enumerate(zip(a,b))}
        ops.append((a,b,idx))
    while todo:
        x,y,seed,start,word=todo.popleft()
        if f[x]!=f[y]:
            used=set(seed)|{v[0] for v in word}
            assert not refines(universal(n,[views[i] for i in sorted(used)]),f)
            return seed,start,word,(x,y)
        for i,(a,b,idx) in enumerate(ops):
            for side in range(2):
                # Only one fixed representative per retained constant value.
                for c in sorted(set(b if side==0 else a)):
                    def tr(z):
                        return idx[a[z],c] if side==0 else idx[c,b[z]]
                    v,w=tr(x),tr(y)
                    if v==w or (v,w) in seen:
                        continue
                    seen.add((v,w))
                    todo.append((v,w,seed,start,word+((i,side,c),)))
    return None


def example(k):
    m=k-1
    states=[(x>>2,(x>>1)&1,x&1) for x in range(1<<(m+2))]
    f=[int(c and L==(1<<m)-1) for L,c,z in states]
    views=[([(L&~(1<<h),c,z) for L,c,z in states],
            [(L>>h)&1 for L,c,z in states]) for h in range(m)]
    views.append(([(L,c if L else z) for L,c,z in states],
                  [z if L else c for L,c,z in states]))
    w=detect(views,f)
    assert len(w[2])==k-2
    assert all(detect(views[:j]+views[j+1:],f) is None for j in range(k))
    print(k,"seed, start, steps (index, moving side, fixed value), end",w)


def all_tasks():
    views=[((0,0,1,1),(0,1,0,1)),((0,0,1,1),(0,1,1,0)),((0,1,0,1),(0,1,1,0))]
    for k in range(1,4):
        for split in combinations(views,k):
            q=universal(4,split)
            for mask in range(16):
                task=[mask>>i&1 for i in range(4)]
                assert (detect(split,task) is None)==refines(q,task)
    print("all 112 four-state view and binary-task choices agree")


if __name__=="__main__":
    all_tasks()
    for k in range(3,7):
        example(k)
    print("PASS")
