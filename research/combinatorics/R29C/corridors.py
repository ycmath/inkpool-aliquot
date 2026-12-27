"""A single reversible unit-edge graph, with no edge forbidden in two worlds."""
from collections import Counter,deque
from itertools import combinations
from math import comb
if not __debug__:
    raise RuntimeError("enable assertions")


class Device:
    def __init__(self,N,t,sizes):
        assert N & (N-1)==0 and t>=2 and sizes
        assert all(d & (d-1)==0 and t<d<N for d in sizes)
        assert sizes==sorted(set(sizes))
        self.N,self.t,self.n,self.sizes=N,t,N*N,sizes
        self.gap=(N+1)*(len(sizes)+1)
        self.M=tuple(range(self.n))
        self.unit=[1<<x for x in self.M]
        self.lines=[frozenset(i*N+j for j in range(N)) for i in range(N)]
        self.lines.extend(frozenset(i*N+j for i in range(N)) for j in range(N))
        self.layers=[self.cosets(d) for d in sizes]
        self.adj=[[],[]]
        self.edges=0
        for line in self.lines:
            self.branch(line,self.n,0)
        self.branch(self.M,self.n,self.gap)
        for i,layer in enumerate(self.layers):
            for block in layer:
                self.branch(block,self.base(i),1)

    def base(self,i):
        return self.n+self.t*self.gap+i*(self.N+1)

    def cosets(self,d):
        left=set(self.M)
        blocks=[]
        while left:
            x=min(left)
            block=frozenset(x^(i*self.N+i) for i in range(d))
            assert block<=left
            left.difference_update(block)
            blocks.append(block)
        return blocks

    def node(self):
        self.adj.append([])
        return len(self.adj)-1

    def edge(self,a,b,banned=0):
        assert banned.bit_count()<=1
        self.adj[a].append((b,banned))
        self.adj[b].append((a,banned))
        self.edges+=1

    def branch(self,inside,length,bypass):
        inside=set(inside)
        a=0
        for j in range(length):
            b=1 if j+1==length else self.node()
            if j>=self.n:
                self.edge(a,b)
            elif j not in inside:
                self.edge(a,b,self.unit[j])
            elif not bypass:
                self.edge(a,b)
            else:
                self.edge(a,b,self.unit[j])
                u=a
                for _ in range(bypass):
                    v=self.node()
                    self.edge(u,v)
                    u=v
                self.edge(u,b)
            a=b

    def bfs(self,U):
        forbidden=sum(self.unit[x] for x in set(U))
        dist={0:0}
        todo=deque([0])
        while todo:
            a=todo.popleft()
            for b,banned in self.adj[a]:
                if b not in dist and not banned & forbidden:
                    if b==1:
                        return dist[a]+1
                    dist[b]=dist[a]+1
                    todo.append(b)
        raise AssertionError("no route")

    def distance(self,U):
        S=set(U)
        if any(S<=line for line in self.lines):
            return self.n
        best=self.n+self.gap*len(S)
        for i,layer in enumerate(self.layers):
            if any(S<=block for block in layer):
                best=min(best,self.base(i)+len(S))
        return best


def check_graph(D):
    # The entire reachable family up to the tested budgets is computed
    # from the formula below. BFS is a separate check on selected subsets.
    us={(),tuple(D.M),tuple(range(D.N)),tuple(range(0,D.n,D.N)),(0,1,D.N)}
    for layer in D.layers:
        for block in layer[:2]:
            a=sorted(block)
            for k in range(1,len(block)+1):
                us.add(tuple(a[:k]))
            us.add(tuple(sorted(set(a)|{a[-1]^1})))
    for k in range(1,D.t+3):
        us.add(tuple(i*(D.N+2) for i in range(k)))
    for U in sorted(us):
        assert D.bfs(U)==D.distance(U)
    print("grid",D.N,"worlds",D.n,"t",D.t,"sizes",D.sizes,"vertices",len(D.adj),
          "edges",D.edges,"BFS checks",len(us))


def small_exact(D):
    # If a set is minimally forbidden, every deletion belongs to this list.
    # Enumerate its one-point extensions and test all immediate deletions.
    assert D.n==64 and D.t==2
    for r in (2,3,4):
        budget=D.base(0)+r
        good={0,*D.unit}
        good.update(a|b for a,b in combinations(D.unit,2))
        for block in D.lines+D.layers[0]:
            U=sum(D.unit[x] for x in block)
            k=U
            while k:
                if len(block)==D.N or k.bit_count()<=r:
                    good.add(k)
                k=(k-1)&U
        # Every nonempty minimal failure is generated exactly once by
        # adding its largest world. No need to enumerate 2^64 subsets.
        failures=Counter()
        for k in good:
            for j in range(k.bit_length(),D.n):
                u=k|D.unit[j]
                if u in good:
                    continue
                v=k
                while v:
                    if u^(v&-v) not in good:
                        break
                    v&=v-1
                if not v:
                    failures[u.bit_count()]+=1
        assert sum(k.bit_count()==8 for k in good)==16
        assert sum(k.bit_count()==2 for k in good)==comb(64,2)
        assert max(failures)=={2:3,3:4,4:3}[r]
        print("budget",budget,"sets",len(good),"minimal failures",sorted(failures.items()))


def schedule(D):
    for i,size in enumerate(D.sizes):
        block=D.layers[i][0]
        for r in range(D.t,size):
            U=tuple(sorted(block)[:r]+[max(block)])
            B=D.base(i)+r
            assert len(set(U))==r+1 and D.bfs(U)>B
            assert all(D.distance(set(U)-{x})<=B for x in U)
        print("band",i,"budget",D.base(i)+D.t,"to",D.base(i)+size-1,
              "verified failing sets of sizes",D.t+1,"to",size)


if __name__=="__main__":
    D=Device(8,2,[4])
    check_graph(D)
    small_exact(D)
    schedule(D)
    for t in (2,3):
        D=Device(16,t,[4,8])
        check_graph(D)
        schedule(D)
    print("PASS")
