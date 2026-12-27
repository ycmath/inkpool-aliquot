"""One graph for every bounded sequence of conflict orders.
Uses residues mod 2p as the two grid coordinates."""
from corridors import Device,check_graph
from itertools import combinations,product


class Slopes(Device):
    def __init__(self,p,t):
        assert p>=3 and all(p%i for i in range(2,p)) and 2<=t<p
        self.p=p
        self.N=N=2*p
        self.t=t
        self.n=N*N
        self.M=tuple(range(self.n))
        self.unit=[1<<x for x in self.M]
        self.lines=[frozenset(i*N+j for j in range(N)) for i in range(N)]
        self.lines.extend(frozenset(i*N+j for i in range(N)) for j in range(N))
        axes=sorted({tuple(sorted({i,pow(i,-1,p)})) for i in range(1,p)})
        assert len(axes)==(p+1)//2
        self.sizes=[p]*len(axes)
        self.gap=(N+1)*(len(axes)+1)
        self.layers=[]
        for axis in axes:
            layer=[]
            for c in axis:
                left=set(self.M)
                while left:
                    a,b=divmod(min(left),N)
                    block=frozenset((a+2*j)%N*N+(b+2*c*j)%N for j in range(p))
                    assert len(block)==p and block<=left
                    layer.append(block)
                    left.difference_update(block)
            self.layers.append(layer)
            assert {frozenset((x%N)*N+x//N for x in b) for b in layer}==set(layer)
        lines=self.lines+sum(self.layers,[])
        assert all(len(a&b)<=1 for a,b in combinations(lines,2))
        self.adj=[[],[]]
        self.edges=0
        for line in self.lines:
            self.branch(line,self.n,0)
        self.branch(self.M,self.n,self.gap)
        for i,layer in enumerate(self.layers):
            for block in layer:
                self.branch(block,self.base(i),1)


def verify(D):
    k=len(D.layers)
    print("layers",k,"cosets",list(map(len,D.layers)))
    # Compare graph distances for the larger obstruction and each
    # of its immediate deletions. Reuse these for all schedules.
    selected={}
    for i,layer in enumerate(D.layers):
        for size in range(D.t+1,D.p+1):
            B=D.base(i)+size-1
            U=sorted(layer[0])[:size]
            assert D.bfs(U)>B
            assert all(D.bfs(set(U)-{x})<=B for x in U)
            selected[i,size]=B
    count=0
    for word in product(range(D.t+1,D.p+1),repeat=k):
        budgets=[selected[i,a] for i,a in enumerate(word)]
        assert all(a<b for a,b in zip(budgets,budgets[1:]))
        assert budgets[-1]<D.n+(D.t+1)*D.gap
        count+=1
    print("schedules",count,"witnesses",len(selected))
    if D.p==5 and D.t==2:
        print("example 5,3,5",[selected[i,a] for i,a in enumerate([5,3,5])])


if __name__=="__main__":
    for p,t in [(5,2),(5,3),(7,3)]:
        D=Slopes(p,t)
        check_graph(D)
        verify(D)
    print("PASS")
