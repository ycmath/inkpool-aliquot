"""Check whether optimal second corrections can preserve unknown extra products."""
from order import F,up,product,row,Path,json,sys
def setup(a,b,c):
    ns=[sum(1+(x&1) for x in range(1,8) if all((v&x).bit_count()%2==d for v,d in zip((a,b,c),p))) for p in product((0,1), repeat=3)]
    assert sorted(ns)==[0,1,1,1,2,2,2,2]
    ranges=list(product(*(range(m+1) for m in ns)))
    def dot(u,d):return sum(q for i,q in enumerate(u) if (i&d).bit_count()%2)
    E=[x for x in ranges if not dot(x,4)%2 and dot(x,2)%2]
    C=[u for u in ranges if sum(u) in (2,4) and all(sum(u)+dot(ns,d)-2*dot(u,d)>=6 for d in (2,6))]
    q=F(11,2) if a==1 else F(28,3) if b==1 else F(7)
    return ns,E,C,q,{v:dot(v,1)%2 for v in E}
def find(ns,E,C,q,cost):
    from scipy.optimize import linprog
    A=[[row(ns,u,v) for v in E] for u in C]
    z=linprog(list(cost.values()),A_eq=A+[[1]*len(E)],b_eq=[1]*len(C)+[q])
    assert z.success
    pack=lambda X,Z:[[*x,str(up(y))]for x,y in zip(X,Z)if up(y)]
    return [pack(E,z.x),pack(C,z.eqlin.marginals),str(up(z.eqlin.marginals[-1]))]
def check(ns,E,C,q,cost,P):
    unpack=lambda Z:{tuple(x[:-1]):F(x[-1]) for x in Z}
    W,D=map(unpack,P[:2]);y=F(P[2])
    assert W.keys()<=set(E) and D.keys()<=set(C)
    assert min(W.values())>0 and sum(W.values())==q
    assert all(sum(q*row(ns,u,v) for v,q in W.items())==1 for u in C)
    assert all(sum(q*row(ns,u,v) for u,q in D.items())+y<=cost[v] for v in E)
    d=sum(w*cost[v] for v,w in W.items())
    assert d==sum(D.values())+y*q and 0<d<q
    return d
if __name__=='__main__':
    path=Path(__file__).with_name('shield.json')
    draw='--find' in sys.argv
    data={} if draw else json.loads(path.read_text())
    print('T,R,B,heavy,q,d_min')
    for x in [(2,4,1),(2,4,3),(2,4,5),(2,4,7),(2,1,4),(1,2,4)]:
        key=''.join(map(str,x))
        args=setup(*x)
        if draw:data[key]=find(*args)
        heavy=next(i for i in range(1,8) if (x[0] if i&4 else 0)^(x[1] if i&2 else 0)^(x[2] if i&1 else 0)==1)
        print(*x,heavy,args[-2],check(*args,data[key]),sep=',')
    if draw:path.write_text(json.dumps(data,separators=(',',':'))+'\n')
