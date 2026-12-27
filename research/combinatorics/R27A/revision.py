"""The same three views with changing readout times. No external data."""
from itertools import permutations, product, combinations
from collections import Counter
from views import kernel, common_coordinates, dimensions, projectors

if not __debug__:
    raise RuntimeError("enable assertions")

X = tuple(range(12))


def labels(fn):
    return tuple(fn(x) for x in X)


def split(first,second):
    assert len(set(zip(first,second)))==len(set(first))*len(set(second))==len(X)
    return kernel(first),kernel(second)


def part(F):
    leaves = common_coordinates(12,F)
    return tuple(tuple(a[i] for a in leaves) for i in X)


def contained(coordinates, task):
    return len(set(zip(coordinates,task))) == len(set(coordinates))


def stabilize(f,maps):
    cur=f
    while True:
        v=labels(lambda x:(cur[x],*(cur[m[x]] for m in maps)))
        ids={}
        nxt=tuple(ids.setdefault(z,len(ids)) for z in v)
        if kernel(nxt)==kernel(cur):
            return nxt
        cur=nxt


def main():
    A=split(labels(lambda x:x%4),labels(lambda x:x//4))
    B=split(labels(lambda x:x%2),labels(lambda x:x//2))
    C=split(labels(lambda x:x%4),labels(lambda x:(x//4+x%2)%3))
    views=dict(A=A,B=B,C=C)
    for size in (1,2,3):
        for subset in combinations(views,size):
            F=[views[t] for t in subset]
            Z=part(F)
            print("".join(subset),dimensions(common_coordinates(12,F)),len(set(Z)))
    g=labels(lambda x:x^1 if x%4<2 else x)
    actions=[labels(lambda x:(x+1)%12),labels(lambda x:(x-1)%12),g]
    for order in permutations(range(3)):
        for t in range(4):
            obs=labels(lambda x:(x%2, (x%2)^int(x%4<2 and x//4 in order[:t])))
            task=stabilize(obs,actions)
            assert len(set(task))==[4,12,12,4][t]
            feasible=[]
            for size in (1,2,3):
                for subset in combinations(views,size):
                    F=[views[v] for v in subset]
                    Z=part(F)
                    valid=contained(Z,task)
                    assert not valid or all(contained(Z,labels(lambda x:Z[m[x]])) for m in actions)
                    # Independent: use actual translations and all action maps.
                    machines=actions+[row for family in projectors(12,F)
                                      for side in family for row in side]
                    hist=stabilize(obs,machines)
                    assert valid == contained(Z,hist)
                    if valid:
                        feasible.append(subset)
            maximal=[''.join(h) for h in feasible if not any(set(h)<set(j) for j in feasible)]
            assert maximal==(['ABC'] if t in (0,3) else ['C','AB'])
            if order==(0,1,2):
                print("report",t,"memory",len(set(task)),"maximal choices",maximal)

    # Four context-dependent permutations on each three-label fiber.
    div=labels(lambda x:x%4)
    orig=labels(lambda x:(x//4+x%2)%3)
    costs=Counter()
    for table in product(permutations(range(3)),repeat=4):
        z=labels(lambda x:table[x%4][x//4])
        repaired=split(div,z)
        if len(set(part([A,B,repaired])))==12:
            assert repaired==A
            costs[sum(x!=y for x,y in zip(z,orig))]+=1
    assert sum(costs.values())==6 and min(costs)==6 and costs[6]==2
    print("repair histogram",sorted(costs.items()))
    print("PASS")


if __name__=="__main__":
    main()
