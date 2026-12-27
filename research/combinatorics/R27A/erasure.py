"""One erased row. Infer all possible lossless views before checking truth."""
from collections import Counter
from itertools import combinations,product
from math import comb
from functools import cache
from pathlib import Path
import json
from views import classes,kernel,common_coordinates,dimensions

if not __debug__:
    raise RuntimeError("enable assertions")


def possible(rows):
    n = len(rows)
    assert n==15
    columns = [kernel(c) for c in zip(*rows)]
    values = [int(x[::-1],2) for x in rows]
    assert all(c != (1<<comb(n,2))-1 for c in columns)
    groups = {(1<<comb(n,2))-1:[0]}
    for j,c in enumerate(columns):
        nxt={}
        for a,v in groups.items():
            nxt.setdefault(a&c,[]).extend(s | (1<<j) for s in v)
        for a,v in nxt.items():
            groups.setdefault(a,[]).extend(v)
    assert sum(map(len,groups.values()))==65536
    # Each side has a unique short class, with no new classes possible.
    balanced = {}
    for a in groups:
        z = classes(n,a)
        t = Counter(z)
        r = len(t)
        if r not in (2,4,8):
            continue
        s = 16//r
        if sorted(t.values())==[s-1]+[s]*(r-1):
            balanced[a] = (r,z.index(min(t,key=t.get)))
    result = []
    for a,b in combinations(sorted(balanced),2):
        r,x = balanced[a]
        s,y = balanced[b]
        if a & b or r*s!=16:
            continue
        assert r==s==4
        ext=[]
        for old,idx in ((a,x),(b,y)):
            v=classes(n,old)
            ext.append(kernel(v+(v[idx],)))
        candidates=set()
        count=0
        for left,right in product(groups[a],groups[b]):
            assert not left&right
            fixed = (values[x]&left)|(values[y]&right)
            free = 65535^(left|right)
            sub = free
            while True:
                candidates.add(fixed|sub)
                if not sub:
                    break
                sub=(sub-1)&free
            count+=1
        assert count==25 and len(candidates)==6400
        result.append((tuple(ext),candidates))
    assert len(result)==2
    factors = common_coordinates(16,[u for u,_ in result])
    assert dimensions(factors)==[2,2,2,2]
    c,d = (v for _,v in result)
    assert not (c|d).intersection(values)
    assert len(c|d)==12175 and len(c&d)==625
    return factors,c&d


def depth(rows):
    tests = [sum(1<<i for i,row in enumerate(rows) if row>>j&1) for j in range(16)]
    @cache
    def solve(s):
        if s.bit_count()<2:
            return 0
        splits = {(s&t,s&~t) for t in tests if s&t and s&~t}
        return 1+min(max(solve(a),solve(b)) for a,b in splits)
    return solve((1<<len(rows))-1)


def main():
    rows=json.loads(Path("cases.json").read_text())[27]["replies"]
    for i in range(16):
        seen=rows[:i]+rows[i+1:]
        factors,both=possible(seen)
        # Only now consult the withheld row.
        truth=int(rows[i][::-1],2)
        assert truth in both and all((truth^(1<<j)) in both for j in range(16))
        histogram=Counter(v.bit_count() for v in both)
        assert histogram[4]==91
        if i==0:
            first=sorted(v for v in both if v.bit_count()==4)
            print("weight histogram",sorted(histogram.items()))
            adaptive = depth(first)
            assert adaptive==12
            # Fixed tests must meet every pairwise difference support.
            differences = {v^w for v,w in combinations(first,2)}
            fixed = next(r for r in range(17) if any(all(m&v for v in differences)
                          for m in range(65536) if m.bit_count()==r))
            assert fixed==14
            print("bits on 91 candidates, first holdout, adaptive/fixed",adaptive,fixed)
        test_rows=seen+[rows[i]]
        scopes={}
        for col in range(16):
            support=[j for j,r in enumerate(test_rows) if r[col]=="1"]
            key=tuple(t for t,h in enumerate(factors) if len({h[z] for z in support})==1)
            assert len(key)==2
            scopes[key]=scopes.get(key,0)|(1<<col)
        assert sorted(m.bit_count() for m in scopes.values())==[4]*4
        assert all(all(((v^truth)&m).bit_count()<=1 for m in scopes.values()) for v in both)
    print("holdouts 16, views 2, single-view completions 6400 each, union 12175")
    print("common completions 625, dimensions 2x2x2x2, truth distance-one neighbours 16")
    print("PASS")

if __name__=="__main__":
    main()
