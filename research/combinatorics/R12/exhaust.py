"""All feasible nonzero subspaces of n=9,10. No optimizer or random sampling."""
from repair import *
import csv,sys
from math import comb
if not __debug__:raise RuntimeError('Do not disable assertions')
def spaces(n):
    high=[x for x in range(1<<n) if x.bit_count()>4]
    for i,a in enumerate(high):
        yield (a,)
        for b in high[i+1:]:
            c=a^b
            if c<b or c.bit_count()<=4:continue
            yield (a,b)
            if n==9 or max(lift(h,n).bit_count() for h in (a,b,c))>8:continue
            for d in high:
                if d<=b:continue
                if all((d^h)>d and (d^h).bit_count()>=5 for h in (a,b,c)):
                    yield (a,b,d)
def run(dst):
    rows=[];tbl=records()
    for n in (9,10):
        histogram={};archive=set()
        for basis in spaces(n):
            t=span(basis)
            assert t not in archive
            archive.add(t)
            B,log=identify(n,lambda z:any((z&h).bit_count()&1 for h in basis))
            assert span(B)==t
            profile=key(n,B)
            assert (*profile,'uniform') in tbl and (*profile,'max') in tbl
            src=tbl[(*profile,'max')]['B']
            perm=align(n,src,B)
            assert sorted(perm)==list(range(n+1))
            assert {move(lift(h,n),perm) for h in span(src)}=={lift(h,n) for h in t}
            histogram.setdefault(profile[1],Counter())[len(log)]+=1
        print('n',n,'spaces',len(archive))
        for prof,hist in sorted(histogram.items(),key=lambda a:(len(a[0]),a[0])):
            rows.append((n,'/'.join(map(str,prof)),sum(hist.values()),min(hist),max(hist),str(F(sum(k*v for k,v in hist.items()),sum(hist.values())))))
            print(*rows[-1])
    with (dst/'worlds.csv').open('w',newline='')as f:
        w=csv.writer(f,lineterminator='\n');w.writerow('n profile count min_queries max_queries avg_queries'.split());w.writerows(rows)
    assert [row[2]for row in rows]==[210,45,1,2800,1575,462,165,11,15400,17325,1386,4620,103950]
    for n in (9,10):
        for bad in ((1,),(31,30),(31,248,400,502)):
            try:identify(n,lambda z:bool(syndrome(z,bad)))
            except ValueError:continue
            raise AssertionError('invalid conditions not rejected')
if __name__=='__main__':run(Path(sys.argv[1]))

