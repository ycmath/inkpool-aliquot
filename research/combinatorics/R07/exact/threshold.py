"""Exact overlap threshold, direct saturated counts on the two worked examples."""
import json
from collections import Counter
from itertools import product
from math import factorial as f, prod, comb
from distinct import plain,C

def W(k,m,r,h):
    a=k+2
    return sum(C(r-k+h,j)*C(m-r,a-j)*C(m-r-k-h,2-j)*C(r,k+j) for j in range(3))

def test(k,m,r):
    a=k+2; b=m-a-k
    ws=[W(k,m,r,h) for h in (-k,0,k)]
    for h,value in zip((-k,0,k),ws):
        assert value*f(a)**2*f(b)**2==plain((r-k+h,m-r,m-r-k-h,r),a,a,b,b)
    D=2*r-m; L=m-2*k
    B=(2*k+3)*D*D-L*L-2*(k+1)*L
    second=ws[0]+ws[2]-2*ws[1]
    assert second*2*(k+1)**2*(k+2)==B*k*k*C(r,k)*C(m-r,k)
    return ws,second,B

def direct(k,m,r,step):
    a=k+2; b=m-k-a
    # Construct colors using the first k signs and one of four exterior cells.
    # The common colors within each cell occur in opposite pairs on the first k rows.
    colors=[]
    for row in product((1,-1),repeat=k):
        for t in (1,-1):
            colors.extend([(row,0 if t>0 else 2)]*(1+step*t*prod(row)))
    for i,L in enumerate((r-2**k,m-r,m-r-2**k,r)):
        assert L%2==0 and L>=0
        colors.extend([(((-1)**j,)*k,i) for j in range(L)])
    assert len(colors)==2*m
    dp={(0,(0,)*4):1}
    total=[0]*4
    for row,cell in colors:
        total[cell]+=1
        opts=sum(1<<(i*2+(v<0)) for i,v in enumerate(row))
        nxt=dp.copy()
        for (used,c),v in dp.items():
            t=opts&~used
            if t:
                d=c[:cell]+(c[cell]+1,)+c[cell+1:]
                while t:
                    u=t&-t; t-=u
                    key=used|u,d
                    nxt[key]=nxt.get(key,0)+v
        dp=nxt
    return sum(size*plain(tuple(t-q for t,q in zip(total,j)),a,a,b,b)
               for (u,j),size in dp.items() if u==(1<<(2*k))-1)

def main():
    grid=[]
    for k in range(2,11):
        r0=2**k
        s=Counter()
        for m in range(2*r0,2*r0+65):
            for r in range(r0,m//2+1):
                D=test(k,m,r)[2]
                s['positive' if D>0 else 'negative' if D<0 else 'zero']+=1
        assert test(k,4*r0,r0)[2]>0>test(k,4*r0,2*r0)[2]
        grid.append(dict(k=k,counts=dict(s)))
    examples=[]
    for k,m,r in ((2,16,4),(2,16,8),(3,24,8),(3,24,12),(4,48,16),(4,48,24)):
        ws,d,B=test(k,m,r)
        full=[direct(k,m,r,i) for i in (-1,0,1)]
        delta=full[0]+full[2]-2*full[1]
        scale=(f(k+2)*f(m-2*k-2))**2
        assert (full[0]==full[2])==(k%2==1 or r*2==m)
        assert delta==scale*(-2)**k*f(k-1)**2*d
        examples.append(dict(k=k,m=m,r=r,B=B,W=ws,full=full,second=delta,
             changes_divided_by_factorials=[(full[t]-full[1])//scale for t in (0,2)]))
    print(json.dumps(dict(grid=grid,total_grid=sum(sum(t['counts'].values()) for t in grid),
                          examples=examples),indent=2))
if __name__=='__main__':main()
