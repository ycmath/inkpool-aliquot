"""Integer checks of the mixed second difference formula, no random sampling."""
from multiplicity import *
def mixed(m,L):
    A=(1<<m)-1
    pool=rows(m)
    @cache
    def E(r):return edges(m,r)
    @cache
    def M(J):
        if not J:return {0:1}
        u=Counter()
        for z,w in M(J[:-1]).items():
            for e in E(J[-1]):
                if not z&e:u[z|e]+=w
        return dict(u)
    @cache
    def H(J):
        t=len(J)
        h=sum(2*(x&~y).bit_count()*(m-(x&~y).bit_count()) for x,y in combinations(J,2))
        return Q(h,m*m*(m-1))+(m-t+1)*(Q(sum(M(J).values()),falling(m,t)**2)-1)
    def G(J):return H(J)-sum(H(t) for t in combinations(J,3))
    out=[]
    for q in range(2,m-1):
        counter=Counter()
        for i in range(L):
            B=pool[(i*i+11*i+3)%len(pool)]
            if B==A:continue
            J=tuple(pool[(17*i+5*i*i+(i+11)*j+11*j*j+7)%len(pool)] for j in range(q))
            b=m-q
            total=0
            for z,w in M(J).items():
                u=((1<<(2*m))-1)^z
                x=(u&A).bit_count()-b
                y=(u&B).bit_count()-b
                t=b-(u&(A^B)).bit_count()
                twice=(2*b-1)*(x*x+y*y)+2*x*x*y*y-4*x*y*t-b*b+t*t
                assert twice>=t*t-b*b
                total+=twice*w
            d=(A&~B).bit_count()
            p=Q(2*d*(m-d),m*m*(m-1))-sum(H((A,B,i)) for i in J)+Q(total,2*falling(m,q)**2*b*b*(b-1))
            target=G(J+(A,B))-G(J+(A,))-G(J+(B,))+G(J)
            assert p==target
            counter['negative' if p<0 else 'zero' if p==0 else 'positive']+=1
        out.append(dict(m=m,q=q,counts=dict(counter)))
    return out
if __name__=='__main__':
    print(json.dumps([y for m,L in [(4,100),(5,60),(6,12),(7,5)] for y in mixed(m,L)],indent=2))
