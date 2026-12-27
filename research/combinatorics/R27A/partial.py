"""Completion ambiguity. Only direct column products are considered here."""
from functools import cache

if not __debug__:
    raise RuntimeError("enable assertions")


def check(n):
    rows = range(1<<n)
    full = (1<<(1<<n))-1
    mask = (1<<n)-1

    def emit(S):
        return [x for x in rows if S>>x&1]

    @cache
    def active(S):
        u = emit(S)
        return bool(u) and all(len({x>>j&1 for x in u})==2 for j in range(n))

    @cache
    def cuts(S):
        u = emit(S)
        return tuple(d for d in range(1,(1<<n)//2)
                     if len({x&d for x in u})*len({x&(mask^d) for x in u})==len(u))

    @cache
    def depth(P,U):
        if U==0:
            return 0
        worlds = [P|x for x in range(full+1) if x&U==x]
        if len({cuts(x) for x in worlds})==1:
            return 0
        return 1+min(max(depth(P,U^b),depth(P|b,U^b)) for b in (1<<i for i in emit(U)))

    products = flips = total = forced = 0
    for S in range(1,full+1):
        if not active(S):
            continue
        if cuts(S):
            products+=1
            for z in rows:
                assert active(S^(1<<z)) and not cuts(S^(1<<z))
                flips+=1
        if n<=3:
            U=full^S
            while True:
                total+=1
                possible=False
                for d in range(1,1<<(n-1)):
                    recombined = {x&d | y&(mask^d) for x in emit(S) for y in emit(S)}
                    if all((S|U)>>x&1 for x in recombined):
                        possible=True
                        break
                expected=U.bit_count() if possible else 0
                assert depth(S,U)==expected
                forced+=int(expected>0)
                if not U:
                    break
                U=(U-1)&(full^S)
    print("arity",n,"active products",products,"one-row flips",flips)
    if total:
        print("active partial records",total,"positive query depth",forced)

if __name__=="__main__":
    for n in (2,3,4):
        check(n)
    print("PASS")
