"""Count distinct labelled maximum pairs giving split injections.
Only the small symmetry action is enumerated. The remaining products
use free label assignment and the splitting proved in the paper.
"""
from coordinates import AXES, K, P, S, Z, covers, flip
from residual import active
from math import factorial, comb
from itertools import permutations


def action():
    for axes in permutations(AXES):
        a = [0]
        for d in axes[:5]:
            a += [v ^ d for v in a]
        assert sorted(a) == list(Z) and a[31] == axes[5]
        for c in Z:
            yield bytes(v ^ c for v in a)


def image(g, tile):
    return tuple(sorted(g[z] for z in tile))


def core(g):
    return tuple(sorted((image(g, p), image(g, t)) for p, t in zip(P, S)))


def main():
    maps = set(action())
    assert len(maps) == 32 * factorial(6)
    assert bytes(map(flip, Z)) in maps
    root = core(bytes(Z))
    stabilizer = [g for g in maps if core(g) == root]
    cores = {core(g) for g in maps}
    assert len(cores) == 5760 and len(stabilizer) == 4
    all_tiles = list(covers(set(Z)-set(K)))
    base = [r for r in all_tiles if active(r,2) and active(r,4)]
    reflected = [r for r in all_tiles if active(r,2) and active(r,8)]
    completions = {tuple(sorted(image(g,t) for t in r))
                   for g in stabilizer for r in base}
    assert len(all_tiles) == 84 and len(base) == len(reflected) == 10
    assert len(completions) == 20 and completions == set(base + reflected)
    for r in completions:
        pairs = tuple(zip(P+r,S+r))
        assert len(set(pairs)) == 8
        assert tuple(sorted(p for p in pairs if p[0] != p[1])) == root
        for side in zip(*pairs):
            assert sorted(z for t in side for z in t) == list(Z)
    n = len(cores) * len(completions) * factorial(8)
    assert n == 4644864000
    assert n * comb(16,8) == 59779399680000
    print('folded symmetries',len(maps),'core stabilizer',len(stabilizer))
    print('unlabelled cores',len(cores),'tight completions per core',len(completions))
    print('labelled pairs',n)
    for rank in (comb(16,8)-1,170171,241669):
        print('direct summand per pair',rank,'joint rank',n*rank)
    print('PASS')


if __name__ == '__main__':
    main()

