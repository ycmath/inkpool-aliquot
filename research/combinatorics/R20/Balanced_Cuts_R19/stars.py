"""Exact finite checks for STARS_KO.md. Run python3 -B stars.py >stars.out.
No random draws. Standard Python 3.10+ only.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, comb
from collections import Counter

L = range(3)
T = range(3, 6)
kinds = [(0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)]
names = "a b c0 c1 c2 c3".split()
types = {}
counts = Counter()

for y in product((-1, 1), repeat=6):
    leaf, trunk = y[:3], y[3:]
    d = int(abs(sum(trunk)) == 1)
    changes = sum(y[r] != y[t] for r, t in combinations(T, 2))
    assert changes == 2*d
    sr = [sum(yi != yr for yi in leaf) for yr in trunk]
    for r, count in zip(T, sr):
        assert prod(leaf) - sum(leaf) + 2*y[r] == 4*y[r]*(count >= 2)
        for i, l in combinations(L, 2):
            ind = int(y[i] == y[l] == -y[r])
            assert 4*ind == 1 + y[i]*y[l] - y[i]*y[r] - y[l]*y[r]
            assert 4*ind*y[i]*y[l]*y[r] == y[i]*y[l]*y[r] + y[r] - y[i] - y[l]
    qs = [prod(y)*yi for yi in y]
    pred = [prod(leaf)*yi*F(sum(trunk), 3) for yi in leaf] + [prod(leaf)]*3
    assert sum((a-b)**2 for a, b in zip(qs, pred)) == F(40, 3)*d

    # Square, in a separate canonical chart.
    aligned = y[:4]
    sq_score = sum(yi*yj for yi, yj in combinations(aligned, 2))
    sq = abs(sum(aligned)) == 4
    assert (sq and sq_score == 6) or (not sq and sq_score <= 0)
    sq_pred = [F(sum(aligned), 4)*prod(y[4:])]*4 + [y[5], y[4]]
    assert sum((a-b)**2 for a, b in zip(qs, sq_pred)) <= 24*(not sq)

    if sum(trunk) < 0:
        continue
    s = leaf.count(-1)
    score = sum(yi*yj for yi, yj in combinations(trunk, 2)) + F(sum(leaf)*sum(trunk), 2)
    if d == 0 and s <= 1:
        assert score == (F(15, 2) if s == 0 else F(9, 2))
        continue
    k = F(9, 2) - score
    n = sum(comb(t, 2) for t in sr)
    m = sum(t >= 2 for t in sr)
    j = sr.count(3)
    assert j == 0 or j == m
    u = 16*n + F(16, 3)*m + F(80, 3)*d
    v = F(64, 3)*j + 32*d
    w = F(40, 3)*d
    slack = F(128, 3)*k - 64 - u - v/4 - 2*w
    if (d, s) == (1, 0):
        assert prod(y) == -1
    data = k, n, m, j, u, v, w, slack
    code = kinds.index((d, s))
    counts[code] += 1
    assert types.setdefault(code, data) == data

assert sum(counts.values()) == 28
print("name count d s k n m j u v w slack")
for i in range(6):
    print(names[i], counts[i], *kinds[i], *types[i])
assert [types[i][-1] for i in range(6)] == [0, 16, -F(40, 3), F(200, 3), 88, 56]
square_slack = F(128, 3)*6 - 64 - 64 - F(60, 4) - 2*24
assert square_slack == 65 and min(square_slack, F(128, 3)*3) > -types[2][-1]
print("square slack", square_slack)

print("type type bilinear_slack")
slacks = []
for i, j in combinations(range(6), 2):
    dx, dy = kinds[i][0], kinds[j][0]
    nx, mx, ux = types[i][1], types[i][2], types[i][4]
    ny, my, uy = types[j][1], types[j][2], types[j][4]
    upper = 16*min(nx, ny) + F(80, 9)*min(mx, my) + F(80, 3)*dx*dy
    slack = (ux + uy)/2 - upper
    print(names[i], names[j], slack)
    slacks.append(slack)
assert len(slacks) == 15 and min(slacks) == F(64, 9)
print("minimum bilinear slack", min(slacks))

# PSD on the two constant directions. All remaining eigenvalues
# equal to 29/12 (leaf contrasts) or 5/2 (trunk contrasts).
diag1 = F(1, 4) + F(5, 2) - F(1, 3)
diag2 = F(3, 4) + F(5, 2) - 3
offdiag = F(3, 8)
det = diag1*diag2 - offdiag**2
assert diag1 == F(29, 12) and diag2 == F(1, 4) and det > 0
print("PSD matrix diagonal", diag1, diag2, "off-diagonal", offdiag, "det", det)
# The equality test in section 7. Integer labels encode leaf flips.
for removed in (1, 2, 4):
    for added in (3, 5, 6):
        block = ({0, 1, 2, 4} - {removed}) | {added}
        gamma = F(sum(sum((-1)**(((z >> i) ^ (z >> j)) & 1) for z in block)**2
                      for i, j in combinations(range(6), 2)), 16)
        assert 6 - gamma == int(bool(removed & added))
print("all 9 leaf replacements have cost 0 or 1")
print("PASS")
