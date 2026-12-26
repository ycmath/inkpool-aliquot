"""A small exact certificate for the autonomous 5-product selection lemma."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
import json

w = int.bit_count
G, B = (0, 1, 2, 4), (3, 5, 6, 7)


def chi(s, x):
    return 1 - 2 * (w(s & x) % 2)


def inverse(m):
    n = len(m)
    a = [[Q(x) for x in row] + [Q(i == j) for j in range(n)]
         for i, row in enumerate(m)]
    for j in range(n):
        i = next(i for i in range(j, n) if a[i][j])
        a[i], a[j] = a[j], a[i]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(n):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    assert all(a[i][j] == (i == j) for i in range(n) for j in range(n))
    return [r[n:] for r in a]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(x, y):
    return [[dot(r, c) for c in zip(*y)] for r in x]


def modes():
    pattern = Counter()
    T = {}
    for ell in range(1, 64):
        b, c = ell % 8, ell // 8
        low = [I for I in range(8)
               if w(I) + w(c) + 2*w((b ^ I ^ (7 if w(I)%2 else 0)) & ~c) <= 4]
        Z = [[chi(I, g) for g in G] for I in low]
        J = [[chi(I, h) for h in B] for I in low]
        edge = b if (c == 0 and w(b) == 2) else c if (w(c) == 2 and not b & ~c) else 0
        e = [0]*4
        if edge:
            i, j = [k for k, g in enumerate(G) if g & edge]
            e[i], e[j] = 1, -1
        pattern[edge] += 1
        assert all(dot(z, e) == 0 for z in Z)
        Zt = list(zip(*Z))
        R = mul(Zt, Z)
        L = [[R[i][j] + Q(e[i]*e[j], 2) for j in range(4)] for i in range(4)]
        # Invertibility proves that e spans the entire kernel (zero when edge = 0).
        T[ell] = mul(inverse(L), mul(Zt, J))
        assert all(dot(e, col) == 0 for col in zip(*T[ell]))
    assert pattern == {0: 48, 3: 5, 5: 5, 6: 5}
    norms = [sum(sum(r[h]**2 for r in matrix) for matrix in T.values()) for h in range(4)]
    mins = [[min(sum(chi(ell, u)*matrix[i][h] for ell, matrix in T.items()
                     if w(ell // 8) % 2 == 0) for u in range(64))
             for h in range(4)] for i in (1, 2, 3)]
    assert norms == [Q(1459, 9)]*3 + [191]
    assert mins == [[-6, -6, -6, -7]]*3
    return dict(null_edge_masks=dict(pattern), norm_squares=norms, even_kernel_minima=mins)


def witness(n):
    # x1, x2, x3 followed by (r_i,r_i*t_i) in pairs, and optional y.
    law = Counter()
    rules = [1 << i | sum(3 << (3+2*j) for j in range(3) if j != i) for i in range(3)]
    for h,t,r in product(G,range(8),range(8)):
        x = h ^ t ^ (7 if w(t)%2 else 0)
        for i in range(3):
            x |= (r >> i & 1) << (3+2*i)
            x |= ((t^r) >> i & 1) << (4+2*i)
        z = chi(3,r)
        mass = {0: 3, 1: 1+z, 2: 1-z, 4: 1}[h]
        if n == 10:
            x |= ((r >> 2) ^ (h != 0)) << 9
        law[x] += mass
    mom = [Q(sum(m*chi(s, x) for x, m in law.items()), sum(law.values()))
           for s in range(2**n)]
    assert all(m == 0 for s,m in enumerate(mom) if 0 < w(s) <= 4)
    assert all(mom[s] == Q(2,3) for s in rules)
    v5 = sum(m*m for s,m in enumerate(mom) if w(s) == 5)
    return dict(n=n, rule_masks=rules, V5=v5, support=sum(m > 0 for m in law.values()),
                low_moments_checked=sum(0<w(s)<=4 for s in range(2**n)))


def robust():
    t = Q(13,20)
    a = (1-t)/2
    b = (2-3*t)/4
    L = Q(1,4) + 3*a*a - 4*a*b + 257*b*b + 2*(a+6*b)**2
    assert L == Q(3189,6400) < Q(1,2)
    return dict(cut=t, max_bad_mass=b, V9_bound=4*L, V10_bound=8*L)


if __name__ == '__main__':
    tests = [witness(9), witness(10)]
    assert tests[0]['V5'] == Q(14,9)
    print(json.dumps(dict(config=dict(seed=None, arithmetic='integers and fractions',
                                     command='python3 adaptive.py',output='stdout, saved as adaptive.json'),
                          finite_checks=modes(), witnesses=tests, robust=robust()),
                     indent=2, default=str))
