"""Certificate for variable folded assignment at the R20 transition.

Run with Python 3.10+ in this directory.
Deterministic exact arithmetic. No numerical solver is used in this check.
"""
from fractions import Fraction as F

from coordinates import (K, T, W, Z, covers, dot, freedom, inv, mm, residual4,
                      residual35, tr, weights)

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

KAPPA = F(729, 50)
RATE = F(8, 9)
TILT = F(3, 5)
L0 = (36, -3, 13, -3, 2, 11, -7, -6, 8, 2, 5, -6, 7, -7, -7, -5)
G0 = (63, -13, 13, -3, -3, 6, -18, -16, 7, 14, 6, -2, -9, -12, -13, -20)


def subtract(x, y, a=1):
    return [u-a*v for u, v in zip(x, y)]


def cols(R):
    # V and Q have the six v_i and f_i as rows.
    V = [freedom(t)[1] for t in R]
    Q = [freedom(t)[2] for t in R]
    J = mm(inv(mm(V, tr(V))), V)
    assert mm(J, tr(V)) == [[int(i == j) for i in range(6)] for j in range(6)]
    return V, Q, J


def atom_vectors(b, t, V, Q, J, tilt=TILT):
    # Use the actual 160 coordinates; E is stored multiplied by sqrt(8).
    r, s, n = residual35(t)
    D = []
    E = []
    for u, y in zip(r, s):
        h = [F(v, n) for v in u]
        alpha = [dot(row, h) for row in J]
        perp = subtract(h, mm([alpha], V)[0])
        assert all(dot(v, perp) == 0 for v in V)
        d = [0]*160
        d[20*b:20*b+20] = h
        d[20:40] = subtract(d[20:40], perp, tilt)
        for i, a in enumerate(alpha):
            j = 20*(i+2)
            d[j:j+20] = subtract(d[j:j+20], V[i], a)
        D.append(d)
        E.append(subtract([F(v, n) for v in y], mm([alpha], Q)[0]))
    if b == 0:
        assert dot(D[0], D[0]) == 288
        assert dot(E[0], E[0]) == 8*64
        assert not any(D[0][20:40])  # No correction on the exceptional direction.
    if b < 2:
        h = dot(D[b], D[b])
        theta = dot(E[b], E[b])/(8*h)
        assert 0 <= theta < 1
    else:
        theta = F(0)
    Z4 = residual4(K if b < 2 else t)
    norms = []
    for d, e, u in zip(D, E, Z4):
        if b < 2:
            e = subtract(e, E[b], dot(d, D[b])/h)
        norms.append(dot(d, d) + dot(e, e)/(8*(1-theta)) + u)
    return norms, theta


def main():
    count = tests = positive = 0
    maximum = [F(0)]*3
    margin = [None]*3
    worst_theta = F(0)
    for R in covers(set(Z)-set(K)):
        if not all((t[0]^k) not in t for t in R for k in (2, 4)):
            continue
        count += 1
        V, Q, J = cols(R)
        cost, ell = weights(R)
        ell[0] = [F(dot(L0, w), 9) for w in W]
        for b, t in enumerate(T+R):
            norms, theta = atom_vectors(b, t, V, Q, J)
            worst_theta = max(worst_theta, theta)
            for z in Z:
                tests += 1
                p, l = cost[b][z], ell[b][z]
                g = F(dot(G0, W[z]), 9) if b == 0 else l
                n = norms[z]/KAPPA
                assert n >= 0
                if z in t:
                    assert p == l == g == n == 0
                    continue
                if (b, z) == (0, 0):
                    assert p == l == F(40, 9) and g == 0 and n == l*l
                    continue
                assert g >= l > 0 and p > 0
                gap = l*(2*RATE*p-(2*RATE-1)*l-(1-RATE)*g)-n
                assert gap > 0
                assert 2*(p-l)+g > 0
                needed = (n/l+g-l)/(2*(p-l)+g)
                j = min(b, 2)
                maximum[j] = max(maximum[j], needed)
                if margin[j] is None or gap < margin[j]:
                    margin[j] = gap
                positive += 1
    assert count == 10 and tests == 2560 and positive == 2210
    assert max(maximum) < RATE < F(128, 137)
    print('covers', count, 'atoms', tests, 'ordinary positive atoms', positive)
    print('tilt', TILT, 'rate', RATE, 'max theta', worst_theta)
    print('maximum required rates by block 0/1/square', *maximum)
    print('minimum normalized squared slack by block 0/1/square', *margin)
    print('PASS')


if __name__ == '__main__':
    main()
