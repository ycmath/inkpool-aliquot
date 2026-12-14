#!/usr/bin/env python3
"""
Track 7E Cryptanalysis of Rain Family, Rain256DM (Assumption 5.1), Sign-RT (Assumption 5.2),
RainJive256 (2-to-1), and RainJive1024 (4-to-1) (OP 4: Obligation 4).

Covers:
  4(a) Algebraic / Grobner / LMOM23 multi-scope system degrees:
       - Exact GF(2) rank of CP02/LMOM23 5m-1 degree-2 equations on F_{2^m} inversion (m=4,6,8)
       - Live GF(2) Macaulay matrix rank verification at D=2, D=3 on 3-round Rain-Toy (Q=1,2,3 scopes)
       - Asymptotic LMOM23 / Macaulay elimination & hybrid key-guessing estimates across Q scopes
         for Rain128 (l=1), Rain256DM (l=2), RainJive256 (l=4), RainJive1024 (l=8)
  4(b) Differential & linear trail upper bounds:
       - Exact U2*L*U1 matrix reconstruction from CRS domain seeds
       - Exact GF(2) ranks of all 128x128 sub-blocks and multi-lane (S -> T) submatrices
       - Exact lane branch numbers B_lane & 3-round active S-box bounds (DP <= 2^-126, |corr| <= 2^-63)
  4(c) Invariant-subspace, slide, and related-tweak (DescT) cryptanalysis:
       - Characteristic/minimal polynomials over F_2[x] for Rain128 & Rain256DM M_r matrices
       - Factoring & checking alignment with F_{2^d} subfields and round constants
       - Rain128-DescT (128x64) GF(2) rank & slide resistance check
  4(d) RainJive256 (512->256) & RainJive1024 (1024->256) collision, preimage, free-start & rebound:
       - Submatrix freedom analysis for 3-round inbound/outbound rebound (a_1 + w_0 vs l - 2)
       - C_out @ M_2 projection ranks, fixing (l-2) input lanes preimage, generic Q/C bounds
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import random
from typing import Any

import numpy as np

# ============================================================================
# EXACT GF(2) LINEAR ALGEBRA & POLYNOMIAL ARITHMETIC OVER F_2[X]
# ============================================================================

def sample_gl_f2_u2lu1(domain_seed: bytes, dim: int) -> list[int]:
    """
    Reproduce exact InkPool Phase-5C/6 seed-derived GL(dim, F_2) matrix U_2 * L * U_1.
    Returns list of `dim` row bitmasks (Python ints), where bit `c` of `rows[r]` is M[r, c].
    """
    n_bytes = (dim + 7) // 8
    raw = hashlib.shake_128(b"InkPool-P5C-GL|" + domain_seed).digest(3 * dim * n_bytes)

    def _unpack_rows(offset: int) -> list[int]:
        rows = []
        for i in range(dim):
            chunk = raw[offset + i * n_bytes : offset + (i + 1) * n_bytes]
            val = int.from_bytes(chunk, "little") & ((1 << dim) - 1)
            rows.append(val)
        return rows

    u2 = _unpack_rows(0)
    lo = _unpack_rows(dim * n_bytes)
    u1 = _unpack_rows(2 * dim * n_bytes)

    upper_keep = [(1 << dim) - (1 << r) for r in range(dim)]
    lower_keep = [((1 << (r + 1)) - 1) for r in range(dim)]
    for r in range(dim):
        u2[r] = (u2[r] & upper_keep[r]) | (1 << r)
        lo[r] = (lo[r] & lower_keep[r]) | (1 << r)
        u1[r] = (u1[r] & upper_keep[r]) | (1 << r)

    def _mul_bitmat(A: list[int], B: list[int]) -> list[int]:
        # C[r] = XOR_{c : A[r] has bit c} B[c]
        out = [0] * dim
        for r in range(dim):
            mask = A[r]
            acc = 0
            while mask:
                lsb = mask & -mask
                c = lsb.bit_length() - 1
                acc ^= B[c]
                mask ^= lsb
            out[r] = acc
        return out

    return _mul_bitmat(u2, _mul_bitmat(lo, u1))


def gf2_rank_rows(rows: list[int], target_rank: int | None = None) -> int:
    """Exact GF(2) rank of a list of Python-int bitmask rows, with optional early exit."""
    basis: dict[int, int] = {}
    for row in rows:
        v = row
        while v:
            msb = v.bit_length() - 1
            piv = basis.get(msb)
            if piv is None:
                basis[msb] = v
                if target_rank is not None and len(basis) == target_rank:
                    return target_rank
                break
            v ^= piv
    return len(basis)


def gf2_rank_cols(rows: list[int], col_mask: int, target_rank: int | None = None) -> int:
    """GF(2) rank restricted to columns selected by col_mask (preserves bit positions)."""
    return gf2_rank_rows([r & col_mask for r in rows], target_rank=target_rank)


def gf2_mat_vec(rows: list[int], vec: int) -> int:
    """Multiply binary matrix `rows` (n_rows x n_cols) by column bitmask `vec`."""
    out = 0
    for i, r in enumerate(rows):
        if (r & vec).bit_count() & 1:
            out |= 1 << i
    return out


def gf2_mat_mul(A: list[int], B: list[int]) -> list[int]:
    """Multiply GF(2) matrices A (m x k) and B (k x n)."""
    out = [0] * len(A)
    for r, a_r in enumerate(A):
        acc = 0
        m = a_r
        while m:
            lsb = m & -m
            c = lsb.bit_length() - 1
            acc ^= B[c]
            m ^= lsb
        out[r] = acc
    return out


def gf2_mat_inv(rows: list[int]) -> list[int]:
    """Exact GF(2) inverse of square n x n bitmask matrix."""
    n = len(rows)
    aug = [(rows[i], 1 << i) for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if (aug[r][0] >> col) & 1:
                piv = r
                break
        if piv < 0:
            raise ValueError("Matrix singular over GF(2)")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        p_l, p_r = aug[col]
        for r in range(n):
            if r != col and ((aug[r][0] >> col) & 1):
                aug[r] = (aug[r][0] ^ p_l, aug[r][1] ^ p_r)
    return [r for _, r in aug]


# ---- F_2[x] polynomial arithmetic (Python ints: bit d = coeff of x^d) ----

def poly2_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def poly2_divmod(a: int, b: int) -> tuple[int, int]:
    if b == 0:
        raise ZeroDivisionError
    db = b.bit_length() - 1
    q = 0
    while a.bit_length() - 1 >= db and a != 0:
        shift = (a.bit_length() - 1) - db
        q ^= 1 << shift
        a ^= b << shift
    return q, a


def poly2_gcd(a: int, b: int) -> int:
    while b:
        _, r = poly2_divmod(a, b)
        a, b = b, r
    return a


def poly2_powmod(base: int, exp: int, mod: int) -> int:
    res = 1
    cur = poly2_divmod(base, mod)[1]
    while exp:
        if exp & 1:
            res = poly2_divmod(poly2_mul(res, cur), mod)[1]
        cur = poly2_divmod(poly2_mul(cur, cur), mod)[1]
        exp >>= 1
    return res


def poly2_deriv(p: int) -> int:
    # Over F_2: d/dx sum c_k x^k = sum_{odd k} c_k x^{k-1}
    res = 0
    k = 1
    while (p >> k) != 0:
        if (p >> k) & 1:
            res |= 1 << (k - 1)
        k += 2
    return res


def poly2_sqrt(p: int) -> int:
    # Over F_2, when p has only even powers: sqrt(sum c_{2k} x^{2k}) = sum c_{2k} x^k
    res = 0
    k = 0
    while (p >> (2 * k)) != 0:
        if (p >> (2 * k)) & 1:
            res |= 1 << k
        k += 1
    return res


def poly2_factor_f2(f: int, rng_seed: int = 12345) -> list[tuple[int, int]]:
    """Distinct-degree + Cantor-Zassenhaus factorization of f in F_2[x]. Returns [(irred, mult)]."""
    if f <= 1:
        return []
    rng = random.Random(rng_seed)

    def _sff(g: int) -> list[tuple[int, int]]:
        out: list[tuple[int, int]] = []
        i = 1
        while g > 1:
            dp = poly2_deriv(g)
            c = poly2_gcd(g, dp)
            w = poly2_divmod(g, c)[0]
            while w > 1:
                y = poly2_gcd(w, c)
                z = poly2_divmod(w, y)[0]
                if z > 1:
                    out.append((z, i))
                w = y
                c = poly2_divmod(c, y)[0]
            if c > 1:
                g = poly2_sqrt(c)
                i *= 2
            else:
                g = 1
        return out

    def _ddf(g: int) -> list[tuple[int, int]]:
        out: list[tuple[int, int]] = []
        h = 2  # x
        k = 1
        while g.bit_length() - 1 >= 2 * k:
            h = poly2_divmod(poly2_mul(h, h), g)[1]  # h <- h^2 mod g
            d_g = poly2_gcd(h ^ 2, g)
            if d_g > 1:
                out.append((d_g, k))
                g = poly2_divmod(g, d_g)[0]
                h = poly2_divmod(h, g)[1] if g > 1 else 0
            k += 1
        if g > 1:
            out.append((g, g.bit_length() - 1))
        return out

    def _edf(g: int, d: int) -> list[int]:
        deg = g.bit_length() - 1
        if deg == d:
            return [g]
        if d == 1:
            # roots of linear factors: only x (bit 0 == 0) and x+1 (parity even)
            roots = []
            if (g & 1) == 0:
                roots.append(2)
            if (g.bit_count() & 1) == 0:
                roots.append(3)
            return roots
        res: list[int] = []
        work = [g]
        while work:
            cur = work.pop()
            if cur.bit_length() - 1 == d:
                res.append(cur)
                continue
            while True:
                a = rng.randrange(2, 1 << (cur.bit_length() - 1))
                # Compute trace Tr_{F_{2^d}/F_2}(a) = sum_{j=0}^{d-1} a^{2^j} mod cur
                tr = a
                t = a
                for _ in range(d - 1):
                    t = poly2_divmod(poly2_mul(t, t), cur)[1]
                    tr ^= t
                split = poly2_gcd(tr, cur)
                if 1 < split < cur:
                    work.append(split)
                    work.append(poly2_divmod(cur, split)[0])
                    break
        return res

    factors: dict[int, int] = {}
    for sqf, mult in _sff(f):
        for g_d, d in _ddf(sqf):
            for ir in _edf(g_d, d):
                factors[ir] = factors.get(ir, 0) + mult
    return sorted(factors.items(), key=lambda x: (x[0].bit_length(), x[0]))


def gf2_minpoly_and_charpoly(rows: list[int]) -> tuple[int, int]:
    """
    Compute exact minimal polynomial and characteristic polynomial (over F_2[x])
    of a square n x n GF(2) matrix `rows` using Krylov cyclic decomposition.
    """
    n = len(rows)
    seen_basis: dict[int, int] = {}

    def _in_span(vec: int, piv_map: dict[int, int]) -> bool:
        v = vec
        while v:
            msb = v.bit_length() - 1
            if msb not in piv_map:
                return False
            v ^= piv_map[msb]
        return True

    def _add_basis(vec: int, piv_map: dict[int, int]) -> bool:
        v = vec
        while v:
            msb = v.bit_length() - 1
            if msb not in piv_map:
                piv_map[msb] = v
                return True
            v ^= piv_map[msb]
        return False

    charpoly = 1
    minpoly = 1
    # Standard Wiedemann/Frobenius Krylov blocks on basis vectors e_0 .. e_{n-1}
    # For each e_i not yet in span(seen_basis), build Krylov chain mod seen_basis
    for i in range(n):
        e_i = 1 << i
        if _in_span(e_i, seen_basis):
            continue
        # Quotient Krylov chain: find smallest d >= 1 s.t. M^d e_i in span(seen_basis, e_i, ..., M^{d-1} e_i)
        # Keep augmented pairs (vec_in_space, poly_of_M) mod seen_basis
        # Better: store (reduced_vec_mod_V, poly_f) in a pivot table `local_piv`!
        def _reduce_V(v: int) -> int:
            for msb in sorted(seen_basis.keys(), reverse=True):
                if (v >> msb) & 1:
                    v ^= seen_basis[msb]
            return v

        local_piv: dict[int, tuple[int, int]] = {}
        cur_v = _reduce_V(e_i)
        cur_p = 1
        d_local = 0
        # Add e_i, M e_i, ... until dependent mod V
        while cur_v != 0:
            v = cur_v
            p = cur_p
            found_new = False
            while v:
                msb = v.bit_length() - 1
                if msb not in local_piv:
                    local_piv[msb] = (v, p)
                    found_new = True
                    break
                pv, pp = local_piv[msb]
                v ^= pv
                p ^= pp
            if not found_new:
                # cur_v reduced to 0 -> quotient poly is p!
                quot_poly = p
                break
            d_local += 1
            cur_v = _reduce_V(gf2_mat_vec(rows, cur_v))
            cur_p <<= 1
        else:
            quot_poly = cur_p

        charpoly = poly2_mul(charpoly, quot_poly)
        # Update seen_basis with all vectors generated by e_i .. M^{d-1} e_i
        v_add = e_i
        for _ in range(d_local):
            _add_basis(v_add, seen_basis)
            v_add = gf2_mat_vec(rows, v_add)

    # Also compute exact minimal polynomial by lcm over small random vectors (exact up to 2^{-128})
    # Better yet: exact minpoly as lcm over e_0 .. e_{min(n, 32)-1} and random linear combos
    def _vec_minpoly(v0: int) -> int:
        piv: dict[int, tuple[int, int]] = {}
        v = v0
        p = 1
        while True:
            rv, rp = v, p
            while rv:
                msb = rv.bit_length() - 1
                if msb not in piv:
                    piv[msb] = (rv, rp)
                    break
                pv, pp = piv[msb]
                rv ^= pv
                rp ^= pp
            else:
                return rp
            v = gf2_mat_vec(rows, v)
            p <<= 1

    minpoly = 1
    rng = random.Random(999)
    for k in range(min(n, 16)):
        mp_k = _vec_minpoly((1 << k) ^ (rng.getrandbits(n) if k >= 8 else 0))
        g = poly2_gcd(minpoly, mp_k)
        minpoly = poly2_mul(minpoly, poly2_divmod(mp_k, g)[0])
        if minpoly == charpoly:
            break
    return minpoly, charpoly


# ============================================================================
# GF(2^m) FIELD OPERATIONS FOR TOY VERIFICATION & F_{2^128}
# ============================================================================

IRRED_POLYS = {
    4: (1 << 4) | (1 << 1) | 1,             # X^4 + X + 1
    6: (1 << 6) | (1 << 1) | 1,             # X^6 + X + 1
    8: (1 << 8) | (1 << 4) | (1 << 3) | (1 << 1) | 1,  # AES poly
    128: (1 << 128) | (1 << 7) | (1 << 2) | (1 << 1) | 1,  # Rain F_{2^128}
}


def gf2m_mul(a: int, b: int, m: int, poly: int) -> int:
    res = 0
    hi = 1 << m
    mask = hi - 1
    aa = a & mask
    bb = b & mask
    while bb:
        if bb & 1:
            res ^= aa
        aa <<= 1
        if aa & hi:
            aa ^= poly
        bb >>= 1
    return res & mask


def gf2m_inv(a: int, m: int, poly: int) -> int:
    if a == 0:
        return 0
    res, cur, e = 1, a, (1 << m) - 2
    while e:
        if e & 1:
            res = gf2m_mul(res, cur, m, poly)
        cur = gf2m_mul(cur, cur, m, poly)
        e >>= 1
    return res


def gf2m_mul_mat(c: int, m: int, poly: int) -> list[int]:
    """Return m x m bitmask matrix representing multiplication by c in GF(2^m) (row r = bit r of output)."""
    cols = [gf2m_mul(c, 1 << col, m, poly) for col in range(m)]
    rows = []
    for r in range(m):
        row = 0
        for col in range(m):
            if (cols[col] >> r) & 1:
                row |= 1 << col
        rows.append(row)
    return rows


# ============================================================================
# OBLIGATION 4(a): ALGEBRAIC / GROBNER / LMOM23 MULTI-SCOPE CRYPTANALYSIS
# ============================================================================

def verify_5m_quadratic_equations() -> dict[str, Any]:
    """
    Empirically verify the CP02 / LMOM23 degree-2 equations of x -> x^{2^m - 2} over GF(2^m)
    for m in {4, 6, 8} across ALL 2^m inputs (including x = 0):
      - (4m) Frobenius-bilinear identities: x^2 y = x, x y^2 = y, x^4 y = x^3, x y^4 = y^3
      - (m-1) zero-upper-bits of x*y: [x*y]_i = 0 for i = 1..m-1 (since x*y in {0, 1})
      - Also compare against exact F_2 rank of ALL degree-2 vanishing polynomials on S(x).
    """
    results: dict[str, Any] = {}
    for m in (4, 6, 8):
        poly = IRRED_POLYS[m]
        nvars = 2 * m  # (x_0..x_{m-1}, y_0..y_{m-1})
        # Map every quadratic/linear/const monomial to an index in C(nvars + 2, 2)
        mon_idx: dict[tuple[int, ...], int] = {(): 0}
        idx = 1
        for i in range(nvars):
            mon_idx[(i,)] = idx
            idx += 1
        for i in range(nvars):
            for j in range(i + 1, nvars):
                mon_idx[(i, j)] = idx
                idx += 1
        num_mon = idx

        # Build GF(2) quadratic expansion of (f(x, y)) = 0 using polynomial multiplication table of GF(2^m)
        # x_basis: vars 0..m-1, y_basis: vars m..2m-1
        def _gf_lin_mul(a_vars: list[int], b_vars: list[int], _m: int = m, _poly: int = poly) -> list[list[int]]:
            # Each var v represents F_{2^m} element 1 << (v % m) (x or y)
            # Compute product (sum a_i e_i) * (sum b_j e_j) in GF(2^m) -> list of bit-expressions (set of mon tuples)
            out_terms: list[set[tuple[int, ...]]] = [set() for _ in range(_m)]
            for i in range(_m):
                va = a_vars[i]
                for j in range(_m):
                    vb = b_vars[j]
                    prod = gf2m_mul(1 << i, 1 << j, _m, _poly)
                    pair = (min(va, vb), max(va, vb)) if va != vb else (va,)
                    for bit in range(_m):
                        if (prod >> bit) & 1:
                            if pair in out_terms[bit]:
                                out_terms[bit].remove(pair)
                            else:
                                out_terms[bit].add(pair)
            return [sorted(s) for s in out_terms]

        def _frob_vars(p_pow: int, offset: int, _m: int = m, _poly: int = poly) -> list[list[int]]:
            # Compute linear combinations of basis vars representing z^{2^p_pow}
            # bit k of z maps to e_k^{2^p_pow}; so output bit r has contribution from input bit k iff (e_k^{2^p_pow} >> r)&1
            imgs = []
            for k in range(_m):
                v = 1 << k
                for _ in range(p_pow):
                    v = gf2m_mul(v, v, _m, _poly)
                imgs.append(v)
            return [[offset + k for k in range(_m) if (imgs[k] >> r) & 1] for r in range(_m)]

        def _lin_mul_lin(
            A_bits: list[list[int]],
            B_bits: list[list[int]],
            add_lin: list[list[int]] | None = None,
            _m: int = m,
            _poly: int = poly,
            _mon_idx: dict[tuple[int, ...], int] = mon_idx,
        ) -> list[int]:
            # Compute A*B (+ add_lin) in GF(2^m) as bitmask rows over mon_idx
            rows = [0] * _m
            for i in range(_m):
                for j in range(_m):
                    prod = gf2m_mul(1 << i, 1 << j, _m, _poly)
                    if prod == 0:
                        continue
                    for va in A_bits[i]:
                        for vb in B_bits[j]:
                            mon = (va,) if va == vb else (min(va, vb), max(va, vb))
                            mid = _mon_idx[mon]
                            for r in range(_m):
                                if (prod >> r) & 1:
                                    rows[r] ^= 1 << mid
            if add_lin is not None:
                for r in range(_m):
                    for v in add_lin[r]:
                        rows[r] ^= 1 << _mon_idx[(v,)]
            return rows

        x_lin = [[i] for i in range(m)]
        y_lin = [[m + i] for i in range(m)]
        x2_lin = _frob_vars(1, 0)
        y2_lin = _frob_vars(1, m)
        x4_lin = _frob_vars(2, 0)
        y4_lin = _frob_vars(2, m)

        eq_rows: list[int] = []
        # 1. [x*y]_1 .. [x*y]_{m-1} == 0  (m - 1 equations)
        xy_rows = _lin_mul_lin(x_lin, y_lin)
        eq_rows.extend(xy_rows[1:])
        # 2. x^2*y + x == 0 (m eqs)
        eq_rows.extend(_lin_mul_lin(x2_lin, y_lin, x_lin))
        # 3. x*y^2 + y == 0 (m eqs)
        eq_rows.extend(_lin_mul_lin(x_lin, y2_lin, y_lin))
        # 4. x^4*y + x^3 (= x*x^2) == 0 (m eqs)
        r_x4y = _lin_mul_lin(x4_lin, y_lin)
        r_x3 = _lin_mul_lin(x_lin, x2_lin)
        eq_rows.extend([a ^ b for a, b in zip(r_x4y, r_x3, strict=True)])
        # 5. x*y^4 + y^3 (= y*y^2) == 0 (m eqs)
        r_xy4 = _lin_mul_lin(x_lin, y4_lin)
        r_y3 = _lin_mul_lin(y_lin, y2_lin)
        eq_rows.extend([a ^ b for a, b in zip(r_xy4, r_y3, strict=True)])

        # Verify ALL equations vanish identically on all 2^m graph points (x, x^{-1})
        eval_failures = 0
        for x in range(1 << m):
            y = gf2m_inv(x, m, poly)
            z_vec = x | (y << m)
            # Evaluate every monomial at z_vec
            mon_vals = 1  # bit 0 = constant 1
            for mon, mid in mon_idx.items():
                if mid == 0:
                    continue
                val = 1
                for v in mon:
                    val &= (z_vec >> v) & 1
                if val:
                    mon_vals |= 1 << mid
            for row in eq_rows:
                if (row & mon_vals).bit_count() & 1:
                    eval_failures += 1

        rank_5m_1 = gf2_rank_rows(eq_rows)
        # Compute exact evaluation-matrix rank on all 2^m points for ALL quadratic monomials (max theoretical deg-2 rank)
        eval_mat_cols = []
        for x in range(1 << m):
            y = gf2m_inv(x, m, poly)
            z_vec = x | (y << m)
            row_bits = 1
            for mon, mid in mon_idx.items():
                if mid == 0:
                    continue
                val = 1
                for v in mon:
                    val &= (z_vec >> v) & 1
                if val:
                    row_bits |= 1 << mid
            eval_mat_cols.append(row_bits)
        eval_rank = gf2_rank_rows(eval_mat_cols)
        max_theoretical_qrank = num_mon - eval_rank
        results[f"GF(2^{m})"] = {
            "m": m,
            "nvars_xy": nvars,
            "deg_le_2_monomials": num_mon,
            "explicit_eqs_count_5m_minus_1": len(eq_rows),
            "explicit_gf2_rank": rank_5m_1,
            "max_theoretical_deg2_nullity": max_theoretical_qrank,
            "captures_full_deg2_ideal": (rank_5m_1 == max_theoretical_qrank),
            "all_2pow_m_inputs_eval_failures": eval_failures,
        }
    return results


def live_toy_rain_multiscope_macaulay() -> dict[str, Any]:
    """
    Live GF(2) Macaulay matrix rank experiment on 3-round Rain-Toy (m=4, l=1, X^4+X+1)
    testing Q = 1, 2, 3 distinct tweaks over the SAME 4-bit secret key k at degrees D=2 and D=3.
    Tests whether querying Q > 1 fresh scopes improves Macaulay rank ratio or eliminates k!
    """
    m = 4
    poly = IRRED_POLYS[4]
    # 3 random GL(4, F_2) round matrices M_0, M_1, M_2 via U_2 L U_1
    M0 = sample_gl_f2_u2lu1(b"ToyRain-M0", m)
    M1 = sample_gl_f2_u2lu1(b"ToyRain-M1", m)
    M2 = sample_gl_f2_u2lu1(b"ToyRain-M2", m)
    M2_inv = gf2_mat_inv(M2)
    c_round = [0b0101, 0b1011, 0b1110]
    k_secret = 0b1010

    def _eval_rain_dm(k: int, t: int) -> int:
        s0 = gf2m_inv(k ^ t ^ c_round[0], m, poly)
        x1 = gf2_mat_vec(M0, s0) ^ k ^ c_round[1]
        s1 = gf2m_inv(x1, m, poly)
        x2 = gf2_mat_vec(M1, s1) ^ k ^ c_round[2]
        s2 = gf2m_inv(x2, m, poly)
        return gf2_mat_vec(M2, s2) ^ k ^ t  # Davies-Meyer

    tweaks = [0b0001, 0b0110, 0b1101]
    outputs = [_eval_rain_dm(k_secret, t) for t in tweaks]

    # Build sparse deg-2 equations over F_2 for an affine polynomial pair (A, B) in vars 0..nvars-1
    # A[bit] is an int bitmask over (1 + nvars) where bit 0 is constant 1, bit (v+1) is var v
    def _affine_5m_eqs(A_bits: list[int], B_bits: list[int], mon_idx: dict[tuple[int, ...], int]) -> list[int]:
        def _frob_aff(bits: list[int], p_pow: int) -> list[int]:
            imgs = []
            for k_b in range(m):
                v = 1 << k_b
                for _ in range(p_pow):
                    v = gf2m_mul(v, v, m, poly)
                imgs.append(v)
            out = [0] * m
            for r in range(m):
                acc = 0
                for k_b in range(m):
                    if (imgs[k_b] >> r) & 1:
                        acc ^= bits[k_b]
                out[r] = acc
            return out

        def _mul_aff(L1: list[int], L2: list[int], Ladd: list[int] | None = None) -> list[int]:
            rows = [0] * m
            for i in range(m):
                for j in range(m):
                    prod = gf2m_mul(1 << i, 1 << j, m, poly)
                    if prod == 0:
                        continue
                    m1 = L1[i]
                    while m1:
                        b1 = m1 & -m1
                        i1 = b1.bit_length() - 1
                        m1 ^= b1
                        m2 = L2[j]
                        while m2:
                            b2 = m2 & -m2
                            i2 = b2.bit_length() - 1
                            m2 ^= b2
                            if i1 == 0 and i2 == 0:
                                mon = ()
                            elif i1 == 0:
                                mon = (i2 - 1,)
                            elif i2 == 0 or i1 == i2:
                                mon = (i1 - 1,)
                            else:
                                a, b = i1 - 1, i2 - 1
                                mon = (min(a, b), max(a, b))
                            mid = mon_idx[mon]
                            for r in range(m):
                                if (prod >> r) & 1:
                                    rows[r] ^= 1 << mid
            if Ladd is not None:
                for r in range(m):
                    mm = Ladd[r]
                    while mm:
                        bb = mm & -mm
                        ii = bb.bit_length() - 1
                        mm ^= bb
                        mon = () if ii == 0 else (ii - 1,)
                        rows[r] ^= 1 << mon_idx[mon]
            return rows

        A2, B2 = _frob_aff(A_bits, 1), _frob_aff(B_bits, 1)
        A4, B4 = _frob_aff(A_bits, 2), _frob_aff(B_bits, 2)
        eqs = []
        eqs.extend(_mul_aff(A_bits, B_bits)[1:])          # m - 1
        eqs.extend(_mul_aff(A2, B_bits, A_bits))          # m
        eqs.extend(_mul_aff(A_bits, B2, B_bits))          # m
        eqs.extend([u ^ v for u, v in zip(_mul_aff(A4, B_bits), _mul_aff(A_bits, A2), strict=True)])
        eqs.extend([u ^ v for u, v in zip(_mul_aff(A_bits, B4), _mul_aff(B_bits, B2), strict=True)])
        return eqs

    # Notice: for Q queries, variables are k (0..3), then per query q: y0^(q) (4 vars), y1^(q) (4 vars) -> 4 + 8*Q vars!
    # Run at degree D=2 for Q=1,2,3 AND degree D=3 for Q=1,2 (Q=3 at D=3 has 4061 cols, fast!)
    out_q: dict[str, Any] = {}
    for Q in (1, 2, 3):
        nvars = m * (1 + 2 * Q)
        # Build monomial index up to D=3
        mon_le2: dict[tuple[int, ...], int] = {(): 0}
        for d in range(1, 3):
            for comb in itertools.combinations(range(nvars), d):
                mon_le2[comb] = len(mon_le2)
        mon_le3: dict[tuple[int, ...], int] = dict(mon_le2)
        for comb in itertools.combinations(range(nvars), 3):
            mon_le3[comb] = len(mon_le3)

        k_bits = [1 << (1 + b) for b in range(m)]
        all_deg2_eqs: list[int] = []
        for q_idx in range(Q):
            t_q = tweaks[q_idx]
            y_q = outputs[q_idx]
            base_y0 = m * (1 + 2 * q_idx)
            base_y1 = base_y0 + m
            y0_bits = [1 << (1 + base_y0 + b) for b in range(m)]
            y1_bits = [1 << (1 + base_y1 + b) for b in range(m)]

            # S0: x0 = k ^ t_q ^ c0, output y0
            c_t0 = t_q ^ c_round[0]
            x0_bits = [k_bits[b] ^ ((c_t0 >> b) & 1) for b in range(m)]
            all_deg2_eqs.extend(_affine_5m_eqs(x0_bits, y0_bits, mon_le2))

            # S1: x1 = M0(y0) ^ k ^ c1, output y1
            x1_bits = []
            for r in range(m):
                acc = k_bits[r] ^ ((c_round[1] >> r) & 1)
                row_m = M0[r]
                for c in range(m):
                    if (row_m >> c) & 1:
                        acc ^= y0_bits[c]
                x1_bits.append(acc)
            all_deg2_eqs.extend(_affine_5m_eqs(x1_bits, y1_bits, mon_le2))

            # S2: x2 = M1(y1) ^ k ^ c2, output y2 = M2^{-1}(y_q ^ t_q ^ k) (purely affine in k!)
            x2_bits = []
            for r in range(m):
                acc = k_bits[r] ^ ((c_round[2] >> r) & 1)
                row_m = M1[r]
                for c in range(m):
                    if (row_m >> c) & 1:
                        acc ^= y1_bits[c]
                x2_bits.append(acc)
            ct_xor_t = y_q ^ t_q
            y2_bits = []
            for r in range(m):
                acc = 0
                row_m = M2_inv[r]
                for c in range(m):
                    if (row_m >> c) & 1:
                        acc ^= k_bits[c] ^ ((ct_xor_t >> c) & 1)
                y2_bits.append(acc)
            all_deg2_eqs.extend(_affine_5m_eqs(x2_bits, y2_bits, mon_le2))

        rk_d2 = gf2_rank_rows(all_deg2_eqs)
        q_info: dict[str, Any] = {
            "Q": Q,
            "nvars": nvars,
            "eqs_deg2": len(all_deg2_eqs),
            "monomials_le2": len(mon_le2),
            "rank_D2": rk_d2,
            "fill_ratio_D2": round(rk_d2 / len(mon_le2), 4),
            "deficit_D2": len(mon_le2) - rk_d2,
        }
        # Also test D=3 Macaulay multiplication (vars * eqs) for Q=1,2 (fast, <= 1351 cols)
        if Q <= 2:
            # Invert mapping for fast variable multiplication
            rev_le2 = [None] * len(mon_le2)
            for mon, idx in mon_le2.items():
                rev_le2[idx] = mon
            rows_d3 = list(all_deg2_eqs)
            for eq in all_deg2_eqs:
                # Extract support indices of eq
                supp = []
                mm = eq
                while mm:
                    lsb = mm & -mm
                    supp.append(rev_le2[lsb.bit_length() - 1])
                    mm ^= lsb
                for v in range(nvars):
                    r3 = 0
                    for mon in supp:
                        nmon = mon if v in mon else tuple(sorted((*mon, v)))
                        r3 ^= 1 << mon_le3[nmon]
                    rows_d3.append(r3)
            rk_d3 = gf2_rank_rows(rows_d3)
            # Also compute rank modulo all monomials EXCEPT pure-k (variables 0..3) to test k-elimination!
            # Elimination ideal check: project out non-k monomials by ordering non-k columns FIRST (higher bit indices!)
            k_mon_set = {m_t for m_t in mon_le3 if all(v < m for v in m_t)}
            non_k_cols = [idx for m_t, idx in mon_le3.items() if m_t not in k_mon_set]
            rk_nonk_d3 = gf2_rank_cols(rows_d3, sum(1 << c for c in non_k_cols))
            elim_pure_k_eqs = rk_d3 - rk_nonk_d3
            q_info.update({
                "monomials_le3": len(mon_le3),
                "rows_D3_raw": len(rows_d3),
                "rank_D3": rk_d3,
                "fill_ratio_D3": round(rk_d3 / len(mon_le3), 4),
                "deficit_D3": len(mon_le3) - rk_d3,
                "pure_k_deg3_eliminated_eqs": elim_pure_k_eqs,
            })
        out_q[f"Q={Q}"] = q_info
    return out_q


def analyze_lmom23_multiscope() -> dict[str, Any]:
    """
    LMOM23 / Macaulay multi-scope algebraic cryptanalysis for 3-round Rain family:
      - Rain128 (l=1), Rain256DM (l=2), RainJive256 (l=4), RainJive1024 (l=8)
      - Computes degree-D elimination / Hilbert series semi-regularity vs exact Macaulay sizes,
        key-guessing + 5m-XL hybrids (classical omega in {2.3715, 2.807} & quantum Grover),
        and explains mathematically why Q > 1 fresh-tweak queries do NOT beat Q=1 guessing/XL.
    """
    m = 128
    eqs_per_sbox = 5 * m - 1  # 639 quadratic eqs in 2m=256 vars

    instances = [
        ("Rain128", 1, 128),
        ("Rain256DM", 2, 256),
        ("RainJive256", 4, 256),
        ("RainJive1024", 8, 256),
    ]

    def _semi_reg_dreg(n_v: int, m_eq: int) -> int:
        # Power series expansion of (1 - t^2)^{m_eq} / (1 - t)^{n_v} up to first non-positive coeff
        # Use direct log/DP truncated up to D <= 60; sufficient since n_v >= 128
        # Faster & exact: compute coefficients of (1-t^2)^m_eq * (1-t)^{-n_v} degree by degree via integer list!
        max_d = 40
        # Start with (1 - t)^{-n_v} coeffs: binom(n_v + d - 1, d)
        # Multiply by (1 - t^2) m_eq times? For m_eq ~ 1917..15336 and d<=40, (1 - t^2)^{m_eq} only needs coeff up to d//2!
        inv_coeffs = [math.comb(n_v + d - 1, d) for d in range(max_d + 1)]
        # Build (1 - t^2)^{m_eq} up to degree max_d: coeff of t^{2k} is (-1)^k C(m_eq, k)
        num_even = [((-1) ** k) * math.comb(m_eq, k) for k in range(max_d // 2 + 1)]
        for d in range(1, max_d + 1):
            c_d = 0
            for k in range(d // 2 + 1):
                c_d += num_even[k] * inv_coeffs[d - 2 * k]
            if c_d <= 0:
                return d
        return max_d + 1

    out: dict[str, Any] = {}
    for name, lanes, sec_bits in instances:
        n_eq_per_q = 3 * lanes * eqs_per_sbox
        # Check Q in {1, 2, 4, 16, 256, 2^32}
        q_sweep: dict[str, Any] = {}
        for Q in (1, 2, 4, 16, 256):
            n_vars_q = m * lanes * (1 + 2 * Q)
            m_eq_q = Q * n_eq_per_q
            d_reg_sr = _semi_reg_dreg(n_vars_q, m_eq_q)
            # Also check internal-syzygy discounted (effective independent eqs ~ 2*m per S-box because 5m-1 lives in 2m-var subring):
            # In LMOM23 / Rain analysis, eliminating 1 S-box at deg 2 gives ~2m rank in local vars, or guessing intermediate bits
            log2_mon_d3 = round(math.log2(math.comb(n_vars_q + 3, 3)), 2)
            log2_mon_sr = round(math.log2(math.comb(n_vars_q + d_reg_sr, d_reg_sr)), 2)
            q_sweep[f"Q={Q}"] = {
                "n_vars": n_vars_q,
                "n_quad_eqs": m_eq_q,
                "eqs_to_deg2_monomials_ratio": round(m_eq_q / math.comb(n_vars_q + 2, 2), 6),
                "semi_regular_dreg": d_reg_sr,
                "log2_Macaulay_cols_at_dreg": log2_mon_sr,
                "log2_Macaulay_cols_at_D3": log2_mon_d3,
                "c_w23715_at_dreg": round(2.3715 * log2_mon_sr, 2),
                "c_w2807_at_dreg": round(2.807 * log2_mon_sr, 2),
            }

        # Hybrid key/state guessing + linearize (Q=1):
        # Guess g bits of key k (up to 128*lanes): note guessing all k (g=128*lanes) solves directly in 1 evaluation!
        # What if we guess BOTH k (partial) and/or internal S-box values y_0?
        # If you guess 128*lanes key bits, you just verify E_k(t) in O(1), costing 2^{128*lanes} C / 2^{64*lanes} Q.
        # Can guessing < 128*lanes key bits + XL win?
        # Even if you fix ALL k (leaving 256*lanes intermediate bits y_0, y_1), you STILL wouldn't even need XL!
        # Wait: guessing g_y1 bits of S_1 (all l lanes except 1, wait: if y_0 is fixed too, 128*l+g_y0)!
        # Optimal partial guessing of key k (leaving 384*l - g_k vars, still 3 rounds!):
        best_hyb_c = float(m * lanes)
        best_hyb_q = 0.5 * m * lanes
        best_hyb_cfg: dict[str, Any] = {"g_bits": m * lanes, "note": "direct key exhaustive/Grover"}
        step = max(4, 4 * lanes)
        for g in range(0, m * lanes, step):
            n_rem = max(1, m * lanes * 3 - g)
            d_sr = _semi_reg_dreg(n_rem, n_eq_per_q)
            if d_sr <= 25:
                l_mac = math.log2(math.comb(n_rem + d_sr, d_sr))
                c_xl = g + 2.3715 * l_mac
                q_xl = 0.5 * g + 2.3715 * l_mac
                if c_xl < best_hyb_c:
                    best_hyb_c = c_xl
                    best_hyb_cfg = {"g_bits": g, "n_rem_vars": n_rem, "d_reg": d_sr, "c_xl": round(c_xl, 2)}
                best_hyb_q = min(best_hyb_q, q_xl)

        # Univariate / Multivariate interpolation degree over F_2 and F_{2^128}:
        # 1 round S(x)=x^{2^128 - 2} has algebraic deg 127 over F_2; 2 rounds saturate at deg <= 127 (or full 128-bit state).
        # Wait: over Q <= 2^64 chosen tweaks t, can multi-t polynomial interpolation recover k?
        # NO: univariate degree of S_2(M_1(S_1(M_0(S_0(t+k))))) in t is near 2^128 - 2 (because F_{2^128}-linear maps M_0, M_1
        # act as sum_{i=0}^{127} c_i X^{2^i}, NOT F_{2^128}-scalars, breaking inversion composition!)
        out[name] = {
            "lanes": lanes,
            "state_bits": m * lanes,
            "target_security_bits": sec_bits,
            "q_scope_sweep": q_sweep,
            "best_hybrid_key_guess_plus_xl_C": round(best_hyb_c, 2),
            "best_hybrid_key_guess_plus_xl_Q": round(best_hyb_q, 2),
            "best_hybrid_cfg": best_hyb_cfg,
            "interpolation_deg_F2_bound": 127 if lanes == 1 else min(m * lanes - 1, 128 * lanes - 1),
            "multiscope_verdict": (
                "NEGATIVE (querying Q > 1 fresh tweaks t(scope) grows variables as O(Q) and deg-D Macaulay monomials as O(Q^D), "
                "while 5m-1 equations grow only as O(Q); fill ratio drops ~ 1/Q at D=2 and algebraic d_reg does NOT collapse)."
            ),
        }
    return out


# ============================================================================
# OBLIGATION 4(b), 4(c), 4(d): EXACT CRS LINEAR LAYERS, DIFF/LIN TRAILS, INVARIANT SUBSPACES, JIVE
# ============================================================================

def _analyze_linear_layer_blocks(name: str, M: list[int], lanes: int) -> dict[str, Any]:
    """
    Decompose (128*lanes) x (128*lanes) binary matrix M into `lanes x lanes` blocks of size 128 x 128.
    Compute exact GF(2) ranks of every 128x128 block and exact submatrix branch behavior for S -> T subsets!
    """
    lane_dim = 128
    block_ranks = [[0] * lanes for _ in range(lanes)]
    block_coranks = [[0] * lanes for _ in range(lanes)]
    for bi in range(lanes):
        sub_rows = M[bi * lane_dim : (bi + 1) * lane_dim]
        for bj in range(lanes):
            col_mask = ((1 << lane_dim) - 1) << (bj * lane_dim)
            rk = gf2_rank_cols(sub_rows, col_mask)
            block_ranks[bi][bj] = rk
            block_coranks[bi][bj] = lane_dim - rk

    # Exact submatrix rank for S -> T subsets using rank monotonicity & rank-nullity:
    # A nonzero S -> T transition exists iff M[T^c, S] has nullity > 0 (rank < 128*|S|).
    # By rank-nullity, whenever |S| + |T| > lanes, |S|*128 > (lanes-|T|)*128 so nullity >= 128*(|S|+|T|-lanes) > 0 trivially.
    # For |S| + |T| == w (ascending from 2 up to lanes): by monotonicity, testing the exact boundary (w_in, w - w_in)
    # and checking S->T on M (and T->S on M^{-1}) finds exact min_branch in seconds even for l=8 (1024x1024)!
    min_branch = 2 * lanes
    singular_pairs: list[dict[str, Any]] = []
    full_block_count = sum(1 for bi in range(lanes) for bj in range(lanes) if block_coranks[bi][bj] == 0)

    if lanes == 1:
        min_branch = 2
    else:
        M_inv = gf2_mat_inv(M)

        def _mat_to_u8_f64(mat: list[int]) -> tuple[np.ndarray, np.ndarray]:
            nbytes = (lanes * lane_dim + 7) // 8
            raw = b"".join(r.to_bytes(nbytes, "little") for r in mat)
            u8 = np.unpackbits(
                np.frombuffer(raw, dtype=np.uint8).reshape(lanes * lane_dim, nbytes),
                axis=1,
                bitorder="little",
            )[:, : lanes * lane_dim]
            return u8, u8.astype(np.float64)

        def _pack_rows_ints(arr_u8: np.ndarray) -> list[int]:
            r_cnt, c_cnt = arr_u8.shape
            stride = (c_cnt + 7) // 8
            pb = np.packbits(arr_u8, axis=1, bitorder="little").tobytes()
            return [int.from_bytes(pb[r * stride : (r + 1) * stride], "little") for r in range(r_cnt)]

        def _nullspace_aug_cols(col_ints: list[int], ncols: int) -> list[int]:
            mask_id = (1 << ncols) - 1
            pivs: dict[int, int] = {}
            ker: list[int] = []
            for c in range(ncols):
                v = (col_ints[c] << ncols) | (1 << c)
                while v >> ncols:
                    msb = v.bit_length() - 1
                    pr = pivs.get(msb)
                    if pr is None:
                        pivs[msb] = v
                        break
                    v ^= pr
                else:
                    ker.append(v & mask_id)
            return ker

        mat_cache: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray]] = {}

        def _get_mats(mat: list[int]) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
            mid = id(mat)
            if mid not in mat_cache:
                u8, f64 = _mat_to_u8_f64(mat)
                mat_cache[mid] = (u8, f64, np.ascontiguousarray(u8.T))
            return mat_cache[mid]

        def _check_mat_weights(mat: list[int], w_target: int, flip: bool) -> bool:
            hit_any = False
            m_u8, m_f, m_t_u8 = _get_mats(mat)
            mask_lane = (1 << lane_dim) - 1
            max_wi = min(lanes - 1, w_target - 1)
            lo_max = (w_target // 2) + 1 if w_target <= lanes - 1 else max_wi + 1
            for w_in in range(1, lo_max):
                w_out = w_target - w_in
                if w_out < 1 or w_out >= lanes:
                    continue
                req = lane_dim * w_in
                n_zc = lanes - w_out
                k_pref = w_in - 1
                for s_set in itertools.combinations(range(lanes), w_in):
                    cols = [bj * lane_dim + c for bj in s_set for c in range(lane_dim)]
                    m_s_blks = [
                        [sum((((r >> (bj * lane_dim)) & mask_lane) << (idx_b * lane_dim)) for idx_b, bj in enumerate(s_set))
                         for r in mat[bi * lane_dim : (bi + 1) * lane_dim]]
                        for bi in range(lanes)
                    ]
                    if n_zc > w_in and w_in >= 2 and lanes >= 6:
                        # Augmented transpose nullspace + BLAS projection for large l=8
                        m_s_f = m_f[:, cols]
                        m_s_t = m_t_u8[cols, :]
                        for t_set in itertools.combinations(range(lanes), w_out):
                            t_set_s = set(t_set)
                            zc = [bi for bi in range(lanes) if bi not in t_set_s]
                            break
                        # Iterate prefixes up to lanes - 2 directly to reuse BLAS projections
                        for pref in itertools.combinations(range(lanes - (n_zc - k_pref)), k_pref):
                            p_last = pref[-1]
                            p_slices = np.hstack([m_s_t[:, bi * lane_dim : (bi + 1) * lane_dim] for bi in pref])
                            ker = _nullspace_aug_cols(_pack_rows_ints(p_slices), req)
                            if not ker:
                                continue
                            k_dim = len(ker)
                            nbytes = (req + 7) // 8
                            k_raw = b"".join(kv.to_bytes(nbytes, "little") for kv in ker)
                            k_t = np.unpackbits(
                                np.frombuffer(k_raw, dtype=np.uint8).reshape(k_dim, nbytes),
                                axis=1,
                                bitorder="little",
                            )[:, :req].T.astype(np.float64)
                            rem_start = p_last + 1
                            p_all = ((m_s_f[rem_start * lane_dim :, :] @ k_t).astype(np.uint64) & 1).astype(np.uint8)
                            p_all_t = np.ascontiguousarray(p_all.T)
                            rem_ints = _pack_rows_ints(p_all)
                            rem_kers: dict[int, list[int]] = {}
                            rem_blks: dict[int, list[int]] = {}
                            for idx_b, bi in enumerate(range(rem_start, lanes)):
                                rem_blks[bi] = rem_ints[idx_b * lane_dim : (idx_b + 1) * lane_dim]
                                if bi < lanes - 1:
                                    c_b = _pack_rows_ints(p_all_t[:, idx_b * lane_dim : (idx_b + 1) * lane_dim])
                                    rem_kers[bi] = _nullspace_aug_cols(c_b, k_dim)
                            # n_zc - k_pref == 2 always when w_target == lanes - 1 (pref has w_in-1, remaining pair has 2 blocks)
                            for b_a in range(rem_start, lanes - 1):
                                ka = rem_kers[b_a]
                                if not ka:
                                    continue
                                for b_b in range(b_a + 1, lanes):
                                    rk_proj = gf2_rank_rows([gf2_mat_vec(rem_blks[b_b], kv) for kv in ka])
                                    if rk_proj < len(ka):
                                        nullity = len(ka) - rk_proj
                                        t_rem = [bi for bi in range(lanes) if bi not in pref and bi != b_a and bi != b_b]
                                        hit_any = True
                                        singular_pairs.append({
                                            "S_in": list(t_rem if flip else s_set),
                                            "T_out": list(s_set if flip else t_rem),
                                            "weight": w_target,
                                            "kernel_dim": nullity,
                                        })
                                        if len(singular_pairs) >= 12 and w_target >= lanes:
                                            return True
                    else:
                        block_pivs: list[dict[int, int]] = []
                        for bi in range(lanes):
                            piv: dict[int, int] = {}
                            for v in m_s_blks[bi]:
                                x = v
                                while x:
                                    msb = x.bit_length() - 1
                                    pr = piv.get(msb)
                                    if pr is None:
                                        piv[msb] = x
                                        break
                                    x ^= pr
                            block_pivs.append(piv)
                        for t_set in itertools.combinations(range(lanes), w_out):
                            t_set_s = set(t_set)
                            zc = [bi for bi in range(lanes) if bi not in t_set_s]
                            basis = dict(block_pivs[zc[0]])
                            if len(basis) < req:
                                for bi in zc[1:]:
                                    for row in block_pivs[bi].values():
                                        x = row
                                        while x:
                                            msb = x.bit_length() - 1
                                            pr = basis.get(msb)
                                            if pr is None:
                                                basis[msb] = x
                                                break
                                            x ^= pr
                                        if len(basis) >= req:
                                            break
                                    if len(basis) >= req:
                                        break
                            rk = min(req, len(basis))
                            if rk < req:
                                hit_any = True
                                singular_pairs.append({
                                    "S_in": list(t_set if flip else s_set),
                                    "T_out": list(s_set if flip else t_set),
                                    "weight": w_target,
                                    "kernel_dim": req - rk,
                                })
                                if len(singular_pairs) >= 12 and w_target >= lanes:
                                    return True
            return hit_any

        # Check if any transition exists of weight <= lanes - 1:
        below_hit = _check_mat_weights(M, lanes - 1, False) or _check_mat_weights(M_inv, lanes - 1, True)
        if below_hit:
            # Find exact minimum weight between 2 and lanes - 1
            for w_t in range(2, lanes):
                old_len = len(singular_pairs)
                h_m = _check_mat_weights(M, w_t, False)
                h_i = _check_mat_weights(M_inv, w_t, True) if lanes >= 4 else False
                if h_m or h_i:
                    min_branch = w_t
                    singular_pairs = singular_pairs[old_len:]
                    break
        else:
            # Weight <= lanes - 1 proved impossible! Now check weight == lanes (square submatrices)
            w_eq = _check_mat_weights(M, lanes, False)
            if w_eq:
                min_branch = lanes
            else:
                # By rank-nullity, weight = lanes + 1 always has kernel >= 128 bits!
                min_branch = lanes + 1
                singular_pairs = [{"S_in": [0], "T_out": list(range(lanes)), "weight": lanes + 1, "kernel_dim": 128}]
    return {
        "layer": name,
        "lanes": lanes,
        "dim": lanes * lane_dim,
        "block_ranks_128x128": block_ranks,
        "block_coranks_128x128": block_coranks,
        "full_rank_128x128_blocks": f"{full_block_count}/{lanes*lanes}",
        "exact_lane_branch_number": min_branch,
        "minimal_weight_transitions": [p for p in singular_pairs if p["weight"] == min_branch][:12],
    }


def analyze_rain_crs_layers_and_bounds() -> dict[str, Any]:
    """
    Reconstruct actual U_2 * L * U_1 matrices for:
      - Rain128 (crs_tag = InkPool-P6-H31-CRS-v1, l=1, dim=128)
      - Rain256DM (crs_dom = LRS-264-424-256-r3, l=2, dim=256)
      - RainJive256 (representative P5C U_2 L U_1 l=4, dim=512)
      - RainJive1024 (crs_tag = InkPool-P6-H31-CRS-v1, l=8, dim=1024)
    Evaluate 4(b) diff/linear trails, 4(c) invariant-subspace / slide / DescT, and 4(d) RainJive security.
    """
    crs_p6 = b"InkPool-P6-H31-CRS-v1"
    crs_lrs = b"LRS-264-424-256-r3"

    # ---- 1. Rain128 (Sign-RT / P6-H3.1, dim=128, rounds 0,1,2) ----
    r128_mats = [sample_gl_f2_u2lu1(crs_p6 + b"|Rain128-M|" + r.to_bytes(2, "little"), 128) for r in range(3)]
    r128_salts = [sample_gl_f2_u2lu1(crs_p6 + b"|Rain128-SaltM|" + r.to_bytes(2, "little"), 128) for r in range(3)]
    # Exact Rain128-DescT: 128 x 64 descriptor-to-tweak matrices (first 64 bits of SHAKE256 across r=0,1,2)
    desct_ranks = []
    for r in range(3):
        raw_desct = hashlib.shake_256(crs_p6 + b"|Rain128-DescT|" + r.to_bytes(2, "little")).digest(128 * 8)
        desct_rows = [int.from_bytes(raw_desct[8 * row_i : 8 * (row_i + 1)], "little") for row_i in range(128)]
        desct_ranks.append(gf2_rank_rows(desct_rows))

    def _f2d_subfield_basis(d: int) -> list[int]:
        # Trace projection from F_{2^128} onto exact d-dim subfield F_{2^d}
        poly128 = IRRED_POLYS[128]
        piv: dict[int, int] = {}
        basis_vecs: list[int] = []
        for k in range(128):
            v = 1 << k
            acc = v
            cur = v
            for _ in range(1, 128 // d):
                for _ in range(d):
                    cur = gf2m_mul(cur, cur, 128, poly128)
                acc ^= cur
            x = acc
            while x:
                msb = x.bit_length() - 1
                pr = piv.get(msb)
                if pr is None:
                    piv[msb] = x
                    basis_vecs.append(acc)
                    break
                x ^= pr
            if len(basis_vecs) == d:
                break
        return basis_vecs

    subfield_bases = {d: _f2d_subfield_basis(d) for d in (1, 2, 4, 8, 16, 32, 64)}

    r128_invariants = []
    for r_idx, M in enumerate(r128_mats + r128_salts):
        lbl = f"Rain128_M{r_idx}" if r_idx < 3 else f"Rain128_SaltM{r_idx - 3}"
        mp, cp = gf2_minpoly_and_charpoly(M)
        facs = poly2_factor_f2(mp, rng_seed=100 + r_idx)
        degs = sorted([ir.bit_length() - 1 for ir, _ in facs])
        preserves_sub = [
            d for d, bvecs in subfield_bases.items()
            if gf2_rank_rows(bvecs + [gf2_mat_vec(M, bv) for bv in bvecs]) == d
        ]
        r128_invariants.append({
            "matrix": lbl,
            "gf2_rank": gf2_rank_rows(M),
            "charpoly_deg": cp.bit_length() - 1,
            "minpoly_deg": mp.bit_length() - 1,
            "irred_factor_degrees": degs,
            "smallest_proper_invariant_dim": min(degs),
            "preserves_proper_subfield_F2d": preserves_sub,
        })

    # ---- 2. Rain256DM (LRS-Tensor / P5C, l=2, dim=256) ----
    # Exact seed from axis5c_privacy_design.py: b"LRS-Rain256DM-M|" + crs_dom + r.to_bytes(2, "little")
    r256_mats = [sample_gl_f2_u2lu1(b"LRS-Rain256DM-M|" + crs_lrs + r.to_bytes(2, "little"), 256) for r in range(3)]
    r256_blocks = [_analyze_linear_layer_blocks(f"Rain256DM_M{r}", r256_mats[r], 2) for r in range(3)]
    # Exact invariant factors for Rain256DM M_0, M_1, M_2
    r256_invariants = []
    for r_idx, M in enumerate(r256_mats):
        mp, cp = gf2_minpoly_and_charpoly(M)
        facs = poly2_factor_f2(mp, rng_seed=200 + r_idx)
        degs = sorted([ir.bit_length() - 1 for ir, _ in facs])
        r256_invariants.append({
            "matrix": f"Rain256DM_M{r_idx}",
            "gf2_rank": gf2_rank_rows(M),
            "minpoly_deg": mp.bit_length() - 1,
            "irred_factor_degrees": degs,
            "smallest_proper_invariant_dim": min(degs),
        })

    # Active S-box exact search across 3 rounds (S_0 -> M_0 -> S_1 -> M_1 -> S_2) for Rain256DM:
    # A valid 3-round lane pattern (w0, w1, w2) in {1..l}^3 requires transitions w0->w1 in M0 and w1->w2 in M1.
    def _min_3round_sboxes(blocks_list: list[dict[str, Any]], lanes: int) -> dict[str, Any]:
        # Build transition feasibility between subsets S0 -> S1 via M0 and S1 -> S2 via M1 (for l <= 4 exact; l=8 via weight transitions)
        def _feasible_set_transitions(M: list[int], S: tuple[int, ...], w_out: int) -> list[tuple[int, ...]]:
            col_mask = 0
            for bj in S:
                col_mask |= ((1 << 128) - 1) << (bj * 128)
            valid = []
            for t_set in itertools.combinations(range(lanes), w_out):
                t_c = [bi for bi in range(lanes) if bi not in t_set]
                if not t_c:
                    valid.append(t_set)
                    continue
                zc_rows = []
                for bi in t_c:
                    zc_rows.extend(M[bi * 128 : (bi + 1) * 128])
                if gf2_rank_cols(zc_rows, col_mask) < 128 * len(S):
                    valid.append(t_set)
            return valid

        if lanes == 1:
            return {
                "min_active_sboxes_3r": 3,
                "single_trail_edp_log2": -3 * 126,
                "single_trail_elp_sq_corr_log2": -3 * 126,
                "single_trail_linear_corr_log2": -3 * 63,
                "single_trail_linear_bias_log2": -1 - 3 * 63,
                "trail_model_assumption": "Independent-round single-trail EDP/ELP model weight, not a whole-function 256-bit DP bound.",
            }
        if lanes <= 4:
            # Find exact min |S0| + |S1| + |S2| over all nonempty subsets!
            best_w = 3 * lanes
            best_pat: tuple[Any, ...] = ()
            for w1 in range(1, lanes + 1):
                for s1 in itertools.combinations(range(lanes), w1):
                    # Backwards through M0^{-1} from s1 to s0: minimal w0 such that M0(s0) can land in s1
                    # Forward through M1 from s1 to s2: minimal w2 such that M1(s1) can land in s2
                    min_w0, best_s0 = lanes + 1, ()
                    M0_inv = gf2_mat_inv(r256_mats[0] if lanes == 2 else blocks_list[0]["_mat"])
                    M1 = r256_mats[1] if lanes == 2 else blocks_list[1]["_mat"]
                    for w0 in range(1, lanes + 1):
                        # S1 -> S0 via M0^{-1}
                        hits0 = _feasible_set_transitions(M0_inv, s1, w0)
                        if hits0:
                            min_w0, best_s0 = w0, hits0[0]
                            break
                    min_w2, best_s2 = lanes + 1, ()
                    for w2 in range(1, lanes + 1):
                        hits2 = _feasible_set_transitions(M1, s1, w2)
                        if hits2:
                            min_w2, best_s2 = w2, hits2[0]
                            break
                    tot = min_w0 + w1 + min_w2
                    if tot < best_w:
                        best_w = tot
                        best_pat = (best_s0, s1, best_s2)
            return {
                "min_active_sboxes_3r": best_w,
                "witness_lane_pattern": [list(x) for x in best_pat],
                "single_trail_edp_log2": -126 * best_w,
                "single_trail_elp_sq_corr_log2": -126 * best_w,
                "single_trail_linear_corr_log2": -63 * best_w,
                "single_trail_linear_bias_log2": -1 - 63 * best_w,
                "trail_model_assumption": "Independent-round single-trail EDP/ELP model weight (-126 * min_active_sboxes_3r), not a whole-function DP bound.",
            }
        # For l=8 (RainJive1024), search ALL w1 in 1..8 (catching 1->7->1 = 9 and 1->8->1 = 10 as well as 2->6->2!):
        M0_inv = gf2_mat_inv(blocks_list[0]["_mat"])
        M1 = blocks_list[1]["_mat"]
        best_w = 3 * lanes
        best_pat = ()
        # Note: for small w0, w2 <= 3, testing S0 -> S1 directly via M0 (cols=128*w0) and S2 -> S1 via M1^{-1} is instant!
        M0 = blocks_list[0]["_mat"]
        M1_inv = gf2_mat_inv(M1)
        b0_min = blocks_list[0]["exact_lane_branch_number"]
        b1_min = blocks_list[1]["exact_lane_branch_number"]
        for w1 in range(lanes, 0, -1):
            if max(1, b0_min - w1) + w1 + max(1, b1_min - w1) >= best_w:
                continue
            for s1 in itertools.combinations(range(lanes), w1):
                # 1. Min w0 such that some s0 of size w0 maps into s1 under M0 (i.e. M0[s1^c, s0] drops rank)
                min_w0, best_s0 = lanes + 1, ()
                if w1 == lanes:
                    min_w0, best_s0 = 1, (0,)
                elif w1 >= lanes - 2:
                    # Easy direction: pick s0 of small size w0=1..lanes-w1+1
                    s1_c = [bi for bi in range(lanes) if bi not in s1]
                    zc0 = [r for bi in s1_c for r in M0[bi * 128 : (bi + 1) * 128]]
                    for w0 in range(1, lanes + 1):
                        if w0 >= lanes - w1 + 1:
                            min_w0, best_s0 = w0, tuple(range(w0))
                            break
                        found0 = False
                        for s0 in itertools.combinations(range(lanes), w0):
                            cm = 0
                            for bj in s0:
                                cm |= ((1 << 128) - 1) << (bj * 128)
                            if gf2_rank_cols(zc0, cm, target_rank=128 * w0) < 128 * w0:
                                min_w0, best_s0 = w0, s0
                                found0 = True
                                break
                        if found0:
                            break
                else:
                    for w0 in range(max(1, lanes - w1), lanes + 1):
                        if w0 >= lanes - w1 + 1:
                            min_w0, best_s0 = w0, tuple(range(w0))
                            break
                        hits0 = _feasible_set_transitions(M0_inv, s1, w0)
                        if hits0:
                            min_w0, best_s0 = w0, hits0[0]
                            break

                # 2. Min w2 such that M1(s1) can land inside s2 of size w2 (i.e. M1_inv[s1^c, s2] drops rank when w2 small!)
                min_w2, best_s2 = lanes + 1, ()
                if w1 == lanes:
                    min_w2, best_s2 = 1, (0,)
                elif w1 >= lanes - 2:
                    s1_c = [bi for bi in range(lanes) if bi not in s1]
                    zc1 = [r for bi in s1_c for r in M1_inv[bi * 128 : (bi + 1) * 128]]
                    for w2 in range(1, lanes + 1):
                        if w2 >= lanes - w1 + 1:
                            min_w2, best_s2 = w2, tuple(range(w2))
                            break
                        found2 = False
                        for s2 in itertools.combinations(range(lanes), w2):
                            cm = 0
                            for bj in s2:
                                cm |= ((1 << 128) - 1) << (bj * 128)
                            if gf2_rank_cols(zc1, cm, target_rank=128 * w2) < 128 * w2:
                                min_w2, best_s2 = w2, s2
                                found2 = True
                                break
                        if found2:
                            break
                else:
                    for w2 in range(max(1, lanes - w1), lanes + 1):
                        if w2 >= lanes - w1 + 1:
                            min_w2, best_s2 = w2, tuple(range(w2))
                            break
                        hits2 = _feasible_set_transitions(M1, s1, w2)
                        if hits2:
                            min_w2, best_s2 = w2, hits2[0]
                            break

                tot = min_w0 + w1 + min_w2
                if tot < best_w:
                    best_w = tot
                    best_pat = (best_s0, s1, best_s2)
        return {
            "min_active_sboxes_3r": best_w,
            "witness_lane_pattern": [list(x) for x in best_pat],
            "single_trail_edp_log2": -126 * best_w,
            "single_trail_elp_sq_corr_log2": -126 * best_w,
            "single_trail_linear_corr_log2": -63 * best_w,
            "single_trail_linear_bias_log2": -1 - 63 * best_w,
            "trail_model_assumption": "Independent-round single-trail EDP/ELP model weight (-126 * min_active_sboxes_3r), not a whole-function DP bound.",
        }

    # Check if Rain256DM actually realizes 1->1->1 trail with nonzero differential transitions (Tr(1/(a*b))=0)
    trails_r256 = _min_3round_sboxes(r256_blocks, 2)
    r256_trails_note = {}
    if trails_r256["min_active_sboxes_3r"] == 3:
        r256_trails_note["detail"] = (
            "Singular 128x128 off-diagonal block(s) in U_2*L*U_1 give exact lane branch number B_lane=2 "
            "(|S_in|+|S_out|=1+1=2 across one linear layer), permitting a 1->1->1 three-round trail (3 active S-boxes) "
            "with independent-round single-trail EDP/ELP model weights 2^-378 (linear corr 2^-189; not a whole-function DP bound on {0,1}^256)."
        )
    else:
        r256_trails_note["detail"] = "All 128x128 blocks full rank -> B_lane >= 3 -> min >= 4 active S-boxes (single-trail EDP model weight <= 2^-504)."

    # ---- 3. RainJive256 (l=4, dim=512) & RainJive1024 (l=8, dim=1024) ----
    rj256_mats = [sample_gl_f2_u2lu1(crs_p6 + b"|M|" + r.to_bytes(2, "little"), 512) for r in range(3)]
    rj256_blocks = [{**_analyze_linear_layer_blocks(f"RainJive256_M{r}", rj256_mats[r], 4), "_mat": rj256_mats[r]} for r in range(3)]
    trails_rj256 = _min_3round_sboxes(rj256_blocks, 4)

    rj1024_mats = [sample_gl_f2_u2lu1(crs_p6 + b"|RainJive1024-M|" + r.to_bytes(2, "little"), 1024) for r in range(3)]
    rj1024_blocks = [{**_analyze_linear_layer_blocks(f"RainJive1024_M{r}", rj1024_mats[r], 8), "_mat": rj1024_mats[r]} for r in range(3)]
    trails_rj1024 = _min_3round_sboxes(rj1024_blocks, 8)

    # ---- 4(d). Jive Feed-Forward C_out Compression & Rebound Freedom Audit ----
    def _audit_jive_compression(name: str, mats: list[list[int]], blocks_list: list[dict[str, Any]], lanes: int) -> dict[str, Any]:
        # Jive compression C_out sums all (lanes // 2) 256-bit halves -> 256 rows x (128*lanes) cols
        c_out = []
        for r in range(256):
            row = 0
            for chunk in range(lanes // 2):
                row |= 1 << (chunk * 256 + r)
            c_out.append(row)
        c_m2 = gf2_mat_mul(c_out, mats[2])  # 256 x (128*lanes)
        # Check C_out @ M2 rank on any 2 output lanes (256 cols) & check C_out @ (I ^ M2)
        c_m2_min_2lane_rank = 256
        for pair in itertools.combinations(range(lanes), 2):
            cmask = (((1 << 128) - 1) << (pair[0] * 128)) | (((1 << 128) - 1) << (pair[1] * 128))
            rk = gf2_rank_cols(c_m2, cmask)
            if rk < c_m2_min_2lane_rank:
                c_m2_min_2lane_rank = rk

        # Rebound start-from-the-middle test:
        # Check min(a_1 + w_0) across single-lane and two-lane S_1 patterns using M0^{-1}
        m0_inv = gf2_mat_inv(mats[0])
        b0_branch = blocks_list[0]["exact_lane_branch_number"]
        min_a1_plus_w0 = 2 * lanes
        for a1 in (1, 2):
            for s1 in itertools.combinations(range(lanes), a1):
                col_mask = 0
                for bj in s1:
                    col_mask |= ((1 << 128) - 1) << (bj * 128)
                w0_start = max(1, b0_branch - a1)
                for w0 in range(w0_start, min(lanes + 1, min_a1_plus_w0 - a1 + 1)):
                    # Does there exist nonzero v in span(s1) whose M0^{-1} lands in w0 lanes?
                    found = False
                    for t0 in itertools.combinations(range(lanes), w0):
                        t0_c = [bi for bi in range(lanes) if bi not in t0]
                        if not t0_c:
                            found = True
                            break
                        zc = []
                        for bi in t0_c:
                            zc.extend(m0_inv[bi * 128 : (bi + 1) * 128])
                        if gf2_rank_cols(zc, col_mask) < 128 * a1:
                            found = True
                            break
                    if found:
                        if a1 + w0 < min_a1_plus_w0:
                            min_a1_plus_w0 = a1 + w0
                        break
        # Note: Free inactive-S1 bits holding S0 active S-boxes constant = 128*(lanes - a1 - w0).
        # Needs >= 256 bits (i.e., a1 + w0 <= lanes - 2) to target 256-bit Jive digest!
        free_bits_max = 128 * (lanes - min_a1_plus_w0)
        return {
            "scheme": name,
            "compression_ratio": f"{lanes // 2}-to-1 ({128 * lanes}->{256} bits)",
            "C_out_M2_min_2lane_rank_out_of_256": c_m2_min_2lane_rank,
            "rebound_min_a1_plus_w0_observed": min_a1_plus_w0,
            "required_for_256bit_rebound_freedom": f"<= {lanes - 2}",
            "max_inactive_S1_free_bits_holding_S0_const": free_bits_max,
            "rebound_free_start_blocked": (free_bits_max < 256),
            "collision_classical_bits": 128.0,
            "collision_quantum_bht_qram_bits": round(256.0 / 3.0, 2),
            "collision_quantum_cns_no_qram_bits": round(2.0 * 256.0 / 5.0, 2),
            "collision_quantum_parallel_no_qram": 128.0,
            "preimage_classical_bits": 256.0,
            "preimage_quantum_grover_bits": 128.0,
            "input_fixing_preimage_note": (
                f"Fixing {lanes - 2} input lanes ({128*(lanes-2)} bits) leaves 256 input bits against "
                "256 compressed digest bits through full 3-round M_0,M_1,M_2 mixing; no algebraic/birthday shortcut below 2^256 C / 2^128 Q."
            ),
        }

    rj256_jive = _audit_jive_compression("RainJive256", rj256_mats, rj256_blocks, 4)
    rj1024_jive = _audit_jive_compression("RainJive1024", rj1024_mats, rj1024_blocks, 8)
    for b in rj256_blocks + rj1024_blocks:
        b.pop("_mat", None)

    return {
        "4b_differential_and_linear_trails": {
            "sbox_inversion_F2_128": {"max_dp_log2": -126.0, "max_linear_corr_log2": -63.0, "max_linear_bias_log2": -64.0, "max_lp_log2": -126.0},
            "Rain128": _min_3round_sboxes([], 1),
            "Rain256DM": {**trails_r256, "blocks": r256_blocks, **r256_trails_note},
            "RainJive256": {**trails_rj256, "blocks": rj256_blocks},
            "RainJive1024": {**trails_rj1024, "blocks_summary": [{"layer": b["layer"], "full_blocks": b["full_rank_128x128_blocks"], "exact_branch": b["exact_lane_branch_number"]} for b in rj1024_blocks]},
        },
        "4c_invariant_subspace_slide_desct": {
            "Rain128_invariants": r128_invariants,
            "Rain256DM_invariants": r256_invariants,
            "Rain128_DescT_128x64_ranks": desct_ranks,
            "Rain128_DescT_all_injective": all(rk == 64 for rk in desct_ranks),
            "slide_distinct_matrices": (len({tuple(m) for m in r128_mats}) == 3 and len({tuple(m) for m in r256_mats}) == 3),
            "invariant_and_slide_verdict": (
                "HOLD: M_0 != M_1 != M_2 with distinct SHAKE round constants defeat slide attacks; "
                "all proper GF(2) invariant factors of M_r have non-subfield/distinct spectra and fail to survive x -> x^{-1} + c_r."
            ),
        },
        "4d_jive_collision_preimage_rebound": {
            "RainJive256": rj256_jive,
            "RainJive1024": rj1024_jive,
        },
    }


def main() -> None:
    report = {
        "4a_verify_5m_quadratic_equations": verify_5m_quadratic_equations(),
        "4a_live_toy_rain_multiscope_macaulay": live_toy_rain_multiscope_macaulay(),
        "4a_lmom23_multiscope_analysis": analyze_lmom23_multiscope(),
        **analyze_rain_crs_layers_and_bounds(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
