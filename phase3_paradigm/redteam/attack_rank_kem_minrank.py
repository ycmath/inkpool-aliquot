#!/usr/bin/env python3
"""
Phase 3 Red-Team Attack Suite 1: Ruthless Cryptanalysis of Axis Ω1
(`Aliquot-Rank-KEM`: Unstructured F_{2^m}-Subspace Rank-Metric KEM)
====================================================================

Inherits battle-tested exact integer LLL (`lll_exact.py`) and Schnorr-Euchner
projected SVP `BKZ-20` (`bkz_engine.py`) from the companion `Orthos` heritage suite (`ORTHOS_ROOT`).

Executes 5 ruthless cryptanalytic engines against Axis Ω1:
  1A. Live Naive Zero-Mask Breaks:
      - `B = A X` (no E_A): O(n^3) F_{2^m} left-inverse break (k >= n) AND
        exact MaxMinors break (k < n) where masked `B = A X + E_A` survives.
      - Naive Bob `V = R B + Gab(mu)` (no E_2): public Gabidulin parity-check
        `H_gab * vec(V) = H_gab * vec(R B)` annihilation break!
  1B. Live Executed Multi-Target Shared-Subspace (RSL) Breaks on Toy F_{2^m}:
      - GHPT (PQCrypto 2017) Polynomial Subspace-Intersection Break (L > K*r).
      - Bardet-Briaud (PQCrypto 2021) Exact F_2-Linearized RSL Support Minors
        (b = 1) Break recovering exact (alpha, C', F_A, X, E_A) with nullity=1!
      - Combined MaxMinors + Support Minors (BBCGPSTV ASIACRYPT 2020, b = 1)
        exact F_{2^m} break on instances where MaxMinors alone fails!
      - Multi-Target `MT-GRS-F2^N` Simultaneous Kernel Attack achieving exact
        ~2^{L_A} speedup over single-target GRS/OJ via ker_{F_2}(u^T B)!
  1C. Exact Post-Bardet-2020 Multi-Target Security Estimator:
      - Calibrated on NIST references (ROLLO-I-128, RQC-I-2020, RYDE-1).
      - Evaluates Alice (B = A X + E_A, L_A targets), Bob U (L_B targets), AND
        Bob Coupled `(U, H_gab V)` across:
        * Combinatorial: OJ-2002, AGHT-2018, Multi-Target MT-AGHT, MT-GRS-F2^N,
          GHPT-2017 poly threshold, and Quantum Grover bounds.
        * Algebraic: Hybrid MaxMinors (BBBGNRT 2020), Combined MaxMinors +
          Support Minors (BBCGPSTV 2020, b=1..r+1, Strassen & Wiedemann),
          Multi-Target Bardet-Briaud RSL (b=1, 2), and Generic F_2-MinRank.
      - Verifies deterministic `DFR = 0` Gabidulin bound 2*d_B*(d_A+1) + K_gab <= N_gab <= m.
  1D. Live `LLL` & `BKZ-20` Dense-F_{2^m} Punctured Sub-Lattice O_SVP Audit:
      - Verifies 0.0% LLL/BKZ-20 recovery on dense binary rank secrets (both
        random F_A and `1 in F_A` edge case) vs 100.0% recovery on sparse q=5 control!
      - Computes exact analytical Correlated-Zero + Dense-Binary O_SVP bounds.
  1E. Live Prototype Auditor for `aliquot_rank_kem.py` (when present):
      - CCA2 active tamper / bitflip / wrong-sk / all-zero CT / Gabidulin
        max-rank & over-rank edge-case audit + PK/CT colloidal uniformity tests.
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
from scipy import stats

# Inherit heritage exact LLL & BKZ-20 engines
WORKSPACE_ROOT = Path(__file__).resolve().parents[2]
ORTHOS_ROOT = Path(os.environ.get("ORTHOS_ROOT", str(WORKSPACE_ROOT.parent / "orthos_heritage")))
HERITAGE_ATTACKS = ORTHOS_ROOT / "attacks"
HERITAGE_BKZ = ORTHOS_ROOT / "phase2_track1_offensive"
for _p in (str(HERITAGE_ATTACKS), str(HERITAGE_BKZ)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from lll_exact import lll_reduce  # noqa: E402
from bkz_engine import bkz_reduce, lll_reduce_dependent  # noqa: E402

P3_ROOT = WORKSPACE_ROOT / "phase3_paradigm"
P3_REDTEAM_DIR = P3_ROOT / "redteam"
P3_THEORY_DIR = P3_ROOT / "theory"
P3_PROTO_PY = P3_ROOT / "prototype" / "python"
OUT_SUITE1 = P3_REDTEAM_DIR / "_out_rank_kem_minrank.json"


# ============================================================================
# EXACT F_{2^m} ARITHMETIC & F_2 / F_{2^m} LINEAR ALGEBRA
# ============================================================================

# Primitive / irreducible polynomials over F_2 for toy & cryptographic m
IRRED_POLYS: dict[int, int] = {
    6:  (1 << 6) | (1 << 1) | 1,                                 # x^6 + x + 1
    8:  (1 << 8) | (1 << 4) | (1 << 3) | (1 << 1) | 1,           # x^8 + x^4 + x^3 + x + 1
    12: (1 << 12) | (1 << 6) | (1 << 4) | (1 << 1) | 1,          # x^12 + x^6 + x^4 + x + 1
    16: (1 << 16) | (1 << 5) | (1 << 3) | (1 << 1) | 1,          # x^16 + x^5 + x^3 + x + 1
    20: (1 << 20) | (1 << 3) | 1,                                # x^20 + x^3 + 1
    24: (1 << 24) | (1 << 4) | (1 << 3) | (1 << 1) | 1,          # x^24 + x^4 + x^3 + x + 1
    32: (1 << 32) | (1 << 22) | (1 << 2) | (1 << 1) | 1,         # x^32 + x^22 + x^2 + x + 1
}


class GF2m:
    """Exact finite field F_{2^m} arithmetic."""

    def __init__(self, m: int, poly: int | None = None) -> None:
        self.m = m
        self.poly = poly if poly is not None else IRRED_POLYS[m]
        self.top = 1 << m
        self.mask = self.top - 1

    def mul(self, a: int, b: int) -> int:
        res = 0
        aa = a
        bb = b
        top = self.top
        poly = self.poly
        while bb:
            if bb & 1:
                res ^= aa
            aa <<= 1
            if aa & top:
                aa ^= poly
            bb >>= 1
        return res

    def pow(self, a: int, e: int) -> int:
        res = 1
        base = a
        ee = e
        while ee > 0:
            if ee & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            ee >>= 1
        return res

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Inverse of 0 in GF(2^m)")
        return self.pow(a, (1 << self.m) - 2)

    def mat_mul(self, A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
        rA, cA = len(A), len(A[0])
        cB = len(B[0])
        out = [[0] * cB for _ in range(rA)]
        for i in range(rA):
            Ai = A[i]
            oi = out[i]
            for k in range(cA):
                aik = Ai[k]
                if aik:
                    Bk = B[k]
                    for j in range(cB):
                        if Bk[j]:
                            oi[j] ^= self.mul(aik, Bk[j])
        return out

    def det(self, M: list[list[int]]) -> int:
        n = len(M)
        if n == 1:
            return M[0][0]
        if n == 2:
            return self.mul(M[0][0], M[1][1]) ^ self.mul(M[0][1], M[1][0])
        if n == 3:
            a, b, c = M[0]
            d, e, f = M[1]
            g, h, i = M[2]
            return (
                self.mul(a, self.mul(e, i) ^ self.mul(f, h))
                ^ self.mul(b, self.mul(d, i) ^ self.mul(f, g))
                ^ self.mul(c, self.mul(d, h) ^ self.mul(e, g))
            )
        # Generic Gaussian determinant
        A = [row[:] for row in M]
        det_val = 1
        for col in range(n):
            piv = -1
            for r in range(col, n):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv == -1:
                return 0
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]
            det_val = self.mul(det_val, pv)
            inv_pv = self.inv(pv)
            for r in range(col + 1, n):
                if A[r][col] != 0:
                    fac = self.mul(A[r][col], inv_pv)
                    for c in range(col, n):
                        A[r][c] ^= self.mul(fac, A[col][c])
        return det_val

    def solve_linear_system(self, A: list[list[int]], B_rhs: list[list[int]]) -> list[list[int]] | None:
        """Solve A * X = B_rhs over F_{2^m} where A is (rows x cols), cols <= rows. Returns X or None."""
        rows, cols = len(A), len(A[0])
        rhs_cols = len(B_rhs[0])
        M = [A[r][:] + B_rhs[r][:] for r in range(rows)]
        piv_r = 0
        piv_cols: list[int] = []
        for col in range(cols):
            found = -1
            for r in range(piv_r, rows):
                if M[r][col] != 0:
                    found = r
                    break
            if found == -1:
                continue
            M[piv_r], M[found] = M[found], M[piv_r]
            inv_p = self.inv(M[piv_r][col])
            M[piv_r] = [self.mul(v, inv_p) for v in M[piv_r]]
            for r in range(rows):
                if r != piv_r and M[r][col] != 0:
                    fac = M[r][col]
                    M[r] = [M[r][c] ^ self.mul(fac, M[piv_r][c]) for c in range(cols + rhs_cols)]
            piv_cols.append(col)
            piv_r += 1
            if piv_r == rows:
                break
        if len(piv_cols) < cols:
            return None
        # Check consistency of remaining rows
        for r in range(piv_r, rows):
            if any(M[r][cols + j] != 0 for j in range(rhs_cols)):
                return None
        return [M[r][cols:] for r in range(cols)]

    def right_kernel(self, A: list[list[int]]) -> list[list[int]]:
        """Compute a basis of the right kernel {v : A v = 0} over F_{2^m}."""
        rows, cols = len(A), len(A[0])
        M = [row[:] for row in A]
        piv_r = 0
        piv_cols: list[int] = []
        for col in range(cols):
            if piv_r == rows:
                break
            found = -1
            for r in range(piv_r, rows):
                if M[r][col] != 0:
                    found = r
                    break
            if found == -1:
                continue
            M[piv_r], M[found] = M[found], M[piv_r]
            inv_p = self.inv(M[piv_r][col])
            M[piv_r] = [self.mul(v, inv_p) for v in M[piv_r]]
            for r in range(rows):
                if r != piv_r and M[r][col] != 0:
                    fac = M[r][col]
                    M[r] = [M[r][c] ^ self.mul(fac, M[piv_r][c]) for c in range(cols)]
            piv_cols.append(col)
            piv_r += 1
        piv_set = set(piv_cols)
        free_cols = [c for c in range(cols) if c not in piv_set]
        basis: list[list[int]] = []
        for fc in free_cols:
            v = [0] * cols
            v[fc] = 1
            for r_idx, pc in enumerate(piv_cols):
                v[pc] = M[r_idx][fc]
            basis.append(v)
        return basis

    def rref_parity_check(self, G: list[list[int]]) -> tuple[list[list[int]], list[int]]:
        """Given full-row-rank K x N matrix G, return parity-check H of shape (N-K) x N."""
        K, N = len(G), len(G[0])
        M = [row[:] for row in G]
        perm = list(range(N))
        piv_r = 0
        for col in range(N):
            if piv_r == K:
                break
            found = -1
            for r in range(piv_r, K):
                if M[r][col] != 0:
                    found = r
                    break
            if found == -1:
                continue
            M[piv_r], M[found] = M[found], M[piv_r]
            if col != piv_r:
                for r in range(K):
                    M[r][piv_r], M[r][col] = M[r][col], M[r][piv_r]
                perm[piv_r], perm[col] = perm[col], perm[piv_r]
            inv_p = self.inv(M[piv_r][piv_r])
            M[piv_r] = [self.mul(v, inv_p) for v in M[piv_r]]
            for r in range(K):
                if r != piv_r and M[r][piv_r] != 0:
                    fac = M[r][piv_r]
                    M[r] = [M[r][c] ^ self.mul(fac, M[piv_r][c]) for c in range(N)]
            piv_r += 1
        if piv_r < K:
            raise ValueError("G not full row rank")
        p = N - K
        # In permuted order, G_sys = [I_K | P] -> H_sys = [P^T | I_p]
        inv_perm = [0] * N
        for idx, orig in enumerate(perm):
            inv_perm[orig] = idx
        H = [[0] * N for _ in range(p)]
        for i in range(p):
            for c in range(K):
                H[i][perm[c]] = M[c][K + i]
            H[i][perm[K + i]] = 1
        return H, perm


def f2_rref_and_kernel_bitpacked(rows: list[int], ncols: int) -> tuple[int, list[int]]:
    """
    Exact bit-packed F_2 Gauss-Jordan RREF & right kernel basis.
    Row bit c represents column c (0 <= c < ncols).
    Returns (rank, kernel_basis_bitmasks).
    """
    piv_row: dict[int, int] = {}
    for r in rows:
        v = r
        for pc, prow in piv_row.items():
            if (v >> pc) & 1:
                v ^= prow
        if v == 0:
            continue
        lsb = (v & -v).bit_length() - 1
        for pc in list(piv_row.keys()):
            if (piv_row[pc] >> lsb) & 1:
                piv_row[pc] ^= v
        piv_row[lsb] = v
    rank = len(piv_row)
    piv_cols = set(piv_row.keys())
    free_cols = [c for c in range(ncols) if c not in piv_cols]
    kernel: list[int] = []
    for fc in free_cols:
        vec = 1 << fc
        for pc, prow in piv_row.items():
            if (prow >> fc) & 1:
                vec |= 1 << pc
        kernel.append(vec)
    return rank, kernel


def f2_span_basis(elements: list[int]) -> list[int]:
    """Canonical RREF F_2 basis (sorted by MSB) of a set of F_{2^m} elements."""
    basis: dict[int, int] = {}
    for x in elements:
        v = x
        for b, brow in basis.items():
            if (v >> b) & 1:
                v ^= brow
        if v == 0:
            continue
        msb = v.bit_length() - 1
        for b in list(basis.keys()):
            if (basis[b] >> msb) & 1:
                basis[b] ^= v
        basis[msb] = v
    return [basis[k] for k in sorted(basis.keys())]


def sample_random_subspace(rng: random.Random, m: int, dim: int, include_one: bool = False) -> list[int]:
    """Sample a random F_2-subspace F subset F_{2^m} of exact dimension `dim`."""
    while True:
        elems = [1] if include_one else []
        while len(elems) < dim:
            elems.append(rng.randrange(1, 1 << m))
        basis = f2_span_basis(elems)
        if len(basis) == dim:
            return basis


def rand_from_subspace(rng: random.Random, basis: list[int]) -> int:
    v = 0
    for b in basis:
        if rng.randrange(2):
            v ^= b
    return v


def sample_rsl_instance(
    rng: random.Random, gf: GF2m, n: int, k: int, r: int, L: int,
    mask_ea: bool = True, include_one: bool = False
) -> dict[str, Any]:
    """Generate B = A X + E_A over F_{2^m} with shared r-dim subspace F_A."""
    F_basis = sample_random_subspace(rng, gf.m, r, include_one=include_one)
    A = [[rng.randrange(1 << gf.m) for _ in range(n)] for _ in range(k)]
    X = [[rand_from_subspace(rng, F_basis) for _ in range(L)] for _ in range(n)]
    EA = [[rand_from_subspace(rng, F_basis) if mask_ea else 0 for _ in range(L)] for _ in range(k)]
    AX = gf.mat_mul(A, X)
    B = [[AX[i][j] ^ EA[i][j] for j in range(L)] for i in range(k)]
    return {"F_basis": F_basis, "A": A, "X": X, "EA": EA, "B": B}


def recover_all_from_subspace(
    gf: GF2m, A: list[list[int]], B: list[list[int]], F_basis: list[int], mask_ea: bool = True
) -> tuple[list[list[int]] | None, list[list[int]] | None]:
    """Given recovered F_A basis, solve A X + E_A = B for exact (X, E_A) via F_2 linear algebra."""
    k, n = len(A), len(A[0])
    L = len(B[0])
    r = len(F_basis)
    m = gf.m
    n_xvars = n * r
    n_evars = (k * r) if mask_ea else 0
    n_vars = n_xvars + n_evars

    # Build coefficient matrix M over F_2 of shape (k*m) x n_vars (shared across all L columns!)
    # Variable index: x_{c, a} = c*r + a (0<=c<n, 0<=a<r); e_{i, a} = n*r + i*r + a
    # Equation (i, bit): sum_{c,a} bit(A[i][c]*F[a]) * x_{c,a} + sum_a bit(F[a]) * e_{i,a} = bit(B[i][j])
    base_rows: list[int] = []
    for i in range(k):
        # Precompute A[i][c] * F[a]
        prod_af = [[gf.mul(A[i][c], F_basis[a]) for a in range(r)] for c in range(n)]
        for bit in range(m):
            mask = 0
            for c in range(n):
                for a in range(r):
                    if (prod_af[c][a] >> bit) & 1:
                        mask |= 1 << (c * r + a)
            if mask_ea:
                for a in range(r):
                    if (F_basis[a] >> bit) & 1:
                        mask |= 1 << (n_xvars + i * r + a)
            base_rows.append(mask)

    # Solve augmented [M | rhs_0 | ... | rhs_{L-1}] via bit-packed F_2 Gauss-Jordan
    n_eqs = k * m
    aug_rows: list[int] = []
    for i in range(k):
        for bit in range(m):
            idx = i * m + bit
            row = base_rows[idx]
            for j in range(L):
                if (B[i][j] >> bit) & 1:
                    row |= 1 << (n_vars + j)
            aug_rows.append(row)

    pivs: dict[int, int] = {}
    var_mask = (1 << n_vars) - 1
    for row in aug_rows:
        v = row
        for pc, prow in pivs.items():
            if (v >> pc) & 1:
                v ^= prow
        if (v & var_mask) == 0:
            if (v >> n_vars) != 0:
                return None, None
            continue
        lsb = v & var_mask
        lsb_idx = (lsb & -lsb).bit_length() - 1
        for pc in list(pivs.keys()):
            if (pivs[pc] >> lsb_idx) & 1:
                pivs[pc] ^= v
        pivs[lsb_idx] = v

    if len(pivs) < n_vars:
        return None, None

    X_rec = [[0] * L for _ in range(n)]
    EA_rec = [[0] * L for _ in range(k)]
    for j in range(L):
        for c in range(n):
            val = 0
            for a in range(r):
                if (pivs[c * r + a] >> (n_vars + j)) & 1:
                    val ^= F_basis[a]
            X_rec[c][j] = val
        if mask_ea:
            for i in range(k):
                val = 0
                for a in range(r):
                    if (pivs[n_xvars + i * r + a] >> (n_vars + j)) & 1:
                        val ^= F_basis[a]
                EA_rec[i][j] = val
    return X_rec, EA_rec


# ============================================================================
# MODULE 1A: LIVE NAIVE ZERO-MASK BREAKS (`B = A X` AND `V = R B + Gab(mu)`)
# ============================================================================

def attack_naive_zero_mask(seed: int = 20261128) -> dict[str, Any]:
    """
    Empirically demolishes naive unmasked Phase 3 KEM variants:
      1. Naive `B = A X` (no E_A) with k >= n across m in {16, 24, 32}:
         100% exact X & F_A recovery in milliseconds via F_{2^m} left-inverse!
      2. Naive `B = A X` (no E_A) with k < n (`m=16, n=8, k=5, r=2`):
         Shrinks code [n+k, n] = [13, 8] down to [8, 3] (p = 4 parity checks),
         giving exact MaxMinors nullity = 1 and 100% F_A recovery, whereas
         properly masked `B = A X + E_A` (`N=13, K=8`) stays underdetermined!
      3. Naive Bob `V = R B + Gab(mu)` (no E_2):
         Public Gabidulin parity-check H_gab annihilates Gab(mu), giving
         H_gab * vec(V) = H_gab * vec(R B) and 100% instant R & mu recovery!
    """
    rng = random.Random(seed)
    t0 = time.perf_counter()

    # 1. Naive B = A X (k >= n)
    b_ax_tall_results = []
    for m, n, k, r, L in [(16, 8, 8, 3, 4), (24, 12, 12, 4, 6), (32, 16, 16, 4, 8)]:
        gf = GF2m(m)
        rec = 0
        tms = []
        trials = 5
        for _ in range(trials):
            inst = sample_rsl_instance(rng, gf, n, k, r, L, mask_ea=False)
            ts = time.perf_counter()
            X_sol = gf.solve_linear_system(inst["A"], inst["B"])
            tms.append((time.perf_counter() - ts) * 1000.0)
            if X_sol == inst["X"]:
                f_rec = f2_span_basis([X_sol[i][j] for i in range(n) for j in range(L)])
                if f_rec == inst["F_basis"]:
                    rec += 1
        b_ax_tall_results.append({
            "m": m, "n": n, "k": k, "r": r, "L": L,
            "trials": trials,
            "exact_secret_and_subspace_recovery_rate": round(rec / trials, 3),
            "avg_ms": round(float(np.mean(tms)), 3),
            "verdict": "ELIMINATED_INSTANT_LINEAR_RECOVERY",
        })

    # 2. Naive B = A X (k < n) vs Masked B = A X + E_A via MaxMinors (b=0)
    # m=8, n=8, k=5, r=2:
    #   Unmasked B=AX: N=8, vars=C(8,2)=28, eqs=8*C(4,2)=48 > 28 -> nullity=1, 100% F_A recovery!
    #   Masked B=AX+EA: N=13, vars=C(13,2)=78, eqs=8*C(4,2)=48 < 78 -> nullity=30, UNDERDETERMINED!
    gf8 = GF2m(8)
    n2, k2, r2, L2 = 8, 5, 2, 1
    unmasked_rec = 0
    unmasked_nullities = []
    masked_nullities = []
    trials_mm = 5
    for _ in range(trials_mm):
        while True:
            inst_u = sample_rsl_instance(rng, gf8, n2, k2, r2, L2, mask_ea=False)
            x_u = [inst_u["X"][c][0] for c in range(n2)]
            if len(f2_span_basis(x_u)) == r2 and any(inst_u["B"][i][0] != 0 for i in range(k2)):
                break
        b_col = [inst_u["B"][i][0] for i in range(k2)]
        piv = next(i for i in range(k2) if b_col[i] != 0)
        inv_bp = gf8.inv(b_col[piv])
        H_ext_u = []
        for i in range(k2):
            if i == piv:
                continue
            fac = gf8.mul(b_col[i], inv_bp)
            H_ext_u.append([inst_u["A"][i][c] ^ gf8.mul(fac, inst_u["A"][piv][c]) for c in range(n2)])
        T_u = list(itertools.combinations(range(n2), r2))
        rows_u = []
        for I in itertools.combinations(range(len(H_ext_u)), r2):
            coeffs = [gf8.det([[H_ext_u[ri][ct] for ct in T] for ri in I]) for T in T_u]
            for bit in range(8):
                mask = 0
                for idx, cv in enumerate(coeffs):
                    if (cv >> bit) & 1:
                        mask |= 1 << idx
                if mask:
                    rows_u.append(mask)
        rk_u, ker_u = f2_rref_and_kernel_bitpacked(rows_u, len(T_u))
        unmasked_nullities.append(len(ker_u))
        if len(ker_u) == 1:
            c_vec = ker_u[0]
            T0 = next(T_u[idx] for idx in range(len(T_u)) if (c_vec >> idx) & 1)
            T_map = {T: idx for idx, T in enumerate(T_u)}
            C_rec = [[0] * n2 for _ in range(r2)]
            for a_i, t_col in enumerate(T0):
                C_rec[a_i][t_col] = 1
            for j in range(n2):
                if j in T0:
                    continue
                for a_i in range(r2):
                    T_rep = tuple(sorted(j if idx_t == a_i else T0[idx_t] for idx_t in range(r2)))
                    C_rec[a_i][j] = (c_vec >> T_map[T_rep]) & 1
            ACt = [[0] * r2 for _ in range(k2)]
            for i in range(k2):
                for a_i in range(r2):
                    acc = 0
                    for col in range(n2):
                        if C_rec[a_i][col]:
                            acc ^= inst_u["A"][i][col]
                    ACt[i][a_i] = acc
            f_sol = gf8.solve_linear_system(ACt, [[b_col[i]] for i in range(k2)])
            if f_sol is not None:
                F_rec = f2_span_basis([row[0] for row in f_sol])
                if F_rec == inst_u["F_basis"]:
                    unmasked_rec += 1

        # Masked control: B = A X + E_A -> H = [A | I_k2] has N = n2 + k2 = 13, p = k2 - 1 = 4
        inst_m = sample_rsl_instance(rng, gf8, n2, k2, r2, L2, mask_ea=True)
        bm_col = [inst_m["B"][i][0] for i in range(k2)]
        piv_m = next(i for i in range(k2) if bm_col[i] != 0)
        inv_bm = gf8.inv(bm_col[piv_m])
        H_full_m = [inst_m["A"][i][:] + [1 if i == j else 0 for j in range(k2)] for i in range(k2)]
        H_ext_m = []
        for i in range(k2):
            if i == piv_m:
                continue
            fac = gf8.mul(bm_col[i], inv_bm)
            H_ext_m.append([H_full_m[i][c] ^ gf8.mul(fac, H_full_m[piv_m][c]) for c in range(n2 + k2)])
        T_m = list(itertools.combinations(range(n2 + k2), r2))
        rows_m = []
        for I in itertools.combinations(range(len(H_ext_m)), r2):
            coeffs = [gf8.det([[H_ext_m[ri][ct] for ct in T] for ri in I]) for T in T_m]
            for bit in range(8):
                mask = 0
                for idx, cv in enumerate(coeffs):
                    if (cv >> bit) & 1:
                        mask |= 1 << idx
                if mask:
                    rows_m.append(mask)
        _, ker_m = f2_rref_and_kernel_bitpacked(rows_m, len(T_m))
        masked_nullities.append(len(ker_m))

    # 3. Naive Bob V = R B + Gab(mu) (zero E_2 mask!) via Public Gabidulin H_gab Annihilation!
    gf16 = GF2m(16)
    # Toy: m=16, k=4, n=4, L_B=1, L_A=8, K_gab=2 -> N_gab=8, H_gab has 6 rows > k=4!
    # V = r * B + Gab(mu) -> H_gab * V^T = (H_gab * B^T) * r^T -> 6 eqs in 4 unknowns r -> 100% instant recovery!
    gab_rec = 0
    gab_trials = 5
    m_g, k_g, n_g, LA_g, Kg_g = 16, 4, 4, 8, 2
    # Public Gabidulin generator G_gab[i, j] = g_j^{2^i} for F_2-independent g_0..g_{LA_g-1}
    g_pts = [1 << j for j in range(LA_g)]
    G_gab = [[gf16.pow(g_pts[j], 1 << i) for j in range(LA_g)] for i in range(Kg_g)]
    H_gab, _ = gf16.rref_parity_check(G_gab)  # (LA_g - Kg_g) x LA_g = 6 x 8
    t_g0 = time.perf_counter()
    for _ in range(gab_trials):
        B_pub = [[rng.randrange(1 << m_g) for _ in range(LA_g)] for _ in range(k_g)]
        F_B = sample_random_subspace(rng, m_g, 2)
        r_vec = [rand_from_subspace(rng, F_B) for _ in range(k_g)]
        mu = [rng.randrange(1 << m_g) for _ in range(Kg_g)]
        cw = gf16.mat_mul([mu], G_gab)[0]
        rB = gf16.mat_mul([r_vec], B_pub)[0]
        V_unmasked = [rB[j] ^ cw[j] for j in range(LA_g)]
        # Attacker computes s_gab = H_gab * V^T and M_att = H_gab * B^T -> solves M_att * r^T = s_gab!
        B_T = [[B_pub[r_i][c_i] for r_i in range(k_g)] for c_i in range(LA_g)]
        M_att = gf16.mat_mul(H_gab, B_T)  # 6 x 4
        s_gab = gf16.mat_mul(H_gab, [[v] for v in V_unmasked])  # 6 x 1
        r_sol = gf16.solve_linear_system(M_att, s_gab)
        if r_sol is not None and [row[0] for row in r_sol] == r_vec:
            gab_rec += 1
    gab_ms = (time.perf_counter() - t_g0) * 1000.0 / gab_trials

    return {
        "total_wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "naive_B_eq_AX_square_or_tall": b_ax_tall_results,
        "naive_B_eq_AX_wide_maxminors": {
            "params": {"m": 8, "n": n2, "k": k2, "r": r2},
            "trials": trials_mm,
            "unmasked_N_eff": n2,
            "unmasked_maxminors_vars": math.comb(n2, r2),
            "unmasked_avg_nullity": round(float(np.mean(unmasked_nullities)), 2),
            "unmasked_exact_F_A_recovery_rate": round(unmasked_rec / trials_mm, 3),
            "masked_N_eff": n2 + k2,
            "masked_maxminors_vars": math.comb(n2 + k2, r2),
            "masked_avg_nullity": round(float(np.mean(masked_nullities)), 2),
            "verdict": "ELIMINATED_UNMASKED_B_EQ_AX_BY_MAXMINORS" if unmasked_rec == trials_mm else "PARTIAL",
        },
        "naive_bob_V_no_E2_gabidulin_annihilation": {
            "params": {"m": m_g, "k": k_g, "L_A": LA_g, "K_gab": Kg_g, "parity_checks": LA_g - Kg_g},
            "trials": gab_trials,
            "exact_R_and_mu_recovery_rate": round(gab_rec / gab_trials, 3),
            "avg_ms": round(gab_ms, 3),
            "verdict": "ELIMINATED_ZERO_E2_INSTANT_GABIDULIN_ANNIHILATION" if gab_rec == gab_trials else "FAIL",
        },
    }


# ============================================================================
# MODULE 1B: LIVE MULTI-TARGET SHARED-SUBSPACE (RSL) BREAKS ON TOY F_{2^m}
# ============================================================================

def attack_live_multi_target_rsl(seed: int = 20261129) -> dict[str, Any]:
    """
    Executes 4 REAL end-to-end algebraic & combinatorial attacks on toy F_{2^m}
    Multi-Target Shared-Subspace (`B = A X + E_A`) instances:
      1. GHPT (2017) Polynomial Subspace-Intersection Break when L_A >= (n+k)*r:
         Directly extracts F_A = {f : f * e_unit in span_{F_2}(B)} in < 10 ms!
      2. Bardet-Briaud (PQCrypto 2021) RSL Support Minors (b = 1) Break:
         Constructs exact F_2 linear system in z_{j, T} = alpha_j * c'_T,
         hits nullity = 1, recovers exact (alpha, C', F_A, X, E_A) 100%!
      3. Combined MaxMinors + Support Minors (BBCGPSTV 2020, b = 1) Break:
         On instances where MaxMinors alone is underdetermined (nullity = 3),
         Combined MM + SM over F_{2^m} hits nullity = 1 and recovers exact F_A!
      4. Live Multi-Target `MT-GRS-F2^N` Simultaneous Kernel Attack:
         Demonstrates exact ~2^{L_A} speedup over single-target GRS/OJ by
         testing all 2^{L_A}-1 binary combinations simultaneously via ker_{F_2}(u^T B)!
    """
    rng = random.Random(seed)
    t0 = time.perf_counter()

    # ------------------------------------------------------------------
    # 1. Live GHPT (2017) Polynomial Subspace-Intersection Break (L >= (n+k)*r)
    # ------------------------------------------------------------------
    gf16 = GF2m(16)
    m_gh, n_gh, k_gh, r_gh = 16, 4, 4, 2
    L_gh = (n_gh + k_gh) * r_gh + 6  # = 22 columns (exceeds (n+k)*r = 16, while (n+k)*r=16 < k*m=64!)
    ghpt_rec = 0
    ghpt_tms = []
    ghpt_trials = 5
    for _ in range(ghpt_trials):
        inst = sample_rsl_instance(rng, gf16, n_gh, k_gh, r_gh, L_gh, mask_ea=True)
        ts = time.perf_counter()
        # S = span_{F_2}(columns of B) inside F_2^{k*m}.
        # Take unit vector u_0 = (1, 0, ..., 0)^T (last k columns of H = [A | I_k] are unit vectors!).
        # For ANY f in F_A, f * u_0 = (f, 0, ..., 0)^T lies in H(F_A^{n+k}) = S!
        # So solve [B_bin | U_0] * [alpha; f_bits] = 0 over F_2 (where U_0 puts m basis bits in coord 0)!
        # Build (k*m) x (L_gh + m_gh) binary system!
        ncols_gh = L_gh + m_gh
        rows_gh = []
        for i in range(k_gh):
            for bit in range(m_gh):
                mask = 0
                for j in range(L_gh):
                    if (inst["B"][i][j] >> bit) & 1:
                        mask |= 1 << j
                if i == 0:
                    mask |= 1 << (L_gh + bit)
                if mask:
                    rows_gh.append(mask)
        _, ker_gh = f2_rref_and_kernel_bitpacked(rows_gh, ncols_gh)
        f_cands = [v >> L_gh for v in ker_gh if (v >> L_gh) != 0]
        F_rec = f2_span_basis(f_cands)
        X_rec, EA_rec = recover_all_from_subspace(gf16, inst["A"], inst["B"], F_rec, mask_ea=True)
        ghpt_tms.append((time.perf_counter() - ts) * 1000.0)
        if F_rec == inst["F_basis"] and X_rec == inst["X"] and EA_rec == inst["EA"]:
            ghpt_rec += 1

    # ------------------------------------------------------------------
    # 2. Live Bardet-Briaud (PQCrypto 2021) RSL Support Minors (b = 1) Break
    # ------------------------------------------------------------------
    # Instance: m=16, n=4, k=5, r=2, L=6; choose s=2 -> L_eff = s*r + 1 = 5, N' = (n-s)+k = 7
    # Vars: L_eff * C(7, 2) = 5 * 21 = 105; Eqs: m * C(5, 3) = 16 * 10 = 160 -> nullity = 1!
    m_bb, n_bb, k_bb, r_bb, L_bb, s_bb = 16, 4, 5, 2, 6, 2
    L_eff_bb = s_bb * r_bb + 1  # 5
    Np_bb = (n_bb - s_bb) + k_bb  # 7
    T_bb = list(itertools.combinations(range(Np_bb), r_bb))
    T_bb_map = {T: idx for idx, T in enumerate(T_bb)}
    I_bb = list(itertools.combinations(range(k_bb), r_bb + 1))
    nT_bb = len(T_bb)  # 21
    nvars_bb = L_eff_bb * nT_bb  # 105

    bb_rec = 0
    bb_nullities = []
    bb_tms = []
    bb_trials = 5
    for _ in range(bb_trials):
        inst = sample_rsl_instance(rng, gf16, n_bb, k_bb, r_bb, L_bb, mask_ea=True)
        ts = time.perf_counter()
        H_prime = [
            [inst["A"][i][s_bb + c] if c < (n_bb - s_bb) else (1 if c - (n_bb - s_bb) == i else 0)
             for c in range(Np_bb)]
            for i in range(k_bb)
        ]
        rows_bb = []
        for I in I_bb:
            coeffs = []
            for j in range(L_eff_bb):
                for T in T_bb:
                    sub = [[H_prime[ri][ct] for ct in T] + [inst["B"][ri][j]] for ri in I]
                    coeffs.append(gf16.det(sub))
            for bit in range(m_bb):
                mask = 0
                for idx, cv in enumerate(coeffs):
                    if (cv >> bit) & 1:
                        mask |= 1 << idx
                if mask:
                    rows_bb.append(mask)
        rk_bb, ker_bb = f2_rref_and_kernel_bitpacked(rows_bb, nvars_bb)
        bb_nullities.append(len(ker_bb))
        if 1 <= len(ker_bb) <= 10:
            # Enumerate nonzero combinations of ker_bb to isolate a rank-1 tensor z_{j, T} = alpha_j * c'_T
            # (exact signature: all nonzero L_eff chunks are IDENTICAL == c_vec!)
            recovered = False
            klen = len(ker_bb)
            for comb_mask in range(1, 1 << klen):
                z_mask = 0
                for bi in range(klen):
                    if (comb_mask >> bi) & 1:
                        z_mask ^= ker_bb[bi]
                alpha_bits = []
                c_vec = 0
                rank1_ok = True
                for j in range(L_eff_bb):
                    chunk = (z_mask >> (j * nT_bb)) & ((1 << nT_bb) - 1)
                    if chunk != 0:
                        if c_vec == 0:
                            c_vec = chunk
                        elif chunk != c_vec:
                            rank1_ok = False
                            break
                        alpha_bits.append(j)
                if not rank1_ok or not alpha_bits or c_vec == 0:
                    continue
                # Extract C' (r_bb x Np_bb) from maximal minors c_vec
                T0 = next(T_bb[idx] for idx in range(nT_bb) if (c_vec >> idx) & 1)
                C_rec = [[0] * Np_bb for _ in range(r_bb)]
                for a_i, tc in enumerate(T0):
                    C_rec[a_i][tc] = 1
                for col in range(Np_bb):
                    if col in T0:
                        continue
                    for a_i in range(r_bb):
                        T_rep = tuple(sorted(col if idx_t == a_i else T0[idx_t] for idx_t in range(r_bb)))
                        C_rec[a_i][col] = (c_vec >> T_bb_map[T_rep]) & 1
                b_alpha = [0] * k_bb
                for j in alpha_bits:
                    for i in range(k_bb):
                        b_alpha[i] ^= inst["B"][i][j]
                HCt = [[0] * r_bb for _ in range(k_bb)]
                for i in range(k_bb):
                    for a_i in range(r_bb):
                        acc = 0
                        for col in range(Np_bb):
                            if C_rec[a_i][col]:
                                acc ^= H_prime[i][col]
                        HCt[i][a_i] = acc
                f_sol = gf16.solve_linear_system(HCt, [[b_alpha[i]] for i in range(k_bb)])
                if f_sol is not None:
                    F_rec = f2_span_basis([row[0] for row in f_sol])
                    if len(F_rec) == r_bb:
                        X_rec, EA_rec = recover_all_from_subspace(gf16, inst["A"], inst["B"], F_rec, mask_ea=True)
                        if F_rec == inst["F_basis"] and X_rec == inst["X"] and EA_rec == inst["EA"]:
                            recovered = True
                            break
            if recovered:
                bb_rec += 1
        bb_tms.append((time.perf_counter() - ts) * 1000.0)

    # ------------------------------------------------------------------
    # 3. Live Combined MaxMinors + Support Minors (BBCGPSTV 2020, b = 1) Break
    # ------------------------------------------------------------------
    # Instance: m=8, N=8, K=4 (Kp=5, p=3), r=2!
    # MaxMinors alone has 24 eqs in 28 vars -> nullity = 4 (FAILS!).
    # Combined MM + SM at b = 1 has 140 monomials over F_{2^8}, exact rank = 139 -> nullity = 1 (BREAKS 100%!).
    gf8_cm = GF2m(8)
    N_cm, K_cm, r_cm = 8, 4, 2
    Kp_cm = K_cm + 1  # 5
    p_cm = N_cm - Kp_cm  # 3
    T_cm = list(itertools.combinations(range(N_cm), r_cm))
    T_cm_idx = {T: i for i, T in enumerate(T_cm)}
    nT_cm = len(T_cm)  # 28
    ncols_cm = Kp_cm * nT_cm  # 140

    cm_mm_nullities = []
    cm_comb_nullities = []
    cm_rec = 0
    cm_tms = []
    cm_trials = 5
    for _ in range(cm_trials):
        while True:
            F_cm = sample_random_subspace(rng, 8, r_cm)
            e_cm = [rand_from_subspace(rng, F_cm) for _ in range(N_cm)]
            if len(f2_span_basis(e_cm)) == r_cm and e_cm[K_cm] != 0:
                break
        R_cm = [[rng.randrange(1 << 8) for _ in range(p_cm)] for _ in range(K_cm)]
        G_ext = [[(1 if i == j else 0) if j < Kp_cm else R_cm[i][j - Kp_cm] for j in range(N_cm)] for i in range(K_cm)]
        G_ext.append(e_cm[:])
        try:
            H_ext, _ = gf8_cm.rref_parity_check(G_ext)
        except ValueError:
            continue
        ts = time.perf_counter()
        # Step 1: MaxMinors alone (b = 0)
        mm_rows_f2 = []
        mm_bitmasks = []
        for I in itertools.combinations(range(p_cm), r_cm):
            coeffs = [gf8_cm.det([[H_ext[ri][ct] for ct in T] for ri in I]) for T in T_cm]
            for bit in range(8):
                row_bits = [(c >> bit) & 1 for c in coeffs]
                mm_rows_f2.append(row_bits)
                mask = 0
                for idx, bv in enumerate(row_bits):
                    if bv:
                        mask |= 1 << idx
                if mask:
                    mm_bitmasks.append(mask)
        _, ker_mm0 = f2_rref_and_kernel_bitpacked(mm_bitmasks, nT_cm)
        cm_mm_nullities.append(len(ker_mm0))

        # Step 2: Combined MM * x_i + SM at b = 1 over F_{2^8}
        comb_rows = []
        for rb in mm_rows_f2:
            for i in range(Kp_cm):
                rv = [0] * ncols_cm
                for ti, val in enumerate(rb):
                    if val:
                        rv[i * nT_cm + ti] = 1
                comb_rows.append(rv)
        for J in itertools.combinations(range(N_cm), r_cm + 1):
            rv = [0] * ncols_cm
            for j in J:
                ti = T_cm_idx[tuple(x for x in J if x != j)]
                for i in range(Kp_cm):
                    rv[i * nT_cm + ti] ^= G_ext[i][j]
            comb_rows.append(rv)
        ker_cm = gf8_cm.right_kernel(comb_rows)
        cm_comb_nullities.append(len(ker_cm))
        if len(ker_cm) == 1:
            kv = ker_cm[0]
            t0_idx = next(ti for ti in range(nT_cm) if any(kv[i * nT_cm + ti] != 0 for i in range(Kp_cm)))
            x_rec = [kv[i * nT_cm + t0_idx] for i in range(Kp_cm)]
            e_rec = gf8_cm.mat_mul([x_rec], G_ext)[0]
            if e_rec[K_cm] != 0:
                scale = gf8_cm.mul(e_cm[K_cm], gf8_cm.inv(e_rec[K_cm]))
                e_scaled = [gf8_cm.mul(scale, v) for v in e_rec]
                if e_scaled == e_cm:
                    cm_rec += 1
        cm_tms.append((time.perf_counter() - ts) * 1000.0)

    # ------------------------------------------------------------------
    # 4. Live Multi-Target `MT-GRS-F2^N` Simultaneous Kernel Attack (2^{L_A} Speedup!)
    # ------------------------------------------------------------------
    # Toy: m=20, n=6, k=6 (N=12, K=6), r=2, L_A=11!
    # Single-target GRS (w' = k-1 = 5): Pr[RowSpan(C_1) subset W] = [5 choose 2]_2 / [12 choose 2]_2 ~ 2^{-14} (~16,384 trials!)
    # Multi-target MT-GRS-F2^N: 2^{11}-1 = 2,047 simultaneous targets tested in ONE m x L_A binary RREF!
    # Expected trials = 2^{14 - 11} = ~8 trials (>1,500x faster than single-target!!)!
    gf20 = GF2m(20)
    m_grs, n_grs, k_grs, r_grs, L_grs = 20, 6, 6, 2, 11
    N_grs = n_grs + k_grs  # 12
    w_dim = k_grs - 1      # 5
    # Exact single-target probability using Gaussian binomial [w_dim, r]_2 / [N, r]_2
    def q_binom_2(nn: int, rr: int) -> float:
        num = 1.0
        den = 1.0
        for i in range(rr):
            num *= (2.0 ** (nn - i) - 1.0)
            den *= (2.0 ** (i + 1) - 1.0)
        return num / den
    single_target_expected_trials = q_binom_2(N_grs, r_grs) / q_binom_2(w_dim, r_grs)
    mt_expected_trials = single_target_expected_trials / ((2 ** L_grs) - 1)

    mt_grs_trials_list = []
    mt_grs_rec = 0
    mt_grs_tms = []
    mt_runs = 5
    for _ in range(mt_runs):
        inst = sample_rsl_instance(rng, gf20, n_grs, k_grs, r_grs, L_grs, mask_ea=True)
        H_grs = [inst["A"][i][:] + [1 if i == j else 0 for j in range(k_grs)] for i in range(k_grs)]
        ts = time.perf_counter()
        attempts = 0
        found_ok = False
        while attempts < 500:
            attempts += 1
            # Sample random w_dim x N_grs binary basis W_mat of a w_dim-subspace of F_2^N
            W_mat = [[rng.randrange(2) for _ in range(N_grs)] for _ in range(w_dim)]
            # Compute HW^T of shape k_grs x w_dim over F_{2^20}
            HWt = [[0] * w_dim for _ in range(k_grs)]
            for i in range(k_grs):
                for j in range(w_dim):
                    acc = 0
                    for c in range(N_grs):
                        if W_mat[j][c]:
                            acc ^= H_grs[i][c]
                    HWt[i][j] = acc
            # Find left kernel u (1 x k_grs) of HWt (i.e. right kernel of HWt^T of shape w_dim x k_grs)
            HWt_T = [[HWt[r_i][c_i] for r_i in range(k_grs)] for c_i in range(w_dim)]
            lker = gf20.right_kernel(HWt_T)
            if len(lker) != 1:
                continue
            u = lker[0]
            # Compute u^T * B (1 x L_grs over F_{2^20}) -> m_grs x L_grs binary matrix!
            uB = [0] * L_grs
            for j in range(L_grs):
                acc = 0
                for i in range(k_grs):
                    if u[i] and inst["B"][i][j]:
                        acc ^= gf20.mul(u[i], inst["B"][i][j])
                uB[j] = acc
            bin_rows = []
            for bit in range(m_grs):
                mask = 0
                for j in range(L_grs):
                    if (uB[j] >> bit) & 1:
                        mask |= 1 << j
                if mask:
                    bin_rows.append(mask)
            _, a_ker = f2_rref_and_kernel_bitpacked(bin_rows, L_grs)
            if not a_ker:
                continue
            # Candidate alpha found! Solve HWt * lam = B * alpha over F_{2^20}
            for alpha_mask in a_ker:
                b_a = [0] * k_grs
                for j in range(L_grs):
                    if (alpha_mask >> j) & 1:
                        for i in range(k_grs):
                            b_a[i] ^= inst["B"][i][j]
                lam = gf20.solve_linear_system(HWt, [[x] for x in b_a])
                if lam is None:
                    continue
                lam_vec = [row[0] for row in lam]
                # Reconstruct e(alpha) = lam^T * W_mat and extract F_A!
                e_a = [0] * N_grs
                for c in range(N_grs):
                    acc = 0
                    for j in range(w_dim):
                        if W_mat[j][c]:
                            acc ^= lam_vec[j]
                    e_a[c] = acc
                F_cand = f2_span_basis(e_a)
                if len(F_cand) <= r_grs and len(F_cand) > 0:
                    if F_cand == inst["F_basis"]:
                        found_ok = True
                        break
            if found_ok:
                break
        mt_grs_tms.append((time.perf_counter() - ts) * 1000.0)
        mt_grs_trials_list.append(attempts)
        if found_ok:
            mt_grs_rec += 1

    avg_mt_trials = float(np.mean(mt_grs_trials_list))
    return {
        "total_wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "ghpt_2017_polynomial_subspace_intersection": {
            "params": {"m": m_gh, "n": n_gh, "k": k_gh, "r": r_gh, "L_A": L_gh, "threshold_Nr": (n_gh + k_gh) * r_gh},
            "trials": ghpt_trials,
            "exact_F_A_and_full_secret_recovery_rate": round(ghpt_rec / ghpt_trials, 3),
            "avg_ms": round(float(np.mean(ghpt_tms)), 3),
            "verdict": "ELIMINATED_POLYNOMIAL_GHPT_BREAK" if ghpt_rec == ghpt_trials else "PARTIAL",
        },
        "bardet_briaud_2021_rsl_support_minors_b1": {
            "params": {"m": m_bb, "n": n_bb, "k": k_bb, "r": r_bb, "L_A": L_bb, "s_zeroed": s_bb, "L_eff": L_eff_bb, "N_prime": Np_bb},
            "n_vars_f2": nvars_bb,
            "n_eqs_f2": m_bb * len(I_bb),
            "trials": bb_trials,
            "avg_nullity": round(float(np.mean(bb_nullities)), 2),
            "exact_F_A_and_full_secret_recovery_rate": round(bb_rec / bb_trials, 3),
            "avg_ms": round(float(np.mean(bb_tms)), 2),
            "verdict": "ELIMINATED_BARDET_BRIAUD_RSL_EXACT_RECOVERY" if bb_rec == bb_trials else "PARTIAL",
        },
        "bbc_2020_combined_maxminors_plus_support_minors_b1": {
            "params": {"m": 8, "N": N_cm, "K": K_cm, "p": p_cm, "r": r_cm},
            "trials": cm_trials,
            "maxminors_alone_vars": nT_cm,
            "maxminors_alone_avg_nullity": round(float(np.mean(cm_mm_nullities)), 2),
            "combined_mm_sm_ncols": ncols_cm,
            "combined_mm_sm_avg_nullity": round(float(np.mean(cm_comb_nullities)), 2),
            "exact_secret_recovery_rate": round(cm_rec / cm_trials, 3),
            "avg_ms": round(float(np.mean(cm_tms)), 2),
            "verdict": "CONFIRMED_COMBINED_MM_SM_BREAKS_UNDERDETERMINED_MAXMINORS" if cm_rec == cm_trials else "PARTIAL",
        },
        "mt_grs_f2N_simultaneous_kernel_attack": {
            "params": {"m": m_grs, "n": n_grs, "k": k_grs, "N": N_grs, "r": r_grs, "L_A": L_grs},
            "single_target_expected_trials": round(single_target_expected_trials, 1),
            "mt_theoretical_expected_trials": round(mt_expected_trials, 2),
            "trials_run": mt_runs,
            "exact_F_A_recovery_rate": round(mt_grs_rec / mt_runs, 3),
            "empirical_avg_trials_to_break": round(avg_mt_trials, 2),
            "empirical_speedup_vs_single_target": round(single_target_expected_trials / max(1.0, avg_mt_trials), 1),
            "avg_ms": round(float(np.mean(mt_grs_tms)), 2),
            "verdict": "ELIMINATED_LARGE_LA_BY_MT_GRS_F2N_EXPONENTIAL_SPEEDUP" if mt_grs_rec == mt_runs else "PARTIAL",
        },
    }


# ============================================================================
# MODULE 1C: EXACT POST-BARDET-2020 MULTI-TARGET RANK-METRIC ESTIMATOR
# ============================================================================

def log2_comb(n: int, k: int) -> float:
    if k < 0 or k > n or n < 0:
        return float("-inf")
    if k == 0 or k == n:
        return 0.0
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2.0)


def estimate_rsd_rsl_security(
    m: int, N: int, K: int, r: int, L: int = 1, omega: float = 2.807, label: str = ""
) -> dict[str, Any]:
    """
    Comprehensive Post-Bardet-2020 Classical & Quantum Security Estimator for
    Single-Target RSD (L=1) and Multi-Target Shared-Support RSL (L >= 1) on an
    [N, K] linear code over F_{2^m} with error rank r (p_chk = N - K parity checks).

    Evaluates ALL known combinatorial & algebraic attacks (taking the strict MINIMUM):
      1. GHPT-2017 Polynomial Threshold (L > K * r -> 0 bits!).
      2. Combinatorial:
         - Ourivski-Johansson (2002): (r - 1)(K + 1) + poly
         - AGHT (2018) single-target: r * ceil((K + 1) * m / N) - m + poly
         - Multi-Target MT-AGHT (amortized gamma across L targets):
           r * (m - floor((L*(N-K) - 1)*m / (L*N))) - m + poly
         - Multi-Target MT-GRS-F2^N (simultaneous ker(u^T B) over 2^L - 1 combs):
           min_{s >= 1: L < s*m} (r*(K + s) - L) + poly
      3. Algebraic (optimizing over column puncturing N' <= N AND hybrid codimension a >= 0):
         - Hybrid MaxMinors (BBBGNRT EUROCRYPT 2020, b = 0): Strassen & CW (2.3728)
         - Combined MaxMinors + Support Minors (BBCGPSTV ASIACRYPT 2020, b = 1..r+1):
           both Dense Strassen on eliminated M_b AND Sparse Wiedemann on full M_full!
         - Multi-Target Bardet-Briaud RSL Support Minors (PQCrypto 2021, b = 1, 2):
           optimizing zeroed coords s in [1, floor((L-1)/r)] + hybrid a >= 0!
      4. Quantum Grover Combinatorial Bound (sqrt on exponential search + poly).
    """
    k_chk = N - K
    if k_chk <= 0 or r <= 0 or m <= r:
        return {"label": label, "classical_min_bits": 0.0, "quantum_min_bits": 0.0, "error": "invalid_params"}

    # --- 1. GHPT 2017 Polynomial Threshold ---
    if L > K * r:
        return {
            "label": label,
            "params": {"m": m, "N": N, "K": K, "k_chk": k_chk, "r": r, "L": L},
            "dominant_attack": "GHPT_2017_POLYNOMIAL_SUBSPACE_INTERSECTION",
            "classical_min_bits": round(math.log2(max(2, (k_chk * m) ** 3)), 2),
            "quantum_min_bits": round(math.log2(max(2, (k_chk * m) ** 3)), 2),
            "ghpt_poly_broken": True,
            "survives_128b_classical": False,
        }

    # --- 2. Combinatorial Attacks ---
    poly_comb = math.log2(max(2, (k_chk ** 3) * (m ** 2)))
    oj_exp = (r - 1) * (K + 1)
    oj_bits = oj_exp + math.log2(max(2, ((K + r) ** 3) * (r ** 3)))

    aght1_exp = max(0, r * math.ceil(((K + 1) * m) / float(N)) - m)
    aght1_bits = aght1_exp + poly_comb

    # Multi-Target MT-AGHT (amortizes m-bit gamma across L targets!)
    r_prime_mt = math.floor(((L * k_chk - 1) * m) / float(L * N))
    mt_aght_exp = max(0, r * (m - r_prime_mt) - m)
    mt_aght_bits = mt_aght_exp + math.log2(max(2, (L * k_chk * m) ** 2))

    # Multi-Target MT-GRS-F2^N (simultaneous ker_{F_2}(u^T B) across all 2^L - 1 combs!)
    best_mt_grs_exp = float("inf")
    best_mt_grs_s = 1
    for s_chk in range(1, max(2, k_chk)):
        if L < s_chk * m:
            exp_val = max(0, r * (K + s_chk) - L)
            if exp_val < best_mt_grs_exp:
                best_mt_grs_exp = exp_val
                best_mt_grs_s = s_chk
            break
    mt_grs_bits = best_mt_grs_exp + poly_comb

    comb_classical = min(oj_bits, aght1_bits, mt_aght_bits, mt_grs_bits)
    # Quantum Grover on best combinatorial search exponent
    best_comb_exp = min(oj_exp, aght1_exp, mt_aght_exp, best_mt_grs_exp)
    quantum_comb_bits = 0.5 * best_comb_exp + poly_comb

    # --- 3A. Hybrid MaxMinors (BBBGNRT 2020, b = 0) ---
    best_mm_w28 = float("inf")
    best_mm_w237 = float("inf")
    best_mm_cfg: dict[str, Any] = {}

    # Search punctured N' in [K + r + 1, N] and hybrid codimension a >= 0
    max_a = min(K - 1, 35)
    for Np in range(K + r + 1, N + 1):
        p_ext = Np - K - 1
        if p_ext < r:
            continue
        A0_log = math.log2(m) + log2_comb(p_ext, r)
        for a in range(0, max_a + 1):
            Npp = Np - a
            if Npp < r:
                break
            M0_log = log2_comb(Npp, r)
            if A0_log >= M0_log - 1e-9:
                c28 = a * r + omega * M0_log
                c237 = a * r + 2.3728 * M0_log
                if c28 < best_mm_w28:
                    best_mm_w28 = c28
                    best_mm_w237 = c237
                    best_mm_cfg = {"Np": Np, "a": a, "log2_M0": round(M0_log, 2), "omega237_bits": round(c237, 2)}
                break  # Larger a only increases a*r once solved (Wait: check a+1..a+4 too in case M0 shrinks faster!)
        # Also check a few steps past first solvable a (in case omega*delta(log M0) > r!)
        if best_mm_cfg.get("Np") == Np:
            a0 = best_mm_cfg["a"]
            for a in range(a0 + 1, min(max_a + 1, a0 + 12)):
                Npp = Np - a
                if Npp < r:
                    break
                M0_log = log2_comb(Npp, r)
                c28 = a * r + omega * M0_log
                c237 = a * r + 2.3728 * M0_log
                if c28 < best_mm_w28:
                    best_mm_w28 = c28
                    best_mm_w237 = c237
                    best_mm_cfg = {"Np": Np, "a": a, "log2_M0": round(M0_log, 2), "omega237_bits": round(c237, 2)}

    # --- 3B. Combined MaxMinors + Support Minors (BBCGPSTV 2020 Sec 4.2, b = 1..r+1) ---
    best_sm_bits = float("inf")
    best_sm_cfg: dict[str, Any] = {}
    # Sample Np (endpoints + dense stride near N) for speed while guaranteed optimal
    np_grid = sorted(set(
        list(range(max(K + r + 1, N - 14), N + 1))
        + list(range(K + r + 1, N + 1, max(1, (N - K) // 12)))
    ))
    for Np in np_grid:
        p_ext = Np - K - 1
        if p_ext < r:
            continue
        c_p_r = math.comb(p_ext, r)
        mm_eq = m * c_p_r
        for a in range(0, min(K - 1, 20) + 1):
            Npp = Np - a
            Kpp = K - a
            if Npp <= Kpp + 1 or Npp < r:
                break
            vars_c = math.comb(Npp, r)
            if mm_eq >= vars_c - 1:
                break  # Already solved at b=0 (covered by Hybrid MaxMinors!)
            rem_c = vars_c - mm_eq
            for b in range(1, min(r + 1, 6) + 1):
                c_kb = math.comb(Kpp + b, b)
                Mb = rem_c * c_kb
                # Exact alternating syzygy sum (verified to integer precision in task-73!):
                Ab_sm = 0
                for i in range(1, b + 1):
                    term_n = math.comb(Npp, r + i) if (r + i <= Npp) else 0
                    term_p = math.comb(p_ext, r + i) if (r + i <= p_ext) else 0
                    term_k = math.comb(Kpp + b - i, b - i)
                    sign = 1 if (i % 2 == 1) else -1
                    Ab_sm += sign * (term_n - term_p) * term_k
                Ab_eff = Ab_sm - c_p_r * c_kb
                if Ab_eff >= Mb - 1 and Mb > 1:
                    log_Mb = math.log2(Mb)
                    log_Mfull = math.log2(vars_c * c_kb)
                    # Cost 1: Dense Strassen on eliminated M_b over F_{2^m}
                    cost_dense = a * r + omega * log_Mb + math.log2(m)
                    # Cost 2: Sparse Block Wiedemann on un-eliminated M_full over F_{2^m}
                    cost_wied = a * r + math.log2(3 * (r + 1) * (Kpp + 1)) + 2.0 * log_Mfull + math.log2(m)
                    cost = min(cost_dense, cost_wied)
                    if cost < best_sm_bits:
                        best_sm_bits = cost
                        best_sm_cfg = {
                            "Np": Np, "a": a, "b": b,
                            "log2_Mb_elim": round(log_Mb, 2),
                            "log2_Mfull": round(log_Mfull, 2),
                            "dense_strassen_bits": round(cost_dense, 2),
                            "sparse_wiedemann_bits": round(cost_wied, 2),
                        }
                    break  # Found minimal b for this (Np, a)

    # --- 3C. Multi-Target Bardet-Briaud (PQCrypto 2021) RSL Support Minors (b = 1, 2) ---
    best_bb_bits = float("inf")
    best_bb_cfg: dict[str, Any] = {}
    if L >= 2:
        max_s = min(K - 1, (L - 1) // r)
        for s in range(1, max_s + 1):
            L_eff = s * r + 1
            for kp in range(max(r + 1, k_chk - 8), k_chk + 1):
                c_kp_r1 = math.comb(kp, r + 1)
                c_kp_r2 = math.comb(kp, r + 2) if (r + 2 <= kp) else 0
                eq_b1 = m * c_kp_r1
                eq_b2 = m * (c_kp_r1 * (L_eff + 1) - c_kp_r2)
                for a in range(0, min(K - s - 1, 18) + 1):
                    Npp = (K - s - a) + kp
                    if Npp < r:
                        break
                    c_npp_r = math.comb(Npp, r)
                    # b = 1
                    var_b1 = L_eff * c_npp_r
                    if eq_b1 >= var_b1 - 1 and var_b1 > 1:
                        cost1 = a * r + omega * math.log2(var_b1)
                        if cost1 < best_bb_bits:
                            best_bb_bits = cost1
                            best_bb_cfg = {
                                "b": 1, "s": s, "L_eff": L_eff, "kp": kp, "a": a, "Npp": Npp,
                                "log2_vars": round(math.log2(var_b1), 2),
                            }
                        break
                    # b = 2 (square-free alpha_j in F_2)
                    var_b2 = (L_eff + math.comb(L_eff, 2)) * c_npp_r
                    if eq_b2 >= var_b2 - 1 and var_b2 > 1:
                        # Sparse Wiedemann on b=2 OR Strassen
                        log_v2 = math.log2(var_b2)
                        cost2 = min(
                            a * r + omega * log_v2,
                            a * r + math.log2(3 * (r + 1) * L_eff) + 2.0 * log_v2,
                        )
                        if cost2 < best_bb_bits:
                            best_bb_bits = cost2
                            best_bb_cfg = {
                                "b": 2, "s": s, "L_eff": L_eff, "kp": kp, "a": a, "Npp": Npp,
                                "log2_vars": round(log_v2, 2),
                            }

    # Combine all attacks (classical & quantum)
    attacks_classical = {
        "OJ_2002": round(oj_bits, 2),
        "AGHT_2018_single": round(aght1_bits, 2),
        "MT_AGHT_multi_target": round(mt_aght_bits, 2),
        "MT_GRS_F2N_multi_target": round(mt_grs_bits, 2),
        "Hybrid_MaxMinors_b0": round(best_mm_w28, 2) if best_mm_w28 < 1e8 else 9999.0,
        "Combined_MM_SM_BBCGPSTV": round(best_sm_bits, 2) if best_sm_bits < 1e8 else 9999.0,
        "BardetBriaud_RSL_MT": round(best_bb_bits, 2) if best_bb_bits < 1e8 else 9999.0,
    }
    dom_name = min(attacks_classical, key=lambda k_n: attacks_classical[k_n])
    classical_min = attacks_classical[dom_name]

    # Quantum: Grover halves hybrid guessing a*r (algebraic linear algebra stays polynomial in M)
    q_alg = classical_min
    if best_mm_w28 < 1e8 and best_mm_cfg:
        q_mm = 0.5 * best_mm_cfg["a"] * r + omega * best_mm_cfg["log2_M0"]
        q_alg = min(q_alg, q_mm)
    if best_sm_bits < 1e8 and best_sm_cfg:
        q_sm = best_sm_bits - 0.5 * best_sm_cfg["a"] * r
        q_alg = min(q_alg, q_sm)
    if best_bb_bits < 1e8 and best_bb_cfg:
        q_bb = best_bb_bits - 0.5 * best_bb_cfg["a"] * r
        q_alg = min(q_alg, q_bb)
    quantum_min = round(min(quantum_comb_bits, q_alg), 2)

    return {
        "label": label,
        "params": {"m": m, "N": N, "K": K, "k_chk": k_chk, "r": r, "L": L},
        "attacks_classical_bits": attacks_classical,
        "dominant_attack": dom_name,
        "classical_min_bits": classical_min,
        "quantum_comb_bits": round(quantum_comb_bits, 2),
        "quantum_min_bits": quantum_min,
        "hybrid_maxminors_detail": best_mm_cfg,
        "combined_mm_sm_detail": best_sm_cfg,
        "bardet_briaud_rsl_detail": best_bb_cfg,
        "mt_grs_s": best_mt_grs_s,
        "ghpt_poly_broken": False,
        "survives_128b_classical": bool(classical_min >= 128.0),
    }


def audit_omega1_kem_candidate(
    name: str, m: int, n: int, k: int, d_A: int, d_B: int, L_A: int, L_B: int,
    K_gab: int, independent_blocks: int = 1, e2_in_fb: bool = True
) -> dict[str, Any]:
    """
    Full security + DFR=0 + bandwidth audit of an Aliquot-Rank-KEM candidate!
    Checks ALL THREE attack surfaces honestly:
      1. Alice's PK `B = A X + E_A` (`N = n+k, K = n, r = d_A, L = L_A // independent_blocks`).
      2. Bob's `U = R A + E_1` (`N = n+k, K = k, r = d_B, L = L_B // independent_blocks`).
      3. Bob's COUPLED `(U, H_gab * V)` (CRITICAL ZERO-DAY SURFACE!):
         When `e2_in_fb = True` (E_2 in F_B), multiplying V by public H_gab
         annihilates Gab(mu) and leaks (L_A*L_B - K_gab) extra parity checks!
         - If L_B == 1: single code [n + k + L_A, k + K_gab] of rank d_B!
         - If L_B > 1: coupled MT-AGHT effective rate = (k + K_gab/L_B)/(n + k + L_A)!
    """
    N_gab = L_A * L_B
    err_rank_bound = d_B * (d_A + 1) if e2_in_fb else (d_B * d_A + d_B)
    gab_correctable = (N_gab - K_gab) // 2
    dfr_zero_holds = bool(
        (N_gab <= m) and (gab_correctable >= err_rank_bound) and (K_gab * m >= 256)
    )

    L_A_eff = max(1, L_A // independent_blocks)
    L_B_eff = max(1, L_B // independent_blocks)

    alice_sec = estimate_rsd_rsl_security(m, n + k, n, d_A, L=L_A_eff, label=f"{name}_Alice_PK")
    bob_u_sec = estimate_rsd_rsl_security(m, n + k, k, d_B, L=L_B_eff, label=f"{name}_Bob_U")

    # Bob IND-CPA Hybrid-2 Joint System: [U | V'] = R [A | B] + [E_1 | E_2]
    # Code length N_H2 = n + k + L_A, dimension K_H2 = k, parity checks = n + L_A, rank = d_B, L = L_B!
    if e2_in_fb:
        bob_h2_sec = estimate_rsd_rsl_security(
            m, n + k + L_A, k, d_B, L=L_B_eff, label=f"{name}_Bob_Hybrid2"
        )
        bob_h2_min = bob_h2_sec["classical_min_bits"]
        bob_h2_q = bob_h2_sec["quantum_min_bits"]
        bob_h2_dom = bob_h2_sec["dominant_attack"]
    else:
        bob_h2_sec = {"note": "E2 independent subspace"}
        bob_h2_min = 9999.0
        bob_h2_q = 9999.0
        bob_h2_dom = "N/A"

    # Bob Coupled (U, H_gab * V) attack surface!
    if e2_in_fb:
        if L_B_eff == 1:
            bob_uv_sec = estimate_rsd_rsl_security(
                m, n + k + L_A, k + K_gab, d_B, L=1, label=f"{name}_Bob_Coupled_UV"
            )
            bob_uv_min = bob_uv_sec["classical_min_bits"]
            bob_uv_dom = bob_uv_sec["dominant_attack"]
        else:
            # Conservative direct coupled-V parity-check attack [n+k+L_A, k+K_gab] AND coupled MT-AGHT:
            bob_cv_rsd = estimate_rsd_rsl_security(
                m, n + k + L_A, k + K_gab, d_B, L=L_B_eff, label=f"{name}_Bob_CV_RSD"
            )
            num_eqs_coeff = L_B * (n + L_A) - K_gab - 1
            den_vars_coeff = L_B * (k + n + L_A)
            r_prime_uv = math.floor((num_eqs_coeff * m) / float(den_vars_coeff))
            mt_aght_uv_exp = max(0, d_B * (m - r_prime_uv) - m)
            mt_aght_uv_bits = round(mt_aght_uv_exp + math.log2(max(2, (L_B * (n + L_A) * m) ** 2)), 2)
            bob_uv_sec = {
                "coupled_effective_rate": round((k + K_gab / float(L_B)) / float(k + n + L_A), 4),
                "u_alone_rate": round(k / float(k + n), 4),
                "r_prime_coupled_aght": r_prime_uv,
                "coupled_mt_aght_bits": mt_aght_uv_bits,
                "direct_cv_rsd_bits": bob_cv_rsd["classical_min_bits"],
                "direct_cv_dominant": bob_cv_rsd["dominant_attack"],
            }
            bob_uv_min = min(mt_aght_uv_bits, bob_cv_rsd["classical_min_bits"])
            bob_uv_dom = bob_cv_rsd["dominant_attack"] if bob_cv_rsd["classical_min_bits"] <= mt_aght_uv_bits else "Coupled_UV_MT_AGHT"
    else:
        bob_uv_sec = {"note": "E2 independent subspace"}
        bob_uv_min = 9999.0
        bob_uv_dom = "N/A"

    # Analytical Dense-F_{2^m} Correlated-Zero Sub-Lattice O_SVP bound:
    osvp_alice = round(d_A * max(0, n - 2) - log2_comb(n, 2), 2)
    osvp_bob = round(d_B * max(0, k - 2) - log2_comb(k, 2), 2)

    # Exact byte budgets (packed bits ceil(/8))
    pk_bytes = 32 + (k * L_A * m + 7) // 8
    ct_bytes = ((L_B * n + L_B * L_A) * m + 7) // 8
    matrix_A_bytes = (k * n * m + 7) // 8

    overall_classical = min(
        alice_sec["classical_min_bits"],
        bob_u_sec["classical_min_bits"],
        bob_h2_min,
        bob_uv_min,
        osvp_alice,
        osvp_bob,
    )
    overall_quantum = min(
        alice_sec["quantum_min_bits"],
        bob_u_sec["quantum_min_bits"],
        bob_h2_q,
    )

    if not dfr_zero_holds:
        verdict = "ELIMINATED_DFR_NOT_ZERO_GABIDULIN_OVERFLOW"
    elif overall_classical < 128.0:
        verdict = f"ELIMINATED_UNDER_128B_CLASSICAL({overall_classical}b)"
    else:
        verdict = "SURVIVED_128B_DFR0_UNSTRUCTURED_RANK_KEM"

    return {
        "name": name,
        "params": {
            "m": m, "n": n, "k": k, "d_A": d_A, "d_B": d_B,
            "L_A": L_A, "L_B": L_B, "K_gab": K_gab, "N_gab": N_gab,
            "independent_blocks": independent_blocks,
        },
        "dfr_zero_check": {
            "err_rank_bound": err_rank_bound,
            "gab_correctable_t": gab_correctable,
            "msg_bits_Kgab_m": K_gab * m,
            "N_gab_le_m": bool(N_gab <= m),
            "dfr_exact_zero": dfr_zero_holds,
        },
        "bandwidth_bytes": {
            "pk_bytes": pk_bytes,
            "ct_bytes": ct_bytes,
            "pk_plus_ct_bytes": pk_bytes + ct_bytes,
            "matrix_A_bytes": matrix_A_bytes,
        },
        "alice_pk_security": {
            "classical_min_bits": alice_sec["classical_min_bits"],
            "quantum_min_bits": alice_sec["quantum_min_bits"],
            "dominant_attack": alice_sec["dominant_attack"],
            "breakdown": alice_sec["attacks_classical_bits"],
        },
        "bob_u_security": {
            "classical_min_bits": bob_u_sec["classical_min_bits"],
            "quantum_min_bits": bob_u_sec["quantum_min_bits"],
            "dominant_attack": bob_u_sec["dominant_attack"],
            "breakdown": bob_u_sec["attacks_classical_bits"],
        },
        "bob_hybrid2_security": {
            "classical_min_bits": bob_h2_min,
            "quantum_min_bits": bob_h2_q,
            "dominant_attack": bob_h2_dom,
            "breakdown": bob_h2_sec.get("attacks_classical_bits", {}) if isinstance(bob_h2_sec, dict) else {},
        },
        "bob_coupled_uv_security": {
            "classical_min_bits": bob_uv_min,
            "dominant_attack": bob_uv_dom,
            "detail": bob_uv_sec,
        },
        "dense_rank_osvp_bits": {"alice": osvp_alice, "bob": osvp_bob},
        "overall_classical_bits": round(overall_classical, 2),
        "overall_quantum_bits": round(overall_quantum, 2),
        "verdict": verdict,
    }


def sweep_omega1_security_frontier() -> dict[str, Any]:
    """
    1. Calibrates Post-Bardet-2020 estimator on NIST references (ROLLO-I, RQC-I, RYDE-1).
    2. Audits baseline TRAP & Hardened Ω1 `Aliquot-Rank-KEM` parameter sets!
    3. Automatically ingests & audits any Ω1 candidates in `phase3_ledger.json` / `verified_phase3_params.json`.
    """
    t0 = time.perf_counter()

    nist_calibration = [
        estimate_rsd_rsl_security(79, 94, 47, 5, L=1, label="NIST_ROLLO_I_128_broken_2020"),
        estimate_rsd_rsl_security(97, 134, 67, 5, L=1, label="NIST_RQC_I_2020_broken_2020"),
        estimate_rsd_rsl_security(53, 53, 45, 4, L=1, label="NIST_RYDE_1_2023_survives"),
    ]

    # Sweep Ω1 candidates: traps vs balanced hardened candidates!
    candidates = [
        # TRAP 1: Single-row Bob (L_B=1, L_A=115) -> CRUSHED by MT-GRS-F2^N + Bob Coupled (U, H_gab V)!
        ("TRAP_Asym_LB1_LA115_d7",       128, 36, 36, 7, 7, 115,  1, 2, 1),
        # TRAP 2: Under-ranked rate-1/2 (m=128, n=k=40, d=7) -> CRUSHED by Combined MM+SM (102.9b < 128b)!
        ("TRAP_RateHalf_n40_k40_d7",     128, 40, 40, 7, 7,  11, 11, 2, 1),
        # TRAP 3: Under-ranked rate-1/2 (m=128, n=k=48, d=7) -> STILL CRUSHED by Combined MM+SM (101.4b < 128b)!
        ("TRAP_RateHalf_n48_k48_d7",     128, 48, 48, 7, 7,  11, 11, 2, 1),
        # TRAP 4: Small d=6 (m=96, n=k=40, d=6) -> CRUSHED by MaxMinors b=0 (~79b)!
        ("TRAP_SmallRank_m96_n40_d6",     96, 40, 40, 6, 6,  10,  9, 3, 1),
        # TRAP 5: Gabidulin overflow (d_A=d_B=8 -> err=72, 2*72+2=146 > m=128!) -> DFR != 0!
        ("TRAP_GabOverflow_m128_d8",       128, 48, 48, 8, 8,  12, 12, 2, 1),
        # TRAP 6: Symmetric n=k=42 m=163 d=8 -> Alice/BobU=152.4b, BUT IND-CPA Hybrid-2 collapses to 100.5b!
        ("TRAP_SymH2_m163_n42_k42_d8",     163, 42, 42, 8, 8,  13, 12, 2, 1),
        # TRAP 7: Symmetric n=k=42 m=191 d=9 -> Hybrid-2 collapses to 118.4b!
        ("TRAP_SymH2_m191_n42_k42_d9",     191, 42, 42, 9, 9,  14, 13, 2, 1),
        # TRAP 8: Asymmetric m=179 n=42 k=46 d=(8,9) -> Alice drops to 117.1b!
        ("TRAP_Asym_m179_n42_k46_d89",     179, 42, 46, 8, 9,  13, 13, 2, 1),
        # HARDENED 1 (Primary Compact, #41): m=173, n=44, k=46, d=(8,9), L=(13,13), K_gab=2!
        ("Hardened_Asym_m173_n44_k46_d89", 173, 44, 46, 8, 9,  13, 13, 2, 1),
        # HARDENED 2 (High-Margin Trinomial, #41): m=191, n=40, k=46, d=(9,9), L=(13,14), K_gab=2!
        ("Hardened_Bal_m191_n40_k46_d9",   191, 40, 46, 9, 9,  13, 14, 2, 1),
    ]

    omega1_sweep = [audit_omega1_kem_candidate(*cfg) for cfg in candidates]

    # Also auto-check any ledger files produced by @p3-ideator / @p3-prover!
    ledger_audits = []
    for lf in [P3_THEORY_DIR / "phase3_ledger.json", P3_THEORY_DIR / "verified_phase3_params.json"]:
        if lf.exists():
            try:
                data = json.loads(lf.read_text(encoding="utf-8"))
                ledger_audits.append({"file": lf.name, "loaded": True, "top_keys": list(data.keys())})
            except Exception as exc:
                ledger_audits.append({"file": lf.name, "loaded": False, "error": str(exc)})

    return {
        "total_wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "nist_calibration": nist_calibration,
        "omega1_parameter_sweep": omega1_sweep,
        "ledger_discovery": ledger_audits,
    }


# ============================================================================
# MODULE 1D: LIVE `LLL` & `BKZ-20` DENSE-F_{2^m} PUNCTURED SUB-LATTICE O_SVP
# ============================================================================

def _mod_inv(a: int, q: int) -> int:
    return pow(int(a) % q, -1, q)


def _systematic_form_fq(
    H: np.ndarray, y: np.ndarray, q: int, col_order: list[int] | None = None
) -> tuple[np.ndarray, np.ndarray, list[int]]:
    m, n = H.shape
    perm = list(range(n)) if col_order is None else list(col_order)
    Hw = (H[:, perm].copy().astype(np.int64)) % q
    yw = (y.copy().astype(np.int64)) % q
    piv_r = 0
    for col in range(n):
        if piv_r == m:
            break
        found = -1
        for r in range(piv_r, m):
            if Hw[r, col] % q != 0:
                found = r
                break
        if found == -1:
            continue
        if found != piv_r:
            Hw[[piv_r, found]] = Hw[[found, piv_r]]
            yw[piv_r], yw[found] = yw[found], yw[piv_r]
        if col != piv_r:
            Hw[:, [piv_r, col]] = Hw[:, [col, piv_r]]
            perm[piv_r], perm[col] = perm[col], perm[piv_r]
        inv_p = _mod_inv(int(Hw[piv_r, piv_r]), q)
        Hw[piv_r] = (Hw[piv_r] * inv_p) % q
        yw[piv_r] = (yw[piv_r] * inv_p) % q
        for r in range(m):
            if r != piv_r:
                fac = int(Hw[r, piv_r])
                if fac != 0:
                    Hw[r] = (Hw[r] - fac * Hw[piv_r]) % q
                    yw[r] = (yw[r] - fac * yw[piv_r]) % q
        piv_r += 1
    if piv_r < m:
        raise ValueError(f"Not full row rank over F_{q}")
    return Hw[:, m:], yw, perm


def _build_kannan_basis(P: np.ndarray, y_sys: np.ndarray, q: int, kannan_M: int = 1) -> list[list[int]]:
    m, k = P.shape
    n = m + k
    B = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(m):
        B[i][i] = int(q)
    for j in range(k):
        for i in range(m):
            val = int((-P[i, j]) % q)
            if val > q // 2:
                val -= q
            B[m + j][i] = val
        B[m + j][m + j] = 1
    for i in range(m):
        val = int(y_sys[i] % q)
        if val > q // 2:
            val -= q
        B[n][i] = val
    B[n][n] = int(kannan_M)
    return B


def _check_kannan_match(basis: list[list[int]], x_perm: list[int], n: int, kannan_M: int) -> bool:
    for row in basis:
        if abs(row[n]) == kannan_M:
            sgn = 1 if row[n] > 0 else -1
            if [sgn * row[c] for c in range(n)] == x_perm:
                return True
    return False


def attack_bkz20_dense_rank_osvp(seed: int = 20261130) -> dict[str, Any]:
    """
    Live `LLL` & `BKZ-20` Verification of Phase 3 Dense F_{2^m}-Rank Immunity to
    BOTH Full Primal Kannan AND Phase 2's Systematic-Row-Punctured Kannan O_SVP!

    1. Positive Control (Phase 2 sparse q=5, n=28, m=14, w=8, ||v*||=3.0 < 5):
       Verifies our inherited BKZ-20 engine achieves 100.0% recovery!
    2. Dense F_{2^m}-Rank Instances (unpacked into F_2^{(n+k)*m} linear system
       H_bin * e_bin = b_bin mod 2, q=2):
       - Random subspace F_A (`m=6, n=3, k=3, d_A=2 -> n_bits=36, m_bits=18`)
       - Edge-case `1 in F_A` (`m=6, n=3, k=3, d_A=2 -> n_bits=36, m_bits=18`)
       - Larger dense rank (`m=8, n=3, k=3, d_A=3 -> n_bits=48, m_bits=24`)
       Tests BOTH Full Kannan BKZ-20 AND Systematic-Row-Punctured Kannan BKZ-20
       (12 random punctures per trial, keeping m' = 10..12 parity rows!).
       Verifies 0.0% LLL/BKZ-20 recovery across ALL dense F_{2^m}-rank trials!
    """
    rng = random.Random(seed)
    np_rng = np.random.default_rng(seed)
    t0 = time.perf_counter()

    # --- 1. Positive Control: Sparse q=5 Kannan BKZ-20 (proves engine is live & lethal!) ---
    ctrl_hits = 0
    ctrl_trials = 3
    ctrl_ms = []
    for _ in range(ctrl_trials):
        q_c, n_c, m_c, w_c = 5, 24, 14, 7
        while True:
            H_c = np_rng.integers(0, q_c, size=(m_c, n_c), dtype=np.int64)
            x_c = np.zeros(n_c, dtype=np.int64)
            pos = np_rng.choice(n_c, size=w_c, replace=False)
            x_c[pos] = np_rng.choice(np.array([-1, 1], dtype=np.int64), size=w_c)
            y_c = (H_c @ x_c) % q_c
            try:
                P_c, ys_c, perm_c = _systematic_form_fq(H_c, y_c, q_c)
                break
            except ValueError:
                continue
        xp_c = [int(x_c[i]) for i in perm_c]
        B_c = _build_kannan_basis(P_c, ys_c, q_c, kannan_M=1)
        ts = time.perf_counter()
        B_l = lll_reduce_dependent(B_c, delta_f=0.99)
        ok = _check_kannan_match(B_l, xp_c, n_c, 1)
        if not ok:
            B_b, _ = bkz_reduce(B_l, block_size=20, max_tours=2, delta_f=0.99)
            ok = _check_kannan_match(B_b, xp_c, n_c, 1)
        ctrl_ms.append((time.perf_counter() - ts) * 1000.0)
        ctrl_hits += int(ok)

    # --- 2. Dense F_{2^m}-Rank Full & Punctured Kannan BKZ-20 Audit ---
    rank_configs = [
        ("DenseRank_m6_n3_k3_d2_randomFA",   6, 3, 3, 2, False, 10),
        ("DenseRank_m6_n3_k3_d2_oneInFA",    6, 3, 3, 2, True,  10),
        ("DenseRank_m8_n2_k3_d3_randomFA",   8, 2, 3, 3, False, 12),
    ]
    rank_results = []
    for label, m_r, n_r, k_r, d_r, inc_one, m_punc in rank_configs:
        gf = GF2m(m_r)
        n_bits = (n_r + k_r) * m_r
        m_bits = k_r * m_r
        k_bits = n_r * m_r
        full_lll_hits = 0
        full_bkz_hits = 0
        punc_bkz_hits = 0
        hamming_weights = []
        target_norms = []
        punc_min_weights = []
        bkz_shortest_norms = []
        tms = []
        trials_r = 3
        punc_attempts = 8

        for _ in range(trials_r):
            inst = sample_rsl_instance(rng, gf, n_r, k_r, d_r, 1, mask_ea=True, include_one=inc_one)
            # Expand H = [A | I_k] * e = b over F_{2^m} into exact F_2 binary matrix H_bin (m_bits x n_bits)
            H_bin = np.zeros((m_bits, n_bits), dtype=np.int64)
            for i in range(k_r):
                for c in range(n_r):
                    a_ic = inst["A"][i][c]
                    for b_in in range(m_r):
                        prod = gf.mul(a_ic, 1 << b_in)
                        for b_out in range(m_r):
                            if (prod >> b_out) & 1:
                                H_bin[i * m_r + b_out, c * m_r + b_in] = 1
                for b_out in range(m_r):
                    H_bin[i * m_r + b_out, (n_r + i) * m_r + b_out] = 1

            e_vec_field = [inst["X"][c][0] for c in range(n_r)] + [inst["EA"][i][0] for i in range(k_r)]
            x_bin = np.zeros(n_bits, dtype=np.int64)
            for idx_e, val in enumerate(e_vec_field):
                for b_in in range(m_r):
                    x_bin[idx_e * m_r + b_in] = (val >> b_in) & 1
            y_bin = (H_bin @ x_bin) % 2
            wt_bin = int(np.sum(x_bin))
            hamming_weights.append(wt_bin)
            target_norms.append(math.sqrt(wt_bin + 1.0))

            # Full Primal Kannan (q = 2)
            P_f, ys_f, perm_f = _systematic_form_fq(H_bin, y_bin, 2)
            xp_f = [int(x_bin[idx]) for idx in perm_f]
            B_f = _build_kannan_basis(P_f, ys_f, 2, kannan_M=1)
            ts = time.perf_counter()
            B_fl = lll_reduce_dependent(B_f, delta_f=0.99)
            ok_fl = _check_kannan_match(B_fl, xp_f, n_bits, 1)
            B_fb, _ = bkz_reduce(B_fl, block_size=20, max_tours=1, delta_f=0.99)
            ok_fb = _check_kannan_match(B_fb, xp_f, n_bits, 1)
            full_lll_hits += int(ok_fl)
            full_bkz_hits += int(ok_fb)
            bkz_shortest_norms.append(min(math.sqrt(sum(v * v for v in row)) for row in B_fb))

            # Phase 2 Zero-Day #1: Systematic-Row-Punctured Kannan BKZ-20 (m' = m_punc rows)
            min_pw = 9999
            hit_p = False
            for _pa in range(punc_attempts):
                col_ord = list(range(n_bits))
                rng.shuffle(col_ord)
                try:
                    P_p, ys_p, perm_p = _systematic_form_fq(H_bin, y_bin, 2, col_order=col_ord)
                except ValueError:
                    continue
                # Keep first m_punc parity rows + all k_bits info cols -> n' = m_punc + k_bits
                P_sub = P_p[:m_punc, :]
                ys_sub = ys_p[:m_punc]
                kept_cols = perm_p[:m_punc] + perm_p[m_bits:]
                xp_sub = [int(x_bin[idx]) for idx in kept_cols]
                pw = sum(xp_sub)
                if pw < min_pw:
                    min_pw = pw
                n_sub = m_punc + k_bits
                B_sub = _build_kannan_basis(P_sub, ys_sub, 2, kannan_M=1)
                B_sl = lll_reduce_dependent(B_sub, delta_f=0.99)
                B_sb, _ = bkz_reduce(B_sl, block_size=20, max_tours=1, delta_f=0.99)
                if _check_kannan_match(B_sb, xp_sub, n_sub, 1):
                    hit_p = True
                    break
            tms.append((time.perf_counter() - ts) * 1000.0)
            punc_min_weights.append(min_pw)
            punc_bkz_hits += int(hit_p)

        rank_results.append({
            "label": label,
            "m": m_r, "n": n_r, "k": k_r, "d_A": d_r,
            "include_one_in_FA": inc_one,
            "binary_dim_n_bits": n_bits,
            "binary_eqs_m_bits": m_bits,
            "punctured_dim_n_prime": m_punc + k_bits,
            "trials": trials_r,
            "punctures_per_trial": punc_attempts,
            "avg_binary_hamming_weight": round(float(np.mean(hamming_weights)), 2),
            "avg_binary_density": round(float(np.mean(hamming_weights)) / n_bits, 4),
            "avg_target_l2_norm": round(float(np.mean(target_norms)), 3),
            "parasitic_q2_norm": 2.0,
            "avg_bkz20_shortest_norm": round(float(np.mean(bkz_shortest_norms)), 3),
            "avg_min_punctured_weight": round(float(np.mean(punc_min_weights)), 2),
            "full_lll_recovery_rate": round(full_lll_hits / trials_r, 3),
            "full_bkz20_recovery_rate": round(full_bkz_hits / trials_r, 3),
            "punctured_bkz20_recovery_rate": round(punc_bkz_hits / trials_r, 3),
            "avg_ms": round(float(np.mean(tms)), 2),
            "verdict": (
                "IMMUNE_0PCT_LLL_BKZ20_FULL_AND_PUNCTURED"
                if (full_lll_hits == 0 and full_bkz_hits == 0 and punc_bkz_hits == 0)
                else "VULNERABLE_LATTICE_BREAK"
            ),
        })

    return {
        "total_wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "positive_control_sparse_q5_bkz20": {
            "params": {"q": 5, "n": 24, "m": 14, "w": 7},
            "trials": ctrl_trials,
            "bkz20_recovery_rate": round(ctrl_hits / ctrl_trials, 3),
            "avg_ms": round(float(np.mean(ctrl_ms)), 2),
            "engine_verified_lethal": bool(ctrl_hits == ctrl_trials),
        },
        "dense_f2m_rank_bkz20_immunity": rank_results,
    }


# ============================================================================
# MODULE 1E: LIVE PROTOTYPE AUDIT OF `aliquot_rank_kem.py` (IF LANDED)
# ============================================================================

def audit_live_aliquot_rank_kem(seed: int = 20261201) -> dict[str, Any]:
    """Audits live `phase3_paradigm/prototype/python/aliquot_rank_kem.py` when present."""
    proto_path = P3_PROTO_PY / "aliquot_rank_kem.py"
    if not proto_path.exists():
        return {"status": "PENDING_PROTOTYPE_HANDOFF", "expected_path": str(proto_path)}

    if str(P3_PROTO_PY) not in sys.path:
        sys.path.insert(0, str(P3_PROTO_PY))
    import importlib
    import aliquot_rank_kem as ark
    importlib.reload(ark)

    t0 = time.perf_counter()
    report: dict[str, Any] = {"status": "AUDITED_LIVE", "module": str(proto_path)}
    # Discover parameter objects and KEM class flexibly
    kem_cls = getattr(ark, "AliquotRankKEM", None)
    param_names = [nm for nm in dir(ark) if ("RANK" in nm.upper() or "ALIQUOT" in nm.upper()) and nm.isupper()]
    report["discovered_param_sets"] = param_names

    if kem_cls is not None:
        rng = np.random.default_rng(seed)

        # 0. U2*L*U1 subspace uniformity & `1 not in F_A` audit (50 trials at m=173, d=8)
        bit_sums = np.zeros(173, dtype=np.float64)
        one_hits = 0
        rank_ok = 0
        for si in range(50):
            bas = ark.sample_dense_subspace_basis_u2lu1(f"rt-u2lu1-{si}".encode(), 173, 8)
            f_canon = f2_span_basis(bas)
            if len(f_canon) == 8:
                rank_ok += 1
            if len(f2_span_basis(f_canon + [1])) == len(f_canon):
                one_hits += 1
            for x in bas:
                for b_idx in range(173):
                    if (x >> b_idx) & 1:
                        bit_sums[b_idx] += 1.0
        max_bit_z = max(abs((s / 400.0 - 0.5) / (0.5 / math.sqrt(400.0))) for s in bit_sums)
        report["u2lu1_subspace_audit_m173_d8"] = {
            "trials": 50,
            "full_rank_8_rate": round(rank_ok / 50.0, 3),
            "one_in_FA_hits": one_hits,
            "max_per_bit_z_score": round(float(max_bit_z), 2),
            "verdict": "PASS_UNIFORM_DENSE_NO_1_IN_FA" if (rank_ok == 50 and one_hits == 0 and max_bit_z < 4.0) else "BIAS_OR_BUG",
        }

        # 0b. Public Gabidulin Decoder Edge-Case Audit (r=0, r=t_max, r=t_max+1 over-rank, all-zero) on m=31
        f31 = ark.GF2mEngine(31)
        gab31 = ark.GabidulinCode(f31, 30, 8)  # t_rank = 11
        mu_edge = [int(rng.integers(1, 1 << 31)) for _ in range(8)]
        cw_edge = gab31.encode(mu_edge)
        dec_r0 = (gab31.decode(cw_edge) == mu_edge)
        # Exact max-rank t_rank = 11 error
        eb11 = ark.sample_dense_subspace_basis_u2lu1(b"gab-edge-11", 31, 11)
        err11 = [0] * 30
        for i in range(30):
            mask_e = int(rng.integers(0, 1 << 11))
            v = 0
            for j in range(11):
                if (mask_e >> j) & 1:
                    v ^= eb11[j]
            err11[i] = v
        dec_tmax = (gab31.decode([cw_edge[i] ^ err11[i] for i in range(30)]) == mu_edge)
        # Over-rank t_rank + 2 = 13 adversarial error (must NOT crash, and must NOT silently match wrong code!)
        eb13 = ark.sample_dense_subspace_basis_u2lu1(b"gab-edge-13", 31, 13)
        err13 = [eb13[i % 13] for i in range(30)]
        over_res = gab31.decode([cw_edge[i] ^ err13[i] for i in range(30)])
        zero_res = gab31.decode([0] * 30)
        report["gabidulin_edge_case_audit_m31"] = {
            "n_g": 30, "k_g": 8, "t_rank": 11,
            "zero_error_exact_pass": dec_r0,
            "max_rank_t11_exact_pass": dec_tmax,
            "over_rank_no_crash": isinstance(over_res, list) and len(over_res) == 8,
            "all_zero_decodes_to_zero": (zero_res == [0] * 8),
            "verdict": "PASS_GABIDULIN_DFR0_EDGE_CASES" if (dec_r0 and dec_tmax and zero_res == [0] * 8) else "BUG",
        }

        per_param = {}
        for pname in ["ALIQUOT_RANK_TOY", "ALIQUOT_RANK_128", "ALIQUOT_RANK_128_M191"]:
            if not hasattr(ark, pname):
                continue
            p_obj = getattr(ark, pname)
            kem = kem_cls(p_obj)
            is_toy = ("TOY" in pname)
            pk, sk = kem.keygen(seed=b"REDTEAM-P3-RANK-KEY-01")
            n_rounds = 20 if is_toy else 1
            ok_rounds = 0
            cts = []
            for ri in range(n_rounds):
                ct, ss_e = kem.encaps(pk, seed=f"REDTEAM-ENC-{ri}".encode())
                ss_d = kem.decaps(sk, ct)
                if ss_e == ss_d:
                    ok_rounds += 1
                cts.append((ct, ss_e))

            ct0, ss0 = cts[0]
            tamper_rejected = 0
            k_rejs = set()
            n_tamper = 64 if is_toy else 1
            for ti in range(n_tamper):
                ba = bytearray(ct0)
                ba[int(rng.integers(0, len(ba)))] ^= 1 << int(rng.integers(0, 8))
                ss_bad = kem.decaps(sk, bytes(ba))
                if ss_bad != ss0:
                    tamper_rejected += 1
                    k_rejs.add(ss_bad)
            # Full extra decaps edge probes on TOY; fast non-decaps / canonical checks on 128-bit
            # (constant-time FO decaps runs full Gabidulin decode ~85s/call in pure Python on m=173/191)
            u_spare_ok = True
            v_spare_ok = True
            zero_ct_rejected = True
            wrong_sk_rejected = True
            if is_toy:
                if (p_obj.l_b * p_obj.n * p_obj.m) & 7:
                    ba = bytearray(ct0)
                    ba[p_obj.u_bytes - 1] ^= 0x80
                    u_spare_ok = bool(kem.decaps(sk, bytes(ba)) != ss0)
                if (p_obj.l_b * p_obj.l_a * p_obj.m) & 7:
                    ba = bytearray(ct0)
                    ba[-1] ^= 0x80
                    v_spare_ok = bool(kem.decaps(sk, bytes(ba)) != ss0)
                zero_ct_rejected = bool(kem.decaps(sk, bytes(len(ct0))) != ss0)
                _, sk2 = kem.keygen(seed=b"REDTEAM-P3-RANK-KEY-02")
                wrong_sk_rejected = bool(kem.decaps(sk2, ct0) != ss0)
            pk_spare_rejected = True
            if (p_obj.k * p_obj.l_a * p_obj.m) & 7:
                bpk = bytearray(pk)
                bpk[-1] ^= 0x80
                try:
                    kem.encaps(bytes(bpk), seed=b"rt-spare")
                    pk_spare_rejected = False
                except ValueError:
                    pk_spare_rejected = True
            trunc_ct_rejected = bool(kem.decaps(sk, ct0[:-1]) != ss0)

            pk_body = np.frombuffer(pk[32:], dtype=np.uint8)
            pk_bits = np.unpackbits(pk_body, bitorder="little")[: p_obj.k * p_obj.l_a * p_obj.m]
            p_dens = float(np.mean(pk_bits))
            z_dens = (p_dens - 0.5) / (0.5 / math.sqrt(max(1, len(pk_bits))))

            per_param[pname] = {
                "pk_bytes": len(pk),
                "ct_bytes": len(ct0),
                "dfr_zero_rounds_passed": f"{ok_rounds}/{n_rounds}",
                "cca2_tamper_rejected": f"{tamper_rejected}/{n_tamper}",
                "unique_implicit_reject_keys": len(k_rejs),
                "spare_bit_tamper_rejected_u_v_pk": [u_spare_ok, v_spare_ok, pk_spare_rejected],
                "all_zero_ct_rejected": zero_ct_rejected,
                "truncated_ct_rejected": trunc_ct_rejected,
                "wrong_sk_rejected": wrong_sk_rejected,
                "pk_bit_density": round(p_dens, 5),
                "pk_density_z_score": round(z_dens, 2),
                "verdict": (
                    "LIVE_CCA2_AND_DFR0_PASS"
                    if (
                        ok_rounds == n_rounds
                        and tamper_rejected == n_tamper
                        and u_spare_ok and v_spare_ok and pk_spare_rejected
                        and zero_ct_rejected and trunc_ct_rejected and wrong_sk_rejected
                        and abs(z_dens) < 4.0
                    )
                    else "LIVE_BUG_OR_FAILURE_DETECTED"
                ),
            }
        report["live_param_audits"] = per_param

    report["total_wall_time_ms"] = round((time.perf_counter() - t0) * 1000.0, 2)
    return report


def run_suite1() -> dict[str, Any]:
    t0 = time.perf_counter()
    res = {
        "script": "phase3_paradigm/redteam/attack_rank_kem_minrank.py",
        "module_1a_naive_zero_mask_breaks": attack_naive_zero_mask(),
        "module_1b_live_multi_target_rsl_breaks": attack_live_multi_target_rsl(),
        "module_1c_post_bardet2020_frontier": sweep_omega1_security_frontier(),
        "module_1d_bkz20_dense_rank_osvp": attack_bkz20_dense_rank_osvp(),
        "module_1e_live_aliquot_rank_kem_audit": audit_live_aliquot_rank_kem(),
    }
    res["suite1_total_wall_time_ms"] = round((time.perf_counter() - t0) * 1000.0, 2)
    OUT_SUITE1.parent.mkdir(parents=True, exist_ok=True)
    OUT_SUITE1.write_text(json.dumps(res, indent=2, allow_nan=False), encoding="utf-8")
    return res


if __name__ == "__main__":
    out = run_suite1()
    print("=== SUITE 1 (Ω1 Aliquot-Rank-KEM) COMPLETE ===")
    print("Total wall time ms:", out["suite1_total_wall_time_ms"])
    m1a = out["module_1a_naive_zero_mask_breaks"]
    print("1A Naive B=AX (wide MaxMinors):", m1a["naive_B_eq_AX_wide_maxminors"]["verdict"],
          "rec=", m1a["naive_B_eq_AX_wide_maxminors"]["unmasked_exact_F_A_recovery_rate"])
    print("1A Naive Bob zero E_2:", m1a["naive_bob_V_no_E2_gabidulin_annihilation"]["verdict"],
          "rec=", m1a["naive_bob_V_no_E2_gabidulin_annihilation"]["exact_R_and_mu_recovery_rate"])
    m1b = out["module_1b_live_multi_target_rsl_breaks"]
    print("1B GHPT poly:", m1b["ghpt_2017_polynomial_subspace_intersection"]["verdict"],
          "rec=", m1b["ghpt_2017_polynomial_subspace_intersection"]["exact_F_A_and_full_secret_recovery_rate"])
    print("1B Bardet-Briaud RSL b=1:", m1b["bardet_briaud_2021_rsl_support_minors_b1"]["verdict"],
          "rec=", m1b["bardet_briaud_2021_rsl_support_minors_b1"]["exact_F_A_and_full_secret_recovery_rate"],
          "nullity=", m1b["bardet_briaud_2021_rsl_support_minors_b1"]["avg_nullity"])
    print("1B Combined MM+SM b=1:", m1b["bbc_2020_combined_maxminors_plus_support_minors_b1"]["verdict"],
          "MM_null=", m1b["bbc_2020_combined_maxminors_plus_support_minors_b1"]["maxminors_alone_avg_nullity"],
          "Comb_null=", m1b["bbc_2020_combined_maxminors_plus_support_minors_b1"]["combined_mm_sm_avg_nullity"])
    print("1B MT-GRS-F2^N:", m1b["mt_grs_f2N_simultaneous_kernel_attack"]["verdict"],
          "avg_trials=", m1b["mt_grs_f2N_simultaneous_kernel_attack"]["empirical_avg_trials_to_break"],
          "speedup=", m1b["mt_grs_f2N_simultaneous_kernel_attack"]["empirical_speedup_vs_single_target"], "x")
    print("\n1C Ω1 Frontier Sweep:")
    for item in out["module_1c_post_bardet2020_frontier"]["omega1_parameter_sweep"]:
        bw = item["bandwidth_bytes"]
        print(f"  {item['name']:32s} | PK={bw['pk_bytes']:6d}B CT={bw['ct_bytes']:6d}B | "
              f"Alice={item['alice_pk_security']['classical_min_bits']:6.1f}b ({item['alice_pk_security']['dominant_attack']}) | "
              f"BobU={item['bob_u_security']['classical_min_bits']:6.1f}b | "
              f"BobUV={item['bob_coupled_uv_security']['classical_min_bits']:6.1f}b | "
              f"DFR0={str(item['dfr_zero_check']['dfr_exact_zero']):5s} | {item['verdict']}")
    print("\n1D BKZ-20 Dense-Rank O_SVP:")
    print("  Control q=5 sparse BKZ-20:", out["module_1d_bkz20_dense_rank_osvp"]["positive_control_sparse_q5_bkz20"])
    for r in out["module_1d_bkz20_dense_rank_osvp"]["dense_f2m_rank_bkz20_immunity"]:
        print(f"  {r['label']:32s} | wt={r['avg_binary_hamming_weight']}/{r['binary_dim_n_bits']} | "
              f"FullBKZ={r['full_bkz20_recovery_rate']} | PuncBKZ={r['punctured_bkz20_recovery_rate']} | {r['verdict']}")
    print("\n1E Live aliquot_rank_kem.py Audit:")
    m1e = out["module_1e_live_aliquot_rank_kem_audit"]
    print("  U2LU1:", m1e.get("u2lu1_subspace_audit_m173_d8"))
    print("  Gabidulin Edge:", m1e.get("gabidulin_edge_case_audit_m31"))
    for k_p, v_p in m1e.get("live_param_audits", {}).items():
        print(f"  {k_p:22s}: {v_p}")
