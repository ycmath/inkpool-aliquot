#!/usr/bin/env python3
"""Expanded exact integer DP grid for the interleaved complete-heap signature layout.

Expands ``phase5_horizon/analysis/axis5a_interleaved_optimum.py`` to:
1. Exhaustively sweep ALL admissible uniform depth vectors ``(tau, K)`` across
   ``4 <= tau <= 16`` for ``L <= 2^20`` (62 unmerged / 72 merged67 pairs) and
   ``L <= 2^24`` (105 unmerged / 117 merged67 pairs), under BOTH:
     - Unmerged TCitH (`c = 49 B`, `r_bad = 2^tau`, `w in {21, 16} B`, all-zero tuple admitted), and
     - Hardened Merged VOLEitH (`c = 67 B`, `r_bad = 2`, `w in {21, 16} B`, all-zero tuple excluded).
2. Systematically sweep two-depth mixed vectors ``(K_hi^{n_hi}, K_lo^{tau - n_hi})``
   at ``L <= 2^20`` and ``L <= 2^22``:
     - Exhaustive adjacent two-depth (``K_hi = K_lo + 1``, ``1 <= n_hi < tau``) for ``4 <= tau <= 12``,
     - Exhaustive all-gap two-depth (``K_hi >= K_lo + 1``) for ``tau in {6, 7, 8}``,
     - Frontier two-depth (``w_grind > 0`` boundary & ``w_grind = 0`` minimum) for ``13 <= tau <= 16``.
3. Evaluate every search-budget threshold strictly in exact arbitrary-precision integers:
     ``(admitted << 25) >= (1 << (b + w_grind))``
   (NEVER floating-point rounding).

Optimization architecture:
- ``tau in {4, 8, 16}`` (uniform): exact ``Aut(B_{log2 tau})`` vat-partition DP
  paired with Kronecker ``subset_cover`` over the perfect vat tree of depth ``K``.
- ``tau in {5, 6, 7}`` (uniform & two-depth): pure-Python Kronecker generating function
  over the ``O(log L)`` analytic heap spine (for two-depth, prefix ``P_tau`` & suffix ``P_{n_hi}``).
- ``tau in {9..16}`` (general / spine): exact multi-prime RNS-NTT Ranked Subset
  Convolution over 12 NTT-friendly 29-bit primes (exact > 347-bit CRT dynamic range)
  accelerated by Numba (with pure-Python Kronecker fallback when Numba is unavailable).

Usage:
  python -B expanded_dp_grid.py                 # full sweep + cross-checks + JSON output
  python -B expanded_dp_grid.py --verify-only   # recompute and verify against existing JSON
"""

from __future__ import annotations

import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import argparse
from concurrent.futures import ProcessPoolExecutor
import gc
import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
P5_ANALYSIS = REPO / "phase5_horizon" / "analysis"
P6_BLIND = REPO / "phase6_frontier" / "h3_1_blind_2pc"
sys.path.insert(0, str(P5_ANALYSIS))

import axis5a_interleaved_optimum as aio  # noqa: E402

try:
    from numba import njit, prange
    HAS_NUMBA = True
except ImportError:
    HAS_NUMBA = False

OUT_JSON = HERE / "track_7d_dp_results.json"

FIXED_BYTES = 52
SEED_BYTES = 16
SOUNDNESS_BITS = 128
GRIND_BUDGET_LOG2 = 25
UNMERGED_PER_REP = 49
MERGED67_PER_REP = 67

# 12 NTT-friendly 29-bit primes (< 2^29, 1024 | P - 1), product > 2^347.99
NTT_PRIMES: tuple[tuple[int, int], ...] = (
    (536856577, 5),
    (536845313, 3),
    (536823809, 3),
    (536819713, 5),
    (536816641, 19),
    (536813569, 7),
    (536798209, 7),
    (536774657, 3),
    (536767489, 7),
    (536752129, 17),
    (536743937, 3),
    (536736769, 11),
)


# --------------------------------------------------------------------------- Exact arithmetic rules
def unmerged_grind_bits(b_bits: int, tau: int) -> int:
    return max(0, SOUNDNESS_BITS + tau - b_bits)


def merged_grind_bits(b_bits: int) -> int:
    return max(0, SOUNDNESS_BITS + 1 - b_bits)


def budget_met_exact(admitted: int, b_bits: int, w_grind: int) -> bool:
    """Exact integer test: (admitted << 25) >= (1 << (b + w_grind))."""
    return (admitted << GRIND_BUDGET_LOG2) >= (1 << (b_bits + w_grind))


def expected_trials_exact(admitted: int, b_bits: int, w_grind: int) -> Fraction:
    return Fraction(1 << (b_bits + w_grind), admitted)


def sig_bytes_unmerged(tau: int, w_bytes: int, t_open: int) -> int:
    return FIXED_BYTES + tau * (w_bytes + UNMERGED_PER_REP) + SEED_BYTES * t_open


def sig_bytes_merged67(tau: int, w_bytes: int, t_open: int) -> int:
    return FIXED_BYTES + tau * (w_bytes + MERGED67_PER_REP) + SEED_BYTES * t_open


def all_zero_cover_size(k_depths: tuple[int, ...]) -> int:
    labels = aio.leaf_labels(k_depths).tolist()
    n_leaves = len(labels)
    # First leaf of each repetition in interleaved layout:
    # For (K_hi^{n_hi}, K_lo^{tau - n_hi}), vat d=0 is ALWAYS at position 0..tau-1!
    puncs = tuple(labels.index(e) for e in range(len(k_depths)))
    return aio._cover_size(n_leaves, puncs)


def all_zero_cover_size_fast(k_depths: tuple[int, ...]) -> int:
    """Exact cover size of the all-zero tuple (0, ..., 0) in O(tau * log L) without scanning L."""
    n_leaves = sum(1 << k for k in k_depths)
    tau = len(k_depths)
    # In V5Params::leaf_pos(e, 0) = 0 * tau + e = e for all e in 0..tau-1
    return aio._cover_size(n_leaves, tuple(range(tau)))


# --------------------------------------------------------------------------- Backend 1: Aut(B_r) pow2 uniform DP
def _pow2_partition_dp(tau: int) -> dict[tuple[int, int], int]:
    """Exact Aut(B_{log2 tau})-canonicalized vat-partition generating table."""
    assert (tau & (tau - 1)) == 0 and tau >= 2
    log_tau = tau.bit_length() - 1
    canon_cache: dict[tuple[int, int], int] = {}

    def _canon(mask: int, width: int) -> int:
        if width == 1:
            return mask
        key = (mask, width)
        res = canon_cache.get(key)
        if res is not None:
            return res
        half = width >> 1
        lo = _canon(mask & ((1 << half) - 1), half)
        hi = _canon(mask >> half, half)
        if lo > hi:
            lo, hi = hi, lo
        res = lo | (hi << half)
        canon_cache[key] = res
        return res

    c0 = [0] * (1 << tau)
    for m in range(1, 1 << tau):
        cur, cov = m, 0
        for lvl in range(log_tau):
            sz = tau >> (lvl + 1)
            nxt = 0
            for i in range(sz):
                b0 = (cur >> (2 * i)) & 1
                b1 = (cur >> (2 * i + 1)) & 1
                cov += b0 ^ b1
                if b0 | b1:
                    nxt |= 1 << i
            cur = nxt
        c0[m] = cov

    memo: dict[int, dict[tuple[int, int], int]] = {0: {(0, 0): 1}}

    def _solve(mask: int) -> dict[tuple[int, int], int]:
        cm = _canon(mask, tau)
        cached = memo.get(cm)
        if cached is not None:
            return cached
        lsb = cm & -cm
        rem = cm ^ lsb
        res: dict[tuple[int, int], int] = {}
        sub = rem
        while True:
            blk = lsb | sub
            cb = c0[blk]
            for (r_cnt, c_int), cnt in _solve(rem ^ sub).items():
                kp = (r_cnt + 1, c_int + cb)
                res[kp] = res.get(kp, 0) + cnt
            if sub == 0:
                break
            sub = (sub - 1) & rem
        memo[cm] = res
        return res

    return _solve((1 << tau) - 1)


def solve_pow2_uniform_batch(tau: int, ks: list[int], t_cap: int) -> dict[int, list[int]]:
    """Exact cover-size distribution (pdf) for all K in ks when tau is a power of 2."""
    part_dp = _pow2_partition_dp(tau)
    by_r: dict[int, list[tuple[int, int]]] = {}
    for (r_cnt, c_int), cnt_pi in part_dp.items():
        by_r.setdefault(r_cnt, []).append((c_int, cnt_pi * math.factorial(r_cnt)))

    max_k = max(ks)
    width = max_k * tau + 8
    keep = (1 << ((t_cap + 1) * width)) - 1
    z = 1 << width
    polys = [z, 1] + [0] * (tau - 1)
    slot = (1 << width) - 1
    out: dict[int, list[int]] = {}
    k_set = set(ks)

    for k in range(1, max_k + 1):
        child = polys
        polys = [z] + [sum(child[a] * child[s - a] for a in range(s + 1)) & keep for s in range(1, tau + 1)]
        if k in k_set:
            top_pdfs: dict[int, list[int]] = {
                r: [(polys[r] >> (j * width)) & slot for j in range(t_cap + 1)]
                for r in by_r
            }
            pdf = [0] * (t_cap + 1)
            for r, items in by_r.items():
                tr = top_pdfs[r]
                for c_int, w in items:
                    for t in range(c_int, t_cap + 1):
                        pdf[t] += w * tr[t - c_int]
            out[k] = pdf
    return out


# --------------------------------------------------------------------------- Analytic O(log L) heap DAG
def build_analytic_two_depth_tree(tau: int, k_lo: int, k_hi: int, n_hi: int) -> tuple:
    """Build exact O(log L) subtree expression for (K_hi^{n_hi}, K_lo^{tau - n_hi}) or uniform (k_lo == k_hi)."""
    if k_lo == k_hi or n_hi == 0:
        L = tau * (1 << k_lo)
        N_lo = L
        n_hi_eff = tau
    else:
        L = n_hi * (1 << k_hi) + (tau - n_hi) * (1 << k_lo)
        N_lo = tau * (1 << k_lo)
        n_hi_eff = n_hi

    def walk(u: int) -> tuple:
        if u >= L:
            p = u - L
            rep = (p % tau) if p < N_lo else ((p - N_lo) % n_hi_eff)
            return ("L", rep)
        h = (L - 1).bit_length() - u.bit_length()
        if (u << h) < L:
            h += 1
        if ((u + 1) << h) <= 2 * L:
            a = (u << h) - L
            b = ((u + 1) << h) - L
            if b <= N_lo:
                return ("P", tau, h, a % tau)
            if a >= N_lo:
                return ("P", n_hi_eff, h, (a - N_lo) % n_hi_eff)
        return ("I", walk(2 * u), walk(2 * u + 1))

    return walk(1)


def tree_max_heights(tree: tuple) -> dict[int, int]:
    heights: dict[int, int] = {}

    def rec(nd: tuple) -> None:
        if nd[0] == "P":
            _, period, h, _ = nd
            heights[period] = max(heights.get(period, 0), h)
        elif nd[0] == "I":
            rec(nd[1])
            rec(nd[2])

    rec(tree)
    return heights


# --------------------------------------------------------------------------- Backend 2: Kronecker Analytic DAG
def _shift_kronecker_tbl(tbl: dict[int, tuple[int, int]], r: int, period: int, tau: int) -> dict[int, tuple[int, int]]:
    """Cyclically shift labels {0..period-1} by +r mod period inside {0..tau-1}."""
    if r == 0 or period == 1:
        return tbl
    mask_p = (1 << period) - 1
    out: dict[int, tuple[int, int]] = {}
    for m, poly in tbl.items():
        mp = m & mask_p
        shifted = ((mp << r) | (mp >> (period - r))) & mask_p
        out[shifted] = poly
    return out


def _kronecker_merge(
    left: dict[int, tuple[int, int]],
    right: dict[int, tuple[int, int]],
    tau: int,
    t_cap: int,
    width: int,
    is_root: bool,
) -> dict[int, tuple[int, int]]:
    full = (1 << tau) - 1
    out: dict[int, tuple[int, int]] = {}

    def _acc(m: int, poly: tuple[int, int]) -> None:
        held = out.get(m)
        if held is None:
            out[m] = poly
            return
        (la, va), (lb, vb) = (held, poly) if held[0] <= poly[0] else (poly, held)
        out[m] = (la, va + (vb << ((lb - la) * width)))

    for side in (left, right):
        for m, (lo, val) in side.items():
            if lo + 1 <= t_cap and (not is_root or m == full):
                _acc(m, (lo + 1, val))

    if is_root:
        for ml, (lol, vall) in left.items():
            mr = full ^ ml
            rv = right.get(mr)
            if rv is not None:
                lor, valr = rv
                lo = lol + lor
                if lo <= t_cap:
                    val = (vall * valr) & ((1 << ((t_cap - lo + 1) * width)) - 1)
                    _acc(full, (lo, val))
        return out

    right_items = list(right.items())
    for ml, (lol, vall) in left.items():
        for mr, (lor, valr) in right_items:
            if ml & mr:
                continue
            lo = lol + lor
            if lo > t_cap:
                continue
            val = (vall * valr) & ((1 << ((t_cap - lo + 1) * width)) - 1)
            _acc(ml | mr, (lo, val))
    return out


def build_perfect_tables_kronecker(period: int, max_h: int, t_cap: int, width: int) -> dict[int, dict[int, tuple[int, int]]]:
    if period == 1:
        # Single repetition: all 2^h choices have cover size exactly h
        return {h: ({1: (h, 1 << h)} if h <= t_cap else {}) for h in range(max_h + 1)}
    tbls: dict[int, dict[int, tuple[int, int]]] = {0: {1: (0, 1)}}
    for h in range(1, max_h + 1):
        sh = (1 << (h - 1)) % period
        prev = tbls[h - 1]
        tbls[h] = _kronecker_merge(prev, _shift_kronecker_tbl(prev, sh, period, period), period, t_cap, width, False)
    return tbls


def eval_tree_kronecker(
    tree: tuple,
    tau: int,
    t_cap: int,
    width: int,
    p_cache: dict[int, dict[int, dict[int, tuple[int, int]]]],
) -> list[int]:
    full = (1 << tau) - 1
    slot = (1 << width) - 1

    def eval_nd(nd: tuple, is_root: bool) -> dict[int, tuple[int, int]]:
        tag = nd[0]
        if tag == "L":
            return {1 << nd[1]: (0, 1)}
        if tag == "P":
            _, period, h, sh = nd
            return _shift_kronecker_tbl(p_cache[period][h], sh, period, tau)
        tl = eval_nd(nd[1], False)
        tr = eval_nd(nd[2], False)
        return _kronecker_merge(tl, tr, tau, t_cap, width, is_root)

    root_tbl = eval_nd(tree, True)
    lo, val = root_tbl.get(full, (0, 0))
    pdf = [0] * (t_cap + 1)
    for j in range(t_cap - lo + 1):
        pdf[lo + j] = (val >> (j * width)) & slot
    return pdf


# --------------------------------------------------------------------------- Backend 3: Numba RNS-NTT
if HAS_NUMBA:
    @njit(parallel=True)
    def _ntt_2d_shoup(arr: np.ndarray, tw_w: np.ndarray, tw_s: np.ndarray, bitrev: np.ndarray, mod_u64: int, scale_w: int, scale_s: int) -> None:
        n_rows, d_len = arr.shape
        for row in prange(n_rows):
            for i in range(d_len):
                j = bitrev[i]
                if i < j:
                    t = arr[row, i]
                    arr[row, i] = arr[row, j]
                    arr[row, j] = t
            length = 2
            tw_off = 0
            while length <= d_len:
                half = length >> 1
                for i in range(0, d_len, length):
                    for k in range(half):
                        u = np.uint64(arr[row, i + k])
                        x = np.uint64(arr[row, i + k + half])
                        w = tw_w[tw_off + k]
                        ws = tw_s[tw_off + k]
                        q = (x * ws) >> np.uint64(32)
                        v = x * w - q * mod_u64
                        if v >= mod_u64:
                            v -= mod_u64
                        t1 = u + v
                        if t1 >= mod_u64:
                            t1 -= mod_u64
                        t2 = u + mod_u64 - v
                        if t2 >= mod_u64:
                            t2 -= mod_u64
                        arr[row, i + k] = np.uint32(t1)
                        arr[row, i + k + half] = np.uint32(t2)
                tw_off += half
                length <<= 1
            if scale_w != 1:
                for k in range(d_len):
                    x = np.uint64(arr[row, k])
                    q = (x * scale_s) >> np.uint64(32)
                    v = x * scale_w - q * mod_u64
                    if v >= mod_u64:
                        v -= mod_u64
                    arr[row, k] = np.uint32(v)

    @njit(parallel=True)
    def _scatter_and_conv_fused(
        l_ntt: np.ndarray,
        r_ntt: np.ndarray,
        r_rot_map: np.ndarray,
        popc: np.ndarray,
        zl_w: np.ndarray,
        zr_w: np.ndarray,
        out_w: np.ndarray,
        prod_ntt: np.ndarray,
        tau: int,
        mod_u32: int,
        mod_u64: int,
        mu_barrett: int,
    ) -> None:
        n_slots, r_cnt, m_cnt, b_sz = zl_w.shape
        nb = l_ntt.shape[1] // b_sz
        four_mod = np.uint64(4) * mod_u64
        two_mod = np.uint64(2) * mod_u64
        full = m_cnt - 1
        for tid in prange(n_slots):
            zl = zl_w[tid]
            zr = zr_w[tid]
            or_ = out_w[tid]
            for b_idx in range(tid, nb, n_slots):
                d0 = b_idx * b_sz
                for p in range(r_cnt):
                    for m in range(m_cnt):
                        for k in range(b_sz):
                            zl[p, m, k] = np.uint32(0)
                            zr[p, m, k] = np.uint32(0)
                for m in range(1, m_cnt):
                    p = popc[m]
                    if 1 <= p <= r_cnt:
                        for k in range(b_sz):
                            zl[p - 1, m, k] = l_ntt[m, d0 + k]
                    mr = r_rot_map[m]
                    pr = popc[mr]
                    if 1 <= pr <= r_cnt:
                        for k in range(b_sz):
                            zr[pr - 1, mr, k] = r_ntt[m, d0 + k]
                for p in range(r_cnt):
                    for bit in range(tau):
                        step = 1 << bit
                        for base in range(0, m_cnt, step << 1):
                            for j in range(base, base + step):
                                for k in range(b_sz):
                                    v1 = zl[p, j + step, k] + zl[p, j, k]
                                    if v1 >= mod_u32:
                                        v1 -= mod_u32
                                    zl[p, j + step, k] = v1
                                    v2 = zr[p, j + step, k] + zr[p, j, k]
                                    if v2 >= mod_u32:
                                        v2 -= mod_u32
                                    zr[p, j + step, k] = v2
                for ptot in range(2, tau):
                    for m in range(m_cnt):
                        if popc[m] <= ptot:
                            for k in range(b_sz):
                                acc = np.uint64(0)
                                for p1 in range(1, ptot):
                                    acc += np.uint64(zl[p1 - 1, m, k]) * np.uint64(zr[ptot - p1 - 1, m, k])
                                q = ((acc >> np.uint64(30)) * mu_barrett) >> np.uint64(30)
                                rem = acc - q * mod_u64
                                if rem >= four_mod:
                                    rem -= four_mod
                                if rem >= two_mod:
                                    rem -= two_mod
                                if rem >= mod_u64:
                                    rem -= mod_u64
                                or_[m, k] = np.uint32(rem)
                        else:
                            for k in range(b_sz):
                                or_[m, k] = np.uint32(0)
                    for bit in range(tau):
                        step = 1 << bit
                        for base in range(0, m_cnt, step << 1):
                            for j in range(base, base + step):
                                for k in range(b_sz):
                                    a = or_[j + step, k]
                                    b = or_[j, k]
                                    or_[j + step, k] = a - b if a >= b else a + mod_u32 - b
                    for m in range(1, m_cnt):
                        if popc[m] == ptot:
                            for k in range(b_sz):
                                prod_ntt[m, d0 + k] = or_[m, k]
                # ptot == tau: only m == full is needed (direct alternating Mobius sum)
                for k in range(b_sz):
                    acc_e = np.uint64(0)
                    acc_o = np.uint64(0)
                    for m in range(m_cnt):
                        acc = np.uint64(0)
                        for p1 in range(1, tau):
                            acc += np.uint64(zl[p1 - 1, m, k]) * np.uint64(zr[tau - p1 - 1, m, k])
                        q = ((acc >> np.uint64(30)) * mu_barrett) >> np.uint64(30)
                        rem = acc - q * mod_u64
                        if rem >= four_mod:
                            rem -= four_mod
                        if rem >= two_mod:
                            rem -= two_mod
                        if rem >= mod_u64:
                            rem -= mod_u64
                        if ((tau - popc[m]) & 1) == 0:
                            acc_e += rem
                        else:
                            acc_o += rem
                    prod_ntt[full, d0 + k] = np.uint32(((acc_e % mod_u64) + mod_u64 - (acc_o % mod_u64)) % mod_u64)

    @njit(parallel=True)
    def _add_empty_shift(out: np.ndarray, l_tbl: np.ndarray, r_tbl: np.ndarray, rot_map: np.ndarray, t_cap: int, mod_u32: int) -> None:
        m_cnt = out.shape[0]
        for m in prange(1, m_cnt):
            for d in range(t_cap):
                v = out[m, d + 1] + l_tbl[m, d]
                if v >= mod_u32:
                    v -= mod_u32
                out[m, d + 1] = v
        for m in prange(1, m_cnt):
            mr = rot_map[m]
            for d in range(t_cap):
                v = out[mr, d + 1] + r_tbl[m, d]
                if v >= mod_u32:
                    v -= mod_u32
                out[mr, d + 1] = v

    @njit(parallel=True)
    def _sparse_disjoint_acc(
        l_pad: np.ndarray,
        r_nz_pad: np.ndarray,
        r_nz_masks: np.ndarray,
        prod_ntt: np.ndarray,
        col_w: np.ndarray,
        mod_u64: int,
    ) -> None:
        m_cnt, d_len = l_pad.shape
        k_cnt = r_nz_masks.shape[0]
        n_slots = col_w.shape[0]
        for tid in prange(n_slots):
            col = col_w[tid]
            for m_out in range(1 + tid, m_cnt, n_slots):
                for d in range(d_len):
                    col[d] = np.uint64(0)
                hits = 0
                for ir in range(k_cnt):
                    mr = r_nz_masks[ir]
                    if (mr & m_out) == mr and mr != m_out:
                        ml = m_out ^ mr
                        for d in range(d_len):
                            col[d] += np.uint64(l_pad[ml, d]) * np.uint64(r_nz_pad[ir, d])
                        hits += 1
                        if hits == 15:
                            for d in range(d_len):
                                col[d] %= mod_u64
                            hits = 0
                for d in range(d_len):
                    prod_ntt[m_out, d] = np.uint32(col[d] % mod_u64)

    @njit(parallel=True)
    def _root_dot_ntt(l_pad: np.ndarray, r_pad: np.ndarray, rot_map: np.ndarray, acc: np.ndarray, mod_u64: int) -> None:
        m_cnt, d_len = l_pad.shape
        full = m_cnt - 1
        inv_rot = np.empty(m_cnt, dtype=np.int64)
        for m in range(m_cnt):
            inv_rot[rot_map[m]] = m
        for d in prange(d_len):
            s = np.uint64(0)
            for m in range(1, full):
                s += np.uint64(l_pad[m, d]) * np.uint64(r_pad[inv_rot[full ^ m], d])
                if (m & 15) == 15:
                    s %= mod_u64
            acc[0, d] = np.uint32(s % mod_u64)


def _prep_ntt_constants(p: int, g: int, d_len: int) -> tuple:
    log_d = d_len.bit_length() - 1
    tw_w, tw_s, itw_w, itw_s = [], [], [], []
    inv_g = pow(g, p - 2, p)
    for s in range(1, log_d + 1):
        half = 1 << (s - 1)
        wlen = pow(g, (p - 1) // (1 << s), p)
        iwlen = pow(inv_g, (p - 1) // (1 << s), p)
        ws = np.empty(half, dtype=np.uint64)
        ss = np.empty(half, dtype=np.uint64)
        iws = np.empty(half, dtype=np.uint64)
        iss = np.empty(half, dtype=np.uint64)
        w, iw = 1, 1
        for k in range(half):
            ws[k], ss[k] = w, (w << 32) // p
            iws[k], iss[k] = iw, (iw << 32) // p
            w = (w * wlen) % p
            iw = (iw * iwlen) % p
        tw_w.append(ws)
        tw_s.append(ss)
        itw_w.append(iws)
        itw_s.append(iss)
    bitrev = np.zeros(d_len, dtype=np.int64)
    j = 0
    for i in range(1, d_len):
        b = d_len >> 1
        while j & b:
            j ^= b
            b >>= 1
        j ^= b
        bitrev[i] = j
    inv_d = pow(d_len, p - 2, p)
    return (
        np.concatenate(tw_w),
        np.concatenate(tw_s),
        np.concatenate(itw_w),
        np.concatenate(itw_s),
        bitrev,
        inv_d,
        (inv_d << 32) // p,
        (1 << 60) // p,
    )


class RNSEngine:
    """Reusable workspace for RNS-NTT Ranked Subset Convolution at fixed (tau, t_cap, D)."""

    def __init__(self, tau: int, t_cap: int, n_slots: int = 8) -> None:
        self.tau = tau
        self.t_cap = t_cap
        self.d_len = max(8, 1 << (2 * t_cap + 1).bit_length())
        self.m_cnt = 1 << tau
        self.full = self.m_cnt - 1
        self.popc = np.array([m.bit_count() for m in range(self.m_cnt)], dtype=np.int64)
        self.b_sz = 8 if (tau >= 14 or self.d_len < 512) else 16
        if self.b_sz > self.d_len:
            self.b_sz = self.d_len
        self.nb = self.d_len // self.b_sz
        self.n_slots = max(1, min(self.nb, n_slots))
        self.zl_w = np.empty((self.n_slots, tau - 1, self.m_cnt, self.b_sz), dtype=np.uint32)
        self.zr_w = np.empty((self.n_slots, tau - 1, self.m_cnt, self.b_sz), dtype=np.uint32)
        self.out_w = np.empty((self.n_slots, self.m_cnt, self.b_sz), dtype=np.uint32)
        self.l_pad = np.empty((self.m_cnt, self.d_len), dtype=np.uint32)
        self.r_pad = np.empty((self.m_cnt, self.d_len), dtype=np.uint32)
        self.prod_ntt = np.empty((self.m_cnt, self.d_len), dtype=np.uint32)
        self.col_w = np.empty((max(1, n_slots), self.d_len), dtype=np.uint64)
        self.ntt_cache: dict[int, tuple] = {}

    def _ntt_data(self, p: int, g: int) -> tuple:
        res = self.ntt_cache.get(p)
        if res is None:
            res = _prep_ntt_constants(p, g, self.d_len)
            self.ntt_cache[p] = res
        return res

    def _rot_map(self, r_shift: int, period: int) -> np.ndarray:
        if r_shift == 0 or period == 1:
            return np.arange(self.m_cnt, dtype=np.int64)
        mask_p = (1 << period) - 1
        # Only bits 0..period-1 rotate inside period; higher bits (if period < tau) stay unchanged
        arr = np.empty(self.m_cnt, dtype=np.int64)
        for m in range(self.m_cnt):
            mp = m & mask_p
            arr[m] = (m ^ mp) | (((mp << r_shift) | (mp >> (period - r_shift))) & mask_p)
        return arr

    def merge_mod(
        self,
        l_tbl: np.ndarray,
        r_tbl: np.ndarray,
        r_shift: int,
        r_period: int,
        ntt_data: tuple,
        p: int,
        is_root: bool,
    ) -> np.ndarray:
        tw_w, tw_s, itw_w, itw_s, bitrev, inv_d, inv_ds, mu_b = ntt_data
        mod32, mod64 = np.uint32(p), np.uint64(p)
        self.l_pad.fill(0)
        self.l_pad[:, : self.t_cap + 1] = l_tbl
        _ntt_2d_shoup(self.l_pad, tw_w, tw_s, bitrev, mod64, np.uint64(1), np.uint64(0))
        if r_tbl is l_tbl:
            r_pad = self.l_pad
        else:
            self.r_pad.fill(0)
            self.r_pad[:, : self.t_cap + 1] = r_tbl
            _ntt_2d_shoup(self.r_pad, tw_w, tw_s, bitrev, mod64, np.uint64(1), np.uint64(0))
            r_pad = self.r_pad
        rot_map = self._rot_map(r_shift, r_period)
        if is_root:
            acc_u32 = np.zeros((1, self.d_len), dtype=np.uint32)
            _root_dot_ntt(self.l_pad, r_pad, rot_map, acc_u32, mod64)
            _ntt_2d_shoup(acc_u32, itw_w, itw_s, bitrev, mod64, np.uint64(inv_d), np.uint64(inv_ds))
            out_root = acc_u32[0, : self.t_cap + 1].copy()
            # Full mask is invariant under rot_map
            out_root[1:] = (out_root[1:] + l_tbl[self.full, : self.t_cap] + r_tbl[self.full, : self.t_cap]) % p
            return out_root
        self.prod_ntt.fill(0)
        _scatter_and_conv_fused(
            self.l_pad,
            r_pad,
            rot_map,
            self.popc,
            self.zl_w,
            self.zr_w,
            self.out_w,
            self.prod_ntt,
            self.tau,
            mod32,
            mod64,
            np.uint64(mu_b),
        )
        _ntt_2d_shoup(self.prod_ntt, itw_w, itw_s, bitrev, mod64, np.uint64(inv_d), np.uint64(inv_ds))
        out = self.prod_ntt[:, : self.t_cap + 1].copy()
        _add_empty_shift(out, l_tbl, r_tbl, rot_map, self.t_cap, mod32)
        return out

    def sparse_merge_mod(
        self,
        l_tbl: np.ndarray,
        r_tbl: np.ndarray,
        r_shift: int,
        r_period: int,
        ntt_data: tuple,
        p: int,
    ) -> np.ndarray:
        """Exact non-root disjoint subset convolution when r_tbl has <= 127 nonzero rows."""
        tw_w, tw_s, itw_w, itw_s, bitrev, inv_d, inv_ds, _mu_b = ntt_data
        mod32, mod64 = np.uint32(p), np.uint64(p)
        rot_map = self._rot_map(r_shift, r_period)
        nz_orig = np.flatnonzero(r_tbl[1:].any(axis=1)) + 1
        r_nz_masks = rot_map[nz_orig].astype(np.int64)
        self.l_pad.fill(0)
        self.l_pad[:, : self.t_cap + 1] = l_tbl
        _ntt_2d_shoup(self.l_pad, tw_w, tw_s, bitrev, mod64, np.uint64(1), np.uint64(0))
        if len(nz_orig) > 0:
            r_nz_pad = np.zeros((len(nz_orig), self.d_len), dtype=np.uint32)
            r_nz_pad[:, : self.t_cap + 1] = r_tbl[nz_orig]
            _ntt_2d_shoup(r_nz_pad, tw_w, tw_s, bitrev, mod64, np.uint64(1), np.uint64(0))
            _sparse_disjoint_acc(self.l_pad, r_nz_pad, r_nz_masks, self.prod_ntt, self.col_w, mod64)
            _ntt_2d_shoup(self.prod_ntt, itw_w, itw_s, bitrev, mod64, np.uint64(inv_d), np.uint64(inv_ds))
            out = self.prod_ntt[:, : self.t_cap + 1].copy()
        else:
            out = np.zeros((self.m_cnt, self.t_cap + 1), dtype=np.uint32)
        _add_empty_shift(out, l_tbl, r_tbl, rot_map, self.t_cap, mod32)
        return out


def _primes_for_bits(max_b: int) -> list[tuple[int, int]]:
    prod = 1
    used = []
    thresh = 1 << (max_b + 3)
    for p, g in NTT_PRIMES:
        used.append((p, g))
        prod *= p
        if prod > thresh:
            return used
    raise ValueError(f"max_b={max_b} exceeds 12-prime dynamic range")


def _crt_reconstruct(residues: list[tuple[int, np.ndarray]], t_cap: int) -> list[int]:
    mod_prod = 1
    for p, _ in residues:
        mod_prod *= p
    weights = []
    for p, _ in residues:
        mp = mod_prod // p
        inv = pow(mp % p, p - 2, p)
        weights.append((mp * inv) % mod_prod)
    out = [0] * (t_cap + 1)
    for d in range(t_cap + 1):
        val = 0
        for (_, arr), w in zip(residues, weights, strict=True):
            c = int(arr[d])
            if c:
                val += c * w
        out[d] = val % mod_prod
    return out


def _eval_alive_trees(
    alive_trees: list[tuple[Any, tuple]],
    eng: RNSEngine,
    p_mod_tbls: dict[int, dict[int, np.ndarray]],
    ntt_data: tuple[np.ndarray, np.ndarray, np.ndarray, int],
    p: int,
    tau: int,
    t_cap: int,
) -> list[tuple[Any, np.ndarray]]:
    """Evaluate all alive DAG trees under one prime without deleting closed-over variables."""
    ref_cnt: dict[tuple, int] = {}

    def count_sub(nd: tuple, is_root: bool) -> None:
        if nd[0] == "I":
            if not is_root:
                ref_cnt[nd] = ref_cnt.get(nd, 0) + 1
                if ref_cnt[nd] > 1:
                    return
            count_sub(nd[1], False)
            count_sub(nd[2], False)

    for _, tr in alive_trees:
        count_sub(tr, True)

    rem_refs = {nd: c for nd, c in ref_cnt.items() if c >= 2}
    memo: dict[tuple, np.ndarray] = {}

    def nd_supp(nd: tuple) -> int:
        tag = nd[0]
        if tag == "L":
            return 1 << nd[1]
        if tag == "P":
            return (1 << nd[1]) - 1
        return nd_supp(nd[1]) | nd_supp(nd[2])

    def eval_nd(nd: tuple, is_root: bool) -> tuple[np.ndarray, int, int]:
        tag = nd[0]
        if tag == "L":
            arr = np.zeros((eng.m_cnt, t_cap + 1), dtype=np.uint32)
            arr[1 << nd[1], 0] = 1
            return arr, 0, 1
        if tag == "P":
            _, period, h, sh = nd
            tbl = p_mod_tbls[period][h]
            if is_root:
                out_r = tbl[eng.full, :].copy() if period == tau else np.zeros(t_cap + 1, dtype=np.uint32)
                return out_r, 0, tau
            return tbl, sh, period
        if not is_root and nd in memo:
            arr = memo[nd]
            rem_refs[nd] -= 1
            if rem_refs[nd] == 0:
                del memo[nd]
            return arr, 0, tau

        tl, sl, pl = eval_nd(nd[1], False)
        tr_arr, sr, pr = eval_nd(nd[2], False)
        if sl != 0 and pl > 1:
            rot_map = eng._rot_map(sl, pl)
            inv_rot = np.empty_like(rot_map)
            inv_rot[rot_map] = np.arange(eng.m_cnt, dtype=np.int64)
            tl = tl[inv_rot]
        if is_root:
            res = eng.merge_mod(tl, tr_arr, sr, pr, ntt_data, p, True)
        else:
            sl_bits = nd_supp(nd[1]).bit_count()
            sr_bits = nd_supp(nd[2]).bit_count()
            sp_lim = 7 if tau <= 11 else (9 if tau == 12 else (10 if tau == 13 else (11 if tau == 14 else 12)))
            if sr_bits <= sp_lim:
                res = eng.sparse_merge_mod(tl, tr_arr, sr, pr, ntt_data, p)
            elif sl_bits <= sp_lim:
                if sr != 0 and pr > 1:
                    rot_map_r = eng._rot_map(sr, pr)
                    inv_rot_r = np.empty_like(rot_map_r)
                    inv_rot_r[rot_map_r] = np.arange(eng.m_cnt, dtype=np.int64)
                    tr_arr = tr_arr[inv_rot_r]
                res = eng.sparse_merge_mod(tr_arr, tl, 0, 1, ntt_data, p)
            else:
                res = eng.merge_mod(tl, tr_arr, sr, pr, ntt_data, p, False)
        if not is_root and nd in rem_refs:
            rem_refs[nd] -= 1
            if rem_refs[nd] > 0:
                memo[nd] = res
            else:
                del rem_refs[nd]
        return res, 0, tau

    out_list: list[tuple[Any, np.ndarray]] = []
    for key, tr in alive_trees:
        root_res, _, _ = eval_nd(tr, True)
        out_list.append((key, root_res))
    return out_list


def _rns_prime_worker(job: tuple) -> tuple[int, list[tuple[Any, np.ndarray]]]:
    """Compute exact mod-p root vectors for one prime across all alive trees."""
    (p_idx, p, g, tau, t_cap, max_b, small_kronecker, p_heights_all, alive_trees, nt_worker) = job
    import numba
    numba.set_num_threads(nt_worker)

    eng = RNSEngine(tau, t_cap, n_slots=nt_worker)
    ntt_data = eng._ntt_data(p, g)

    # Convert <= 8 period Kronecker tables
    p_mod_tbls: dict[int, dict[int, np.ndarray]] = {}
    width = max_b + 4
    slot = (1 << width) - 1
    for per, hmap in small_kronecker.items():
        m_map: dict[int, np.ndarray] = {}
        for h, tbl in hmap.items():
            arr = np.zeros((eng.m_cnt, t_cap + 1), dtype=np.uint32)
            for m, (lo, val) in tbl.items():
                for j in range(t_cap - lo + 1):
                    arr[m, lo + j] = ((val >> (j * width)) & slot) % p
            m_map[h] = arr
        p_mod_tbls[per] = m_map

    # Build period tables for per > 8 in the smallest matching RNSEngine(per), plus smaller d_len for h <= 7
    for per, mh in p_heights_all.items():
        if per in p_mod_tbls:
            continue
        if per == 1:
            m_map = {}
            for h in range(mh + 1):
                arr = np.zeros((eng.m_cnt, t_cap + 1), dtype=np.uint32)
                if h <= t_cap:
                    arr[1, h] = pow(2, h, p)
                m_map[h] = arr
            p_mod_tbls[per] = m_map
            continue

        sub_eng = eng if per == tau else RNSEngine(per, t_cap, n_slots=nt_worker)
        eng_h6 = RNSEngine(per, min(t_cap, 32), n_slots=nt_worker) if (mh >= 1 and t_cap > 32) else sub_eng
        eng_h11 = RNSEngine(per, min(t_cap, 127), n_slots=nt_worker) if (mh >= 7 and t_cap > 127) else sub_eng

        raw_map: dict[int, np.ndarray] = {}
        base = np.zeros((sub_eng.m_cnt, t_cap + 1), dtype=np.uint32)
        base[1, 0] = 1
        raw_map[0] = base
        for h in range(1, mh + 1):
            sh = (1 << (h - 1)) % per
            # Proven for tau <= 16: h <= 6 has max_deg <= 32; h = 7..11 has max_deg <= 112 <= 127
            if h <= 6 and eng_h6 is not sub_eng:
                c_eng = eng_h6
            elif h <= 11 and per <= 16 and eng_h11 is not sub_eng:
                c_eng = eng_h11
            else:
                c_eng = sub_eng
            c_ntt = c_eng._ntt_data(p, g)
            prev = raw_map[h - 1][:, : c_eng.t_cap + 1]
            res_small = c_eng.merge_mod(prev, prev, sh, per, c_ntt, p, False)
            if c_eng.t_cap < t_cap:
                full_arr = np.zeros((sub_eng.m_cnt, t_cap + 1), dtype=np.uint32)
                full_arr[:, : c_eng.t_cap + 1] = res_small
                raw_map[h] = full_arr
            else:
                raw_map[h] = res_small
        if eng_h6 is not sub_eng:
            del eng_h6
        if eng_h11 is not sub_eng:
            del eng_h11

        if per == tau:
            p_mod_tbls[per] = raw_map
        else:
            m_map = {}
            sub_m = sub_eng.m_cnt
            for h, arr_s in raw_map.items():
                padded = np.zeros((eng.m_cnt, t_cap + 1), dtype=np.uint32)
                padded[:sub_m, :] = arr_s
                m_map[h] = padded
            p_mod_tbls[per] = m_map

    out_list = _eval_alive_trees(alive_trees, eng, p_mod_tbls, ntt_data, p, tau, t_cap)
    del eng, p_mod_tbls
    gc.collect()
    return p_idx, out_list


def solve_trees_batch_rns(
    tau: int,
    trees_with_bits: list[tuple[Any, tuple, int]],  # (key, tree, b_bits)
    t_cap: int,
    pool: ProcessPoolExecutor | None = None,
) -> dict[Any, list[int]]:
    """Compute exact root cover-size distributions for multiple trees sharing the same tau."""
    if not trees_with_bits:
        return {}
    max_b = max(b for _, _, b in trees_with_bits)
    used_primes = _primes_for_bits(max_b)
    if not HAS_NUMBA:
        # Pure-Python Kronecker fallback
        p_heights: dict[int, int] = {}
        for _, tr, _ in trees_with_bits:
            for per, h in tree_max_heights(tr).items():
                p_heights[per] = max(p_heights.get(per, 0), h)
        width = max_b + 4
        p_cache = {per: build_perfect_tables_kronecker(per, mh, t_cap, width) for per, mh in p_heights.items()}
        return {k: eval_tree_kronecker(tr, tau, t_cap, width, p_cache) for k, tr, _ in trees_with_bits}

    # Build small-period tables via Kronecker once (fast for per <= 8)
    p_heights_global: dict[int, int] = {}
    for _, tr, _ in trees_with_bits:
        for per, h in tree_max_heights(tr).items():
            p_heights_global[per] = max(p_heights_global.get(per, 0), h)
    small_kronecker: dict[int, dict[int, dict[int, tuple[int, int]]]] = {}
    for per, mh in p_heights_global.items():
        if per != tau and per <= 8:
            small_kronecker[per] = build_perfect_tables_kronecker(per, mh, t_cap, max_b + 4)

    jobs: list[tuple] = []
    nt_per_worker = 7
    for p_idx, (p, g) in enumerate(used_primes):
        prod_prev = 1
        for pj in range(p_idx):
            prod_prev *= used_primes[pj][0]
        alive_trees = [
            (key, tr)
            for key, tr, b_bits in trees_with_bits
            if not (p_idx > 0 and prod_prev > (1 << (b_bits + 3)))
        ]
        if not alive_trees:
            continue
        p_h_prime: dict[int, int] = {}
        for _, tr in alive_trees:
            for per, h in tree_max_heights(tr).items():
                p_h_prime[per] = max(p_h_prime.get(per, 0), h)
        small_k_prime = {per: small_kronecker[per] for per in p_h_prime if per in small_kronecker}
        jobs.append((p_idx, p, g, tau, t_cap, max_b, small_k_prime, p_h_prime, alive_trees, nt_per_worker))

    residues_by_key: dict[Any, list[tuple[int, np.ndarray]]] = {k: [] for k, _, _ in trees_with_bits}
    if pool is not None and tau >= 9 and len(jobs) >= 2:
        for p_idx, out_list in pool.map(_rns_prime_worker, jobs):
            p = used_primes[p_idx][0]
            for key, root_res in out_list:
                residues_by_key[key].append((p, root_res))
    else:
        for job in jobs:
            p_idx, out_list = _rns_prime_worker(job)
            p = used_primes[p_idx][0]
            for key, root_res in out_list:
                residues_by_key[key].append((p, root_res))

    return {key: _crt_reconstruct(res_list, t_cap) for key, res_list in residues_by_key.items()}


def solve_batch(
    tau: int,
    specs: list[tuple[Any, tuple[int, ...], int]],
    t_cap: int,
    pool: ProcessPoolExecutor | None = None,
) -> dict[Any, list[int]]:
    """Compute exact cover-size pdfs for a list of (key, k_depths, t_cap_unused) with shared tau."""
    if not specs:
        return {}
    uniform_specs = [(key, kd) for key, kd, _ in specs if len(set(kd)) == 1]
    mixed_specs = [(key, kd) for key, kd, _ in specs if len(set(kd)) > 1]
    out: dict[Any, list[int]] = {}

    if uniform_specs:
        if (tau & (tau - 1)) == 0:
            ks = sorted({kd[0] for _, kd in uniform_specs})
            by_k = solve_pow2_uniform_batch(tau, ks, t_cap)
            for key, kd in uniform_specs:
                out[key] = by_k[kd[0]]
        elif tau <= 8:
            max_b = max(sum(kd) for _, kd in uniform_specs)
            width = max_b + 4
            trees = []
            max_h = 0
            for key, kd in uniform_specs:
                tr = build_analytic_two_depth_tree(tau, kd[0], kd[0], tau)
                max_h = max(max_h, tree_max_heights(tr).get(tau, 0))
                trees.append((key, tr))
            p_cache = {tau: build_perfect_tables_kronecker(tau, max_h, t_cap, width)}
            for key, tr in trees:
                out[key] = eval_tree_kronecker(tr, tau, t_cap, width, p_cache)
        else:
            trees_b = [
                (key, build_analytic_two_depth_tree(tau, kd[0], kd[0], tau), sum(kd))
                for key, kd in uniform_specs
            ]
            out.update(solve_trees_batch_rns(tau, trees_b, t_cap, pool=pool))

    if mixed_specs:
        # All mixed specs here are (K_hi^{n_hi}, K_lo^{tau - n_hi})
        if tau <= 8:
            max_b = max(sum(kd) for _, kd in mixed_specs)
            width = max_b + 4
            p_heights: dict[int, int] = {}
            trees = []
            for key, kd in mixed_specs:
                k_lo, k_hi = min(kd), max(kd)
                n_hi = sum(1 for k in kd if k == k_hi)
                assert kd == (k_hi,) * n_hi + (k_lo,) * (tau - n_hi)
                tr = build_analytic_two_depth_tree(tau, k_lo, k_hi, n_hi)
                for per, h in tree_max_heights(tr).items():
                    p_heights[per] = max(p_heights.get(per, 0), h)
                trees.append((key, tr))
            p_cache = {per: build_perfect_tables_kronecker(per, mh, t_cap, width) for per, mh in p_heights.items()}
            for key, tr in trees:
                out[key] = eval_tree_kronecker(tr, tau, t_cap, width, p_cache)
        else:
            trees_b = []
            for key, kd in mixed_specs:
                k_lo, k_hi = min(kd), max(kd)
                n_hi = sum(1 for k in kd if k == k_hi)
                assert kd == (k_hi,) * n_hi + (k_lo,) * (tau - n_hi)
                tr = build_analytic_two_depth_tree(tau, k_lo, k_hi, n_hi)
                trees_b.append((key, tr, sum(kd)))
            out.update(solve_trees_batch_rns(tau, trees_b, t_cap, pool=pool))
    return out


# --------------------------------------------------------------------------- Row evaluation & cross-checks
def evaluate_row(k_depths: tuple[int, ...], pdf: list[int], cov0: int) -> dict[str, Any]:
    tau = len(k_depths)
    b = sum(k_depths)
    leaves = sum(1 << k for k in k_depths)
    cum = list(itertools.accumulate(pdf))

    # Unmerged (all-zero tuple admitted)
    g_unm = unmerged_grind_bits(b, tau)
    unm_admissible = g_unm <= GRIND_BUDGET_LOG2
    unm_row: dict[str, Any] = {"admissible": unm_admissible, "w_grind": g_unm}
    if unm_admissible:
        t_u = next((t for t, c in enumerate(cum) if budget_met_exact(c, b, g_unm)), None)
        if t_u is None or t_u == 0:
            raise ValueError(f"Unmerged t_cap too small for {k_depths}: max_cum={cum[-1]} vs need 2^{b+g_unm-25}")
        at_u, bl_u = cum[t_u], cum[t_u - 1]
        assert budget_met_exact(at_u, b, g_unm) and not budget_met_exact(bl_u, b, g_unm)
        tr_u = expected_trials_exact(at_u, b, g_unm)
        tr_ub = expected_trials_exact(bl_u, b, g_unm)
        unm_row.update({
            "min_t_open": t_u,
            "admitted_at_min_t": str(at_u),
            "admitted_at_min_t_minus_1": str(bl_u),
            "budget_met_at_min_t": True,
            "budget_met_at_min_t_minus_1": False,
            "expected_trials": round(float(tr_u), 2),
            "log2_expected_trials": round(math.log2(tr_u), 6),
            "expected_trials_below": round(float(tr_ub), 2),
            "log2_expected_trials_below": round(math.log2(tr_ub), 6),
            "sig_bytes_w21": sig_bytes_unmerged(tau, 21, t_u),
            "sig_bytes_w16": sig_bytes_unmerged(tau, 16, t_u),
        })

    # Hardened Merged c=67 B (all-zero tuple excluded)
    g_mrg = merged_grind_bits(b)
    # Exact check: even if all 2^b - 1 non-zero tuples were admitted, can budget hold?
    mrg_admissible = g_mrg <= GRIND_BUDGET_LOG2 and (((1 << b) - 1) << GRIND_BUDGET_LOG2) >= (1 << (b + g_mrg))
    mrg_row: dict[str, Any] = {"admissible": mrg_admissible, "w_grind": g_mrg}
    if not mrg_admissible and g_mrg <= GRIND_BUDGET_LOG2:
        mrg_row["inadmissible_reason"] = "excl0_cap_2powb_minus_1_lt_required"
    if mrg_admissible:
        cum_excl0 = [c - (1 if t >= cov0 else 0) for t, c in enumerate(cum)]
        t_m = next((t for t, c in enumerate(cum_excl0) if budget_met_exact(c, b, g_mrg)), None)
        if t_m is None or t_m == 0:
            raise ValueError(f"Merged67 t_cap too small for {k_depths}")
        at_m, bl_m = cum_excl0[t_m], cum_excl0[t_m - 1]
        assert budget_met_exact(at_m, b, g_mrg) and not budget_met_exact(bl_m, b, g_mrg)
        tr_m = expected_trials_exact(at_m, b, g_mrg)
        mrg_row.update({
            "min_t_open": t_m,
            "admitted_excl0_at_min_t": str(at_m),
            "admitted_excl0_at_min_t_minus_1": str(bl_m),
            "budget_met_at_min_t": True,
            "budget_met_at_min_t_minus_1": False,
            "expected_trials": round(float(tr_m), 2),
            "log2_expected_trials": round(math.log2(tr_m), 6),
            "sig_bytes_w21": sig_bytes_merged67(tau, 21, t_m),
            "sig_bytes_w16": sig_bytes_merged67(tau, 16, t_m),
        })

    return {
        "k_depths": list(k_depths),
        "tau": tau,
        "leaves": leaves,
        "challenge_bits": b,
        "rust_b_le_136": b <= 136,
        "all_zero_cover_len": cov0,
        "unmerged": unm_row,
        "merged67": mrg_row,
    }


def run_self_tests() -> dict[str, Any]:
    """Cross-check all DP backends against direct brute-force enumeration and Phase 5 JSON."""
    small_vecs = [
        (2, 2, 2),
        (3, 3),
        (3, 2, 2),
        (2, 2, 2, 2),
        (4, 3, 3),
        (3, 3, 2, 2, 2),
        (3, 3, 3, 3),
        (4, 4, 3, 3),
        (2, 2, 2, 2, 2, 2, 2, 2, 1),
    ]
    for vec in small_vecs:
        brute = aio.enumerated_distribution(vec)
        t_cap = len(brute) - 1
        tau = len(vec)
        width = sum(vec) + 4
        k_lo, k_hi = min(vec), max(vec)
        n_hi = sum(1 for k in vec if k == k_hi)
        tr = build_analytic_two_depth_tree(tau, k_lo, k_hi, n_hi)
        # Test Kronecker backend
        p_h = tree_max_heights(tr)
        p_cache = {per: build_perfect_tables_kronecker(per, mh, t_cap, width) for per, mh in p_h.items()}
        fast_k = eval_tree_kronecker(tr, tau, t_cap, width, p_cache)
        assert fast_k == brute, f"Kronecker mismatch on {vec}"
        # Test Aut pow2 backend on uniform pow2
        if len(set(vec)) == 1 and (tau & (tau - 1)) == 0:
            fast_p2 = solve_pow2_uniform_batch(tau, [vec[0]], t_cap)[vec[0]]
            assert fast_p2 == brute, f"Pow2 Aut mismatch on {vec}"
        # Test RNS-NTT backend on all tau >= 2 vectors
        if HAS_NUMBA:
            fast_rns = solve_trees_batch_rns(tau, [(vec, tr, sum(vec))], t_cap)[vec]
            assert fast_rns == brute, f"RNS-NTT mismatch on {vec}"

    # Verify all 11 existing schedules from phase5_axis5a_interleaved_optimum.json
    p5_json = REPO / "results" / "phase5_axis5a_interleaved_optimum.json"
    with open(p5_json, encoding="utf-8") as fh:
        ref = json.load(fh)
    by_tau: dict[int, list[tuple[Any, tuple[int, ...], int]]] = {}
    for row in ref["rows"]:
        kd = tuple(row["k_depths"])
        by_tau.setdefault(len(kd), []).append((kd, kd, 120))
    for tau, specs in by_tau.items():
        pdfs = solve_batch(tau, specs, 120)
        for kd, _ in [(s[0], s[1]) for s in specs]:
            cum = list(itertools.accumulate(pdfs[kd]))
            r = next(x for x in ref["rows"] if tuple(x["k_depths"]) == kd)
            tm = r["min_t_open"]
            assert str(cum[tm]) == r["admitted_tuples_at_min_t_open"], f"JSON mismatch at {kd} T={tm}"
            assert str(cum[tm - 1]) == r["admitted_tuples_at_min_t_minus_1"] if "admitted_tuples_at_min_t_minus_1" in r else str(cum[tm - 1]) == r["admitted_tuples_at_min_t_open_minus_1"], f"JSON mismatch at {kd} T-1"

    return {
        "brute_force_vectors_checked": [list(v) for v in small_vecs],
        "phase5_json_11_schedules_exact_match": True,
        "numba_rns_ntt_active": HAS_NUMBA,
    }


def cross_check_blind_2pc(uniform_rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Cross-check tractable uniform rows against blind_2pc_proto.py's independent DP."""
    sys.path.insert(0, str(P6_BLIND))
    import blind_2pc_proto as bp  # noqa: E402

    checked: list[dict[str, Any]] = []
    for row in uniform_rows:
        tau = row["tau"]
        k = row["k_depths"][0]
        leaves = row["leaves"]
        unm = row["unmerged"]
        if not unm["admissible"]:
            continue
        t_min = unm["min_t_open"]
        # Tractable filter so verification finishes cleanly (~60s) without hanging on pure-Python FZT:
        #   - tau in {4, 8, 16}: ALL admissible uniform K (via fast Aut(B) _exact_rep_dp_pow2_tau)
        #   - tau in {5, 6}: ALL admissible uniform K (2^tau <= 64)
        #   - tau == 7: K <= 18 (covers L <= 2^20 17^7 and Wave 2 18^7, 2^tau = 128)
        is_pow2 = (tau & (tau - 1)) == 0
        run_it = is_pow2 or (tau in (5, 6)) or (tau == 7 and k <= 18)
        if not run_it:
            continue
        if is_pow2:
            gi_at, ge_at, tot, c0 = bp._exact_rep_dp_pow2_tau(tau, k, t_min)
            gi_bl, ge_bl, _, _ = bp._exact_rep_dp_pow2_tau(tau, k, t_min - 1)
        else:
            gi_at, ge_at, tot, c0 = bp._exact_rep_dp_subtree_general(tau, k, t_min)
            gi_bl, ge_bl, _, _ = bp._exact_rep_dp_subtree_general(tau, k, t_min - 1)
        assert tot == 1 << (tau * k)
        assert c0 == row["all_zero_cover_len"]
        assert str(gi_at) == unm["admitted_at_min_t"], f"bp mismatch at ({tau},{k}) T={t_min}"
        assert str(gi_bl) == unm["admitted_at_min_t_minus_1"], f"bp mismatch at ({tau},{k}) T-1={t_min-1}"
        if row["merged67"]["admissible"]:
            tm_m = row["merged67"]["min_t_open"]
            if tm_m == t_min:
                assert str(ge_at) == row["merged67"]["admitted_excl0_at_min_t"]
        checked.append({"tau": tau, "k": k, "t_min": t_min, "leaves": leaves})

    return {
        "rows_cross_checked_against_blind_2pc_proto": len(checked),
        "all_exact_match": True,
        "checked_pairs": [(c["tau"], c["k"]) for c in checked],
    }


def compute_all(skip_bp: bool = False) -> dict[str, Any]:
    t_start = time.time()
    print("[1/4] Running self-tests (brute-force + Phase 5 11-schedule parity)...", flush=True)
    self_test_info = run_self_tests()
    print(f"      Self-tests PASSED in {time.time() - t_start:.1f}s", flush=True)

    # 1. Exhaustive uniform sweep across 4 <= tau <= 16 for L <= 2^24 (contains all L <= 2^20)
    print("[2/4] Sweeping ALL uniform (tau, K) for 4 <= tau <= 16, L <= 2^24...", flush=True)
    uniform_rows: list[dict[str, Any]] = []
    # 2. Prepare mixed sweep lists beforehand so we can reuse one ProcessPool cleanly
    mixed_vecs_by_tau: dict[int, list[tuple[tuple[int, ...], str]]] = {}
    for tau in range(4, 13):
        seen: set[tuple[int, ...]] = set()
        lst: list[tuple[tuple[int, ...], str]] = []
        for k_lo in range(1, 23):
            k_hi = k_lo + 1
            for n_hi in range(1, tau):
                kd = (k_hi,) * n_hi + (k_lo,) * (tau - n_hi)
                L = sum(1 << k for k in kd)
                b = sum(kd)
                if L <= (1 << 22) and b >= 104:
                    seen.add(kd)
                    lst.append((kd, "adjacent_exhaustive"))
        if tau in (6, 7, 8):
            for k_lo in range(1, 22):
                for k_hi in range(k_lo + 2, 23):
                    for n_hi in range(1, tau):
                        kd = (k_hi,) * n_hi + (k_lo,) * (tau - n_hi)
                        L = sum(1 << k for k in kd)
                        b = sum(kd)
                        if L <= (1 << 22) and b >= 104 and kd not in seen:
                            seen.add(kd)
                            lst.append((kd, "nonadjacent_exhaustive"))
        if lst:
            mixed_vecs_by_tau[tau] = lst
    for tau in range(13, 17):
        lst = []
        target_b_lo = 103 + tau
        target_b_hi = 128 + tau + tau
        for k_lo in range(1, 22):
            k_hi = k_lo + 1
            for n_hi in range(1, tau):
                kd = (k_hi,) * n_hi + (k_lo,) * (tau - n_hi)
                L = sum(1 << k for k in kd)
                b = sum(kd)
                if L <= (1 << 22) and target_b_lo <= b <= target_b_hi:
                    lst.append((kd, "frontier_adjacent"))
        if lst:
            mixed_vecs_by_tau[tau] = lst

    mixed_rows: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=3) as pool:
        for tau in range(4, 17):
            t_tau = time.time()
            k_min = (104 + tau - 1) // tau  # minimal K admissible for Merged67 (also covers Unmerged)
            pairs: list[tuple[Any, tuple[int, ...], int]] = []
            for k in range(k_min, 25):
                if tau * (1 << k) <= (1 << 24):
                    kd = (k,) * tau
                    pairs.append((kd, kd, 0))
            if not pairs:
                continue
            t_cap = 127 if (9 <= tau <= 15) else (290 if tau == 16 else 150)
            pdfs = solve_batch(tau, pairs, t_cap, pool=pool)
            retry_pairs: list[tuple[Any, tuple[int, ...], int]] = []
            temp_rows: dict[tuple[int, ...], dict[str, Any]] = {}
            for kd, _kd2, _ in pairs:
                cov0 = all_zero_cover_size_fast(kd)
                try:
                    temp_rows[kd] = evaluate_row(kd, pdfs[kd], cov0)
                except ValueError:
                    retry_pairs.append((kd, kd, 0))
            if retry_pairs:
                pdfs_r = solve_batch(tau, retry_pairs, 250, pool=pool)
                for kd, _kd2, _ in retry_pairs:
                    cov0 = all_zero_cover_size_fast(kd)
                    temp_rows[kd] = evaluate_row(kd, pdfs_r[kd], cov0)
            for kd, _kd2, _ in pairs:
                uniform_rows.append(temp_rows[kd])
            u_rows_tau = [r for r in uniform_rows if r["tau"] == tau and r["unmerged"]["admissible"]]
            if u_rows_tau:
                best_tau = min(u_rows_tau, key=lambda r: r["unmerged"]["sig_bytes_w21"])
                print(
                    f"      tau={tau:2d}: {len(pairs):2d} pairs ({len(u_rows_tau):2d} unmerged) | "
                    f"best w21={best_tau['unmerged']['sig_bytes_w21']} B @ K={best_tau['k_depths'][0]} "
                    f"(T={best_tau['unmerged']['min_t_open']}) [{time.time() - t_tau:.1f}s]",
                    flush=True,
                )
            else:
                print(f"      tau={tau:2d}: {len(pairs):2d} pairs (merged-only) [{time.time() - t_tau:.1f}s]", flush=True)

    gc.collect()
    print("[3/4] Sweeping systematic two-depth mixed vectors at L <= 2^20 and L <= 2^22...", flush=True)
    with ProcessPoolExecutor(max_workers=3) as pool:
        for tau, lst in sorted(mixed_vecs_by_tau.items()):
            t_tau = time.time()
            if tau >= 9:
                t_cap = 127
            else:
                t_cap = 170
            specs = [(kd, kd, 0) for kd, _ in lst]
            pdfs = solve_batch(tau, specs, t_cap, pool=pool)
            retry_specs = []
            for kd, cat in lst:
                cov0 = all_zero_cover_size_fast(kd)
                try:
                    row = evaluate_row(kd, pdfs[kd], cov0)
                    row["sweep_category"] = cat
                    mixed_rows.append(row)
                except ValueError:
                    retry_specs.append((kd, cat))
            if retry_specs:
                pdfs_retry = solve_batch(tau, [(kd, kd, 0) for kd, _ in retry_specs], 210, pool=pool)
                for kd, cat in retry_specs:
                    cov0 = all_zero_cover_size_fast(kd)
                    row = evaluate_row(kd, pdfs_retry[kd], cov0)
                    row["sweep_category"] = cat
                    mixed_rows.append(row)
            u_m = [r for r in mixed_rows if r["tau"] == tau and r["unmerged"]["admissible"]]
            if u_m:
                bm = min(u_m, key=lambda r: r["unmerged"]["sig_bytes_w21"])
                print(
                    f"      mixed tau={tau:2d}: {len(lst):3d} vecs | best w21={bm['unmerged']['sig_bytes_w21']} B "
                    f"@ {bm['k_depths']} (L={bm['leaves']:,}, T={bm['unmerged']['min_t_open']}) [{time.time() - t_tau:.1f}s]",
                    flush=True,
                )

    # 3. Cross-check against blind_2pc_proto.py
    if skip_bp:
        bp_check = {"skipped": True}
    else:
        print("[4/4] Cross-checking tractable uniform rows against blind_2pc_proto.py...", flush=True)
        t_bp = time.time()
        bp_check = cross_check_blind_2pc(uniform_rows)
        print(
            f"      blind_2pc_proto cross-check PASSED ({bp_check['rows_cross_checked_against_blind_2pc_proto']} rows) in {time.time() - t_bp:.1f}s",
            flush=True,
        )

    # 4. Aggregate summaries
    def summarize_optimum(rows: list[dict[str, Any]], max_l: int, engine: str, w_key: str) -> dict[str, Any] | None:
        admitted = [r for r in rows if r["leaves"] <= max_l and r[engine]["admissible"]]
        if not admitted:
            return None
        best = min(admitted, key=lambda r: (r[engine][w_key], r["leaves"]))
        bval = best[engine][w_key]
        tied = [r["k_depths"] for r in admitted if r[engine][w_key] == bval]
        return {
            "min_sig_bytes": bval,
            "best_k_depths": best["k_depths"],
            "tau": best["tau"],
            "leaves": best["leaves"],
            "w_grind": best[engine]["w_grind"],
            "min_t_open": best[engine]["min_t_open"],
            "expected_trials": best[engine]["expected_trials"],
            "all_attaining_vectors": tied,
        }

    all_rows = uniform_rows + mixed_rows
    summaries = {
        "uniform_counts": {
            "unmerged_L_le_2pow20": sum(1 for r in uniform_rows if r["leaves"] <= (1 << 20) and r["unmerged"]["admissible"]),
            "unmerged_L_le_2pow24": sum(1 for r in uniform_rows if r["leaves"] <= (1 << 24) and r["unmerged"]["admissible"]),
            "merged67_L_le_2pow20": sum(1 for r in uniform_rows if r["leaves"] <= (1 << 20) and r["merged67"]["admissible"]),
            "merged67_L_le_2pow24": sum(1 for r in uniform_rows if r["leaves"] <= (1 << 24) and r["merged67"]["admissible"]),
        },
        "mixed_counts": {
            "total_evaluated": len(mixed_rows),
            "unmerged_L_le_2pow20": sum(1 for r in mixed_rows if r["leaves"] <= (1 << 20) and r["unmerged"]["admissible"]),
            "unmerged_L_le_2pow22": sum(1 for r in mixed_rows if r["leaves"] <= (1 << 22) and r["unmerged"]["admissible"]),
        },
        "optima_uniform_unmerged_w21": {
            f"L_le_2pow{e}": summarize_optimum(uniform_rows, 1 << e, "unmerged", "sig_bytes_w21")
            for e in (20, 22, 24)
        },
        "optima_uniform_unmerged_w16": {
            f"L_le_2pow{e}": summarize_optimum(uniform_rows, 1 << e, "unmerged", "sig_bytes_w16")
            for e in (20, 22, 24)
        },
        "optima_uniform_merged67_w21": {
            f"L_le_2pow{e}": summarize_optimum(uniform_rows, 1 << e, "merged67", "sig_bytes_w21")
            for e in (20, 22, 24)
        },
        "optima_uniform_merged67_w16": {
            f"L_le_2pow{e}": summarize_optimum(uniform_rows, 1 << e, "merged67", "sig_bytes_w16")
            for e in (20, 22, 24)
        },
        "optima_all_combined_unmerged_w21": {
            f"L_le_2pow{e}": summarize_optimum(all_rows, 1 << e, "unmerged", "sig_bytes_w21")
            for e in (20, 22, 24)
        },
        "optima_all_combined_unmerged_w16": {
            f"L_le_2pow{e}": summarize_optimum(all_rows, 1 << e, "unmerged", "sig_bytes_w16")
            for e in (20, 22, 24)
        },
        "optima_all_combined_merged67_w21": {
            f"L_le_2pow{e}": summarize_optimum(all_rows, 1 << e, "merged67", "sig_bytes_w21")
            for e in (20, 22, 24)
        },
        "optima_all_combined_merged67_w16": {
            f"L_le_2pow{e}": summarize_optimum(all_rows, 1 << e, "merged67", "sig_bytes_w16")
            for e in (20, 22, 24)
        },
    }

    return {
        "schema_version": "7D-expanded-dp-grid-1.0",
        "exact_integer_rule": "(admitted << 25) >= (1 << (b + w_grind))",
        "self_tests": self_test_info,
        "blind_2pc_cross_check": bp_check,
        "summaries": summaries,
        "uniform_rows": uniform_rows,
        "mixed_rows": mixed_rows,
        "wall_seconds": round(time.time() - t_start, 2),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--verify-only", action="store_true", help="Recompute and compare against track_7d_dp_results.json")
    ap.add_argument("--skip-bp", action="store_true", help="Skip blind_2pc_proto import cross-check")
    args = ap.parse_args()

    data = compute_all(skip_bp=args.skip_bp)
    text = json.dumps(data, indent=2, ensure_ascii=True) + "\n"
    if args.verify_only:
        if not OUT_JSON.exists():
            print(f"[FAIL] {OUT_JSON} does not exist")
            return 1
        old = json.loads(OUT_JSON.read_text(encoding="utf-8"))
        for k in ("summaries", "uniform_rows", "mixed_rows"):
            if old.get(k) != data.get(k):
                print(f"[FAIL] Mismatch in {k} vs {OUT_JSON.name}")
                return 1
        print(f"[PASS] {OUT_JSON.name} verified exact across all uniform & mixed rows")
        return 0

    with open(OUT_JSON, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    print(f"[WROTE] {OUT_JSON} ({len(text.encode('utf-8'))} LF bytes) in {data['wall_seconds']}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
