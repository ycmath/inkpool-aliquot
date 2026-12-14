#!/usr/bin/env python3
"""OP 5 Layout Comparison & Gap Investigation: Exact DP across Leaf-to-Repetition Layouts.

Compares exact cover-size generating functions on the SAME (L, tau) across:
  1. interleaved          : d * tau + e (round-robin balanced)
  2. contiguous_block     : each repetition e owns a contiguous run of 2^{K_e} leaves
  3. bitrev_of_interleaved: bit-reversal rank permutation applied to interleaved labels
  4. bitrev_of_contiguous : bit-reversal rank permutation applied to contiguous labels
  5. vat_local_bitrev     : bit-reversal of repetition-local index d inside interleaved vats
  6. clustered_pair_block : repetitions paired {0,1}, {2,3}, ... in contiguous 2^{K+1} blocks
  7. clustered_pair_stride2: [0,0, 1,1, 2,2, ...] stride-2 periodic pairing
  8. hybrid_2group        : 2 contiguous macro-groups interleaved internally
  9. twisted_xor_vat      : (for pow2 tau) XOR-twisted rainbow vats (e ^ (d % tau))

Also:
  - Cross-checks all layouts against direct brute-force enumeration on small trees.
  - Exhaustively evaluates all 5,775 balanced 3-partitions of L=12 ((2,2,2)) up to
    color permutation, verifying that interleaved attains the global partition optimum.
  - Quantifies random-partition expectation E_P[admitted] via exact subset counting
    M_{L,tau}(T) * (tau! * prod L_e / falling(L, tau)) to decompose the 154 B floor gap.
  - Quantifies unpadded variable-length cover encoding expected savings vs fixed-size
    constraints under Invariant I3.
"""

from __future__ import annotations

import itertools
import json
import math
import random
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
sys.path.insert(0, str(P5_ANALYSIS))
sys.path.insert(0, str(HERE))

import axis5a_interleaved_optimum as aio  # noqa: E402
import expanded_dp_grid as edp  # noqa: E402

OUT_LAYOUT_JSON = HERE / "track_7d_layout_results.json"


# --------------------------------------------------------------------------- Layout generators
def bitrev_rank_perm(n: int) -> np.ndarray:
    """Permutation ordering leaf indices 0..n-1 by w-bit reversal where w = ceil(log2 n)."""
    if n <= 1:
        return np.arange(n, dtype=np.int64)
    w = (n - 1).bit_length()
    idx = np.arange(n, dtype=np.int64)
    rev = np.zeros(n, dtype=np.int64)
    for b in range(w):
        rev = (rev << 1) | ((idx >> b) & 1)
    return np.argsort(rev, kind="mergesort")


def make_layout_labels(k_depths: tuple[int, ...], layout: str) -> np.ndarray:
    """Return length-L int64 repetition-label array for the specified layout."""
    tau = len(k_depths)
    L = sum(1 << k for k in k_depths)

    if layout == "interleaved":
        return aio.leaf_labels(k_depths)

    if layout == "contiguous_block":
        return np.concatenate([np.full(1 << k, e, dtype=np.int64) for e, k in enumerate(k_depths)])

    if layout == "bitrev_of_interleaved":
        return aio.leaf_labels(k_depths)[bitrev_rank_perm(L)]

    if layout == "bitrev_of_contiguous":
        contig = np.concatenate([np.full(1 << k, e, dtype=np.int64) for e, k in enumerate(k_depths)])
        return contig[bitrev_rank_perm(L)]

    if layout == "vat_local_bitrev":
        # Reindex vat index d within the interleaved prefix/suffix by bit-reversal
        inter = aio.leaf_labels(k_depths)
        k_lo, k_hi = min(k_depths), max(k_depths)
        n_lo = 1 << k_lo
        head_len = tau * n_lo
        head = inter[:head_len].reshape(n_lo, tau)[bitrev_rank_perm(n_lo)].reshape(-1)
        if k_lo == k_hi:
            return head
        n_hi = sum(1 for k in k_depths if k == k_hi)
        tail_cnt = (1 << k_hi) - n_lo
        tail = inter[head_len:].reshape(tail_cnt, n_hi)[bitrev_rank_perm(tail_cnt)].reshape(-1)
        return np.concatenate([head, tail])

    if layout == "clustered_pair_block":
        # Group repetitions into pairs {0,1}, {2,3}, ..., each pair owns one contiguous block
        chunks: list[np.ndarray] = []
        for i in range(0, tau, 2):
            reps = list(range(i, min(i + 2, tau)))
            sub_depths = tuple(k_depths[r] for r in reps)
            sub_lab = aio.leaf_labels(sub_depths)
            chunks.append(np.array(reps, dtype=np.int64)[sub_lab])
        return np.concatenate(chunks)

    if layout == "clustered_pair_stride2":
        # Two consecutive leaves per repetition inside each round-robin vat
        k_lo = min(k_depths)
        n_lo = 1 << k_lo
        if k_lo < 1:
            return aio.leaf_labels(k_depths)
        # Head: n_lo // 2 blocks, each containing two consecutive leaves per rep [0,0,1,1,...,tau-1,tau-1]
        base = np.repeat(np.arange(tau, dtype=np.int64), 2)
        head = np.tile(base, n_lo // 2)
        if len(set(k_depths)) == 1:
            return head
        deep = np.array([e for e, k in enumerate(k_depths) if k > k_lo], dtype=np.int64)
        rem_per_rep = (1 << max(k_depths)) - n_lo
        if rem_per_rep % 2 == 1:
            return np.concatenate([head, np.tile(deep, rem_per_rep)])
        tail_base = np.repeat(deep, 2)
        tail = np.tile(tail_base, rem_per_rep // 2)
        return np.concatenate([head, tail])

    if layout == "hybrid_2group":
        # Split tau repetitions into two contiguous macro-groups, interleaved within each group
        mid = tau // 2
        g0 = list(range(mid))
        g1 = list(range(mid, tau))
        l0 = np.array(g0, dtype=np.int64)[aio.leaf_labels(tuple(k_depths[r] for r in g0))]
        l1 = np.array(g1, dtype=np.int64)[aio.leaf_labels(tuple(k_depths[r] for r in g1))]
        return np.concatenate([l0, l1])

    if layout == "twisted_xor_vat":
        assert (tau & (tau - 1)) == 0 and len(set(k_depths)) == 1
        idx = np.arange(L, dtype=np.int64)
        d = idx // tau
        e = idx % tau
        return e ^ (d % tau)

    raise ValueError(f"Unknown layout: {layout}")


# --------------------------------------------------------------------------- Exact DAG DP for arbitrary labels
def eval_labels_exact_dp(labels: np.ndarray, tau: int, b_bits: int, t_cap: int) -> tuple[list[int], int, int]:
    """Compute exact cover-size pdf[0..t_cap], cov_all_zero, and unique shape count for any label array."""
    root, shapes = aio.heap_shapes(labels)
    n_shapes = len(shapes)
    n_leaves = len(labels)
    puncs0 = tuple(int(np.argmax(labels == e)) for e in range(tau))
    cov0 = aio._cover_size(n_leaves, puncs0)
    full = (1 << tau) - 1

    if tau <= 8 or not edp.HAS_NUMBA:
        width = b_bits + 4
        slot = (1 << width) - 1
        tables: list[dict[int, tuple[int, int]]] = []
        for idx, sh in enumerate(shapes):
            if sh is None:
                tables.append({1 << idx: (0, 1)})
                continue
            out = edp._kronecker_merge(tables[sh[0]], tables[sh[1]], tau, t_cap, width, is_root=(idx == root))
            tables.append(out)
        lo, val = tables[root].get(full, (0, 0))
        pdf = [0] * (t_cap + 1)
        for j in range(t_cap - lo + 1):
            pdf[lo + j] = (val >> (j * width)) & slot
        return pdf, cov0, n_shapes

    # RNS-NTT Ranked Subset Convolution DAG evaluation for tau >= 9
    import numba
    numba.set_num_threads(8)
    primes = edp._primes_for_bits(b_bits)
    eng = edp.RNSEngine(tau, t_cap, n_slots=8)
    uses = [0] * n_shapes
    supp = [0] * n_shapes
    for idx, sh in enumerate(shapes):
        if sh is None:
            supp[idx] = 1 << idx
        else:
            supp[idx] = supp[sh[0]] | supp[sh[1]]
            uses[sh[0]] += 1
            uses[sh[1]] += 1

    residues: list[tuple[int, np.ndarray]] = []
    for p, g in primes:
        ntt_data = eng._ntt_data(p, g)
        tbls: dict[int, np.ndarray] = {}
        rem_uses = list(uses)
        for idx, sh in enumerate(shapes):
            if sh is None:
                arr = np.zeros((eng.m_cnt, t_cap + 1), dtype=np.uint32)
                arr[1 << idx, 0] = 1
                tbls[idx] = arr
            else:
                li, ri = sh
                tl, tr = tbls[li], tbls[ri]
                is_rt = idx == root
                if is_rt:
                    res = eng.merge_mod(tl, tr, 0, 1, ntt_data, p, True)
                elif supp[ri].bit_count() <= 7:
                    res = eng.sparse_merge_mod(tl, tr, 0, 1, ntt_data, p)
                elif supp[li].bit_count() <= 7:
                    res = eng.sparse_merge_mod(tr, tl, 0, 1, ntt_data, p)
                else:
                    res = eng.merge_mod(tl, tr, 0, 1, ntt_data, p, False)
                rem_uses[li] -= 1
                if rem_uses[li] == 0:
                    del tbls[li]
                rem_uses[ri] -= 1
                if rem_uses[ri] == 0:
                    del tbls[ri]
                if is_rt:
                    residues.append((p, res))
                else:
                    tbls[idx] = res
    return edp._crt_reconstruct(residues, t_cap), cov0, n_shapes


def enumerated_distribution_labels(labels: np.ndarray, tau: int) -> list[int]:
    """Direct brute-force cover distribution over all valid hidden-leaf tuples for arbitrary labels."""
    lbl_list = labels.tolist()
    n_leaves = len(lbl_list)
    owned = [[p for p, lab in enumerate(lbl_list) if lab == e] for e in range(tau)]
    max_t = sum(len(o).bit_length() - 1 for o in owned) + tau + 2
    out = [0] * max_t
    for hidden in itertools.product(*owned):
        c = aio._cover_size(n_leaves, hidden)
        if c >= len(out):
            out.extend([0] * (c - len(out) + 1))
        out[c] += 1
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


# --------------------------------------------------------------------------- Closed-form contiguous proof check
def analytic_contiguous_pdf_uniform(tau: int, k: int, t_cap: int) -> list[int]:
    """For uniform (tau, K) contiguous/block, every tuple has deterministic cover tau*K."""
    pdf = [0] * (t_cap + 1)
    t_exact = tau * k
    if t_exact <= t_cap:
        pdf[t_exact] = 1 << (tau * k)
    return pdf


# --------------------------------------------------------------------------- Exhaustive small-tree & Gap checks
def exhaustive_partition_check_2_2_2() -> dict[str, Any]:
    """Test ALL 5,775 balanced 3-partitions of L=12 ((2,2,2)) up to S_3 color relabeling."""
    k_depths = (2, 2, 2)
    tau = 3
    b_bits = 6
    n_leaves = 12
    # Enumerate unordered 3-partitions with parts of size 4, canonically ordered by min element
    rest = list(range(1, n_leaves))
    best_t4 = -1
    best_t5 = -1
    inter_t4 = 0
    inter_t5 = 0
    count_partitions = 0
    attaining_max_t4 = 0
    attaining_max_t5 = 0
    sample_t4_hist: dict[int, int] = {}

    inter_labels = aio.leaf_labels(k_depths)
    inter_pdf, _, _ = eval_labels_exact_dp(inter_labels, tau, b_bits, 8)
    inter_cum = list(itertools.accumulate(inter_pdf))
    inter_t4, inter_t5, inter_t3 = inter_cum[4], inter_cum[5], inter_cum[3]

    # Precompute bitmask DP? Direct enumeration of partitions is 5,775 iterations * 64 tuples?
    # Wait: computing 5,775 partitions via heap_shapes + Kronecker is faster! Wait: 64 tuples * heap _cover_size
    # or even faster: precompute cov(i, j, k) table for all 220 triples!
    from itertools import combinations
    cov_triple = {}
    for a, b, c in combinations(range(n_leaves), 3):
        cov_triple[(a, b, c)] = aio._cover_size(n_leaves, (a, b, c))

    for p0_tail in combinations(rest, 3):
        p0 = (0, *p0_tail)
        rem1 = [x for x in range(1, n_leaves) if x not in p0_tail]
        m1 = rem1[0]
        for p1_tail in combinations(rem1[1:], 3):
            p1 = (m1, *p1_tail)
            p2 = tuple(x for x in rem1[1:] if x not in p1_tail)
            count_partitions += 1
            c3 = c4 = c5 = 0
            for a in p0:
                for b in p1:
                    for c in p2:
                        if a < b:
                            t3 = (a, b, c) if b < c else ((a, c, b) if a < c else (c, a, b))
                        else:
                            t3 = (b, a, c) if a < c else ((b, c, a) if b < c else (c, b, a))
                        cv = cov_triple[t3]
                        if cv <= 3:
                            c3 += 1
                        if cv <= 4:
                            c4 += 1
                        if cv <= 5:
                            c5 += 1
            sample_t4_hist[c4] = sample_t4_hist.get(c4, 0) + 1
            if c4 > best_t4:
                best_t4 = c4
                attaining_max_t4 = 1
            elif c4 == best_t4:
                attaining_max_t4 += 1
            if c5 > best_t5:
                best_t5 = c5
                attaining_max_t5 = 1
            elif c5 == best_t5:
                attaining_max_t5 += 1

    # Compare contiguous partition on (2,2,2)
    contig_pdf = analytic_contiguous_pdf_uniform(3, 2, 8)
    return {
        "k_depths": list(k_depths),
        "total_distinct_balanced_partitions": count_partitions,
        "interleaved_cum_at_3_4_5": [inter_t3, inter_t4, inter_t5],
        "global_max_admitted_T4": best_t4,
        "global_max_admitted_T5": best_t5,
        "partitions_attaining_max_T4": attaining_max_t4,
        "partitions_attaining_max_T5": attaining_max_t5,
        "interleaved_is_global_max_T4": inter_t4 == best_t4,
        "interleaved_is_global_max_T5": inter_t5 == best_t5,
        "contiguous_cum_at_5_and_6": [sum(contig_pdf[:6]), sum(contig_pdf[:7])],
    }


def random_partition_sample_2_2_2_2(n_samples: int = 1000, seed: int = 7) -> dict[str, Any]:
    """Compare interleaved vs random balanced partitions on (2,2,2,2) (L=16, tau=4)."""
    k_depths = (2, 2, 2, 2)
    tau, b = 4, 8
    inter_pdf, _, _ = eval_labels_exact_dp(make_layout_labels(k_depths, "interleaved"), tau, b, 10)
    inter_cum = list(itertools.accumulate(inter_pdf))
    rng = random.Random(seed)
    base = [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]
    best_t4 = inter_cum[4]
    best_t5 = inter_cum[5]
    best_t6 = inter_cum[6]
    sum_t4 = sum_t5 = sum_t6 = 0
    beat_inter_t5 = 0
    for _ in range(n_samples):
        rng.shuffle(base)
        pdf, _, _ = eval_labels_exact_dp(np.array(base, dtype=np.int64), tau, b, 10)
        cm = list(itertools.accumulate(pdf))
        sum_t4 += cm[4]
        sum_t5 += cm[5]
        sum_t6 += cm[6]
        best_t4 = max(best_t4, cm[4])
        best_t5 = max(best_t5, cm[5])
        best_t6 = max(best_t6, cm[6])
        if cm[5] > inter_cum[5]:
            beat_inter_t5 += 1
    # Exact analytic random-partition average at T=4, 5, 6 from M_{16,4}(T)
    m_all = aio.subset_cover_cumulative(4, 4, 10)
    # Fraction of 4-subsets hitting all 4 balanced parts: 4! * 4^4 / falling(16,4)
    p_hit = (math.factorial(4) * (4**4)) / math.perm(16, 4)
    return {
        "k_depths": list(k_depths),
        "n_random_samples": n_samples,
        "interleaved_cum_T4_5_6": [inter_cum[4], inter_cum[5], inter_cum[6]],
        "sample_mean_cum_T4_5_6": [round(sum_t4 / n_samples, 2), round(sum_t5 / n_samples, 2), round(sum_t6 / n_samples, 2)],
        "analytic_exact_random_mean_T4_5_6": [round(m_all[4] * p_hit, 2), round(m_all[5] * p_hit, 2), round(m_all[6] * p_hit, 2)],
        "sample_max_T4_5_6": [best_t4, best_t5, best_t6],
        "random_samples_beating_interleaved_at_T5": beat_inter_t5,
    }


def evaluate_layout_row(
    k_depths: tuple[int, ...],
    layout: str,
    pdf: list[int],
    cov0: int,
    n_shapes: int,
) -> dict[str, Any]:
    tau = len(k_depths)
    b = sum(k_depths)
    cum = list(itertools.accumulate(pdf))
    g_unm = edp.unmerged_grind_bits(b, tau)
    assert g_unm <= 25
    t_open = next(t for t, c in enumerate(cum) if edp.budget_met_exact(c, b, g_unm))
    admitted = cum[t_open]
    trials = float(edp.expected_trials_exact(admitted, b, g_unm))
    # Variable-length expected cover size conditioned on cov <= t_open
    weighted_cov = sum(t * c for t, c in enumerate(pdf[: t_open + 1]))
    exp_cov_frac = Fraction(weighted_cov, admitted)
    exp_saved_seeds = t_open - float(exp_cov_frac)
    exp_saved_bytes = 16.0 * exp_saved_seeds
    sig_w21 = edp.sig_bytes_unmerged(tau, 21, t_open)
    sig_w16 = edp.sig_bytes_unmerged(tau, 16, t_open)
    return {
        "k_depths": list(k_depths),
        "tau": tau,
        "leaves": sum(1 << k for k in k_depths),
        "layout": layout,
        "unique_heap_shapes": n_shapes,
        "all_zero_cover_len": cov0,
        "w_grind": g_unm,
        "min_t_open": t_open,
        "sig_bytes_w21": sig_w21,
        "sig_bytes_w16": sig_w16,
        "admitted_at_min_t": str(admitted),
        "expected_trials": round(trials, 2),
        "expected_cov_conditional": round(float(exp_cov_frac), 4),
        "expected_varlen_saved_seeds": round(exp_saved_seeds, 4),
        "expected_varlen_saved_bytes": round(exp_saved_bytes, 2),
        "expected_varlen_sig_w21": round(sig_w21 - exp_saved_bytes, 2),
    }


def gap_decomposition_L2pow20() -> dict[str, Any]:
    """Decompose the 154 B (7,17) and 160 B (8,17) gaps vs 1,988 B universal floor at L<=2^20."""
    # Exact unrestricted subset count M_{2^20, 8}(T) for T = 80..105
    m_tbl = aio.subset_cover_cumulative(20, 8, 105)
    # Interleaved (8, 17)
    inter_pdf = edp.solve_pow2_uniform_batch(8, [17], 110)[17]
    inter_cum = list(itertools.accumulate(inter_pdf))
    # Random partition expectation for balanced (8, 17) inside L=2^20:
    # Exact fraction = 8! * (2^17)^8 / falling(2^20, 8)
    L = 1 << 20
    denom_falling = 1
    for i in range(8):
        denom_falling *= (L - i)
    num_part = math.factorial(8) * (1 << 136)
    p_part_frac = Fraction(num_part, denom_falling)
    # Required M threshold for random balanced partition expectation to meet 2^111:
    # E_P[admitted(T)] = M_{2^20,8}(T) * p_part >= 2^111
    rand_t_open = next(t for t in range(86, 106) if Fraction(m_tbl[t]) * p_part_frac >= (1 << 111))

    # Also evaluate tau=7 at L=2^20 unrestricted M_{2^20, 7}(T) vs 2^110 threshold
    m7_tbl = aio.subset_cover_cumulative(20, 7, 105)
    t7_unrestricted = next(t for t, c in enumerate(m7_tbl) if c >= (1 << 110))
    sig_tau7_floor_at_2pow20 = edp.sig_bytes_unmerged(7, 21, t7_unrestricted)

    exp_admitted_at_t86 = Fraction(m_tbl[86]) * p_part_frac
    expected_admitted_at_t86_log2 = math.log2(float(exp_admitted_at_t86))
    log2_inter86_over_expected_rand86 = math.log2(float(Fraction(inter_cum[86], 1) / exp_admitted_at_t86))

    return {
        "universal_floor_tau8_T86": 1988,
        "universal_floor_tau8_M_at_86": str(m_tbl[86]),
        "tau7_unrestricted_L2pow20_min_T": t7_unrestricted,
        "tau7_unrestricted_L2pow20_sig_w21": sig_tau7_floor_at_2pow20,
        "random_balanced_partition_tau8": {
            "collision_free_prob_approx": round(float(p_part_frac), 8),
            "log2_penalty_bits": round(-math.log2(float(p_part_frac)), 4),
            "expected_admitted_at_T86_log2": expected_admitted_at_t86_log2,
            "log2_inter86_over_expected_rand86": log2_inter86_over_expected_rand86,
            "min_T_for_expected_admitted_ge_2pow111": rand_t_open,
            "sig_bytes_w21_at_random_expected_T": edp.sig_bytes_unmerged(8, 21, rand_t_open),
        },
        "interleaved_tau8_L2pow20": {
            "min_t_open": 96,
            "admitted_at_96": str(inter_cum[96]),
            "admitted_at_86": str(inter_cum[86]),
            "log2_deficit_at_86_vs_2pow111": round(111.0 - math.log2(inter_cum[86]), 4),
            "sig_bytes_w21": edp.sig_bytes_unmerged(8, 21, 96),
            "gap_vs_1988_bytes": edp.sig_bytes_unmerged(8, 21, 96) - 1988,
        },
        "contiguous_tau8_L2pow20": {
            "min_t_open": 136,
            "sig_bytes_w21": edp.sig_bytes_unmerged(8, 21, 136),
            "gap_vs_1988_bytes": edp.sig_bytes_unmerged(8, 21, 136) - 1988,
            "penalty_vs_interleaved_bytes": edp.sig_bytes_unmerged(8, 21, 136) - edp.sig_bytes_unmerged(8, 21, 96),
        },
    }


def run_all() -> dict[str, Any]:
    t0 = time.time()
    print("[1/4] Verifying all 8 layout generators against brute-force enumeration...", flush=True)
    small_vecs = [(2, 2, 2), (3, 3), (3, 2, 2), (2, 2, 2, 2), (4, 3, 3)]
    all_layouts_small = [
        "interleaved",
        "contiguous_block",
        "bitrev_of_interleaved",
        "bitrev_of_contiguous",
        "vat_local_bitrev",
        "clustered_pair_block",
        "clustered_pair_stride2",
        "hybrid_2group",
    ]
    bf_checks = 0
    for vec in small_vecs:
        tau = len(vec)
        b = sum(vec)
        for lay in all_layouts_small:
            lab = make_layout_labels(vec, lay)
            assert [int(np.sum(lab == e)) for e in range(tau)] == [1 << k for k in vec]
            brute = enumerated_distribution_labels(lab, tau)
            t_cap = len(brute) - 1
            dp_pdf, _, _ = eval_labels_exact_dp(lab, tau, b, t_cap)
            assert dp_pdf == brute, f"Brute mismatch on {vec} {lay}"
            if lay == "contiguous_block" and len(set(vec)) == 1:
                assert dp_pdf == analytic_contiguous_pdf_uniform(tau, vec[0], t_cap)
            bf_checks += 1
    # Verify twisted_xor_vat on (2,2,2,2) and (3,3,3,3)
    for vec in [(2, 2, 2, 2), (3, 3, 3, 3)]:
        lab = make_layout_labels(vec, "twisted_xor_vat")
        brute = enumerated_distribution_labels(lab, 4)
        dp_pdf, _, _ = eval_labels_exact_dp(lab, 4, sum(vec), len(brute) - 1)
        assert dp_pdf == brute
        bf_checks += 1
    print(f"      Brute-force layout parity PASSED ({bf_checks} combinations)", flush=True)

    print("[2/4] Comparing layouts across production & frontier (L, tau) schedules...", flush=True)
    targets: list[tuple[tuple[int, ...], int, list[str]]] = [
        ((17,) * 7, 130, all_layouts_small),
        ((17,) * 8, 145, [*all_layouts_small, "twisted_xor_vat"]),
        ((18,) + (17,) * 6, 130, all_layouts_small),
        ((18,) * 7, 135, all_layouts_small),
        ((19,) * 6, 125, all_layouts_small),
        ((20,) * 6, 130, all_layouts_small),
        ((21,) * 6, 135, all_layouts_small),
        ((10,) * 12, 127, ["interleaved", "contiguous_block", "bitrev_of_interleaved", "bitrev_of_contiguous", "clustered_pair_block", "clustered_pair_stride2", "hybrid_2group"]),
    ]

    comparison_rows: list[dict[str, Any]] = []
    for kd, t_cap, layouts in targets:
        tau = len(kd)
        b = sum(kd)
        inter_sig = None
        for lay in layouts:
            lab = make_layout_labels(kd, lay)
            pdf, cov0, n_sh = eval_labels_exact_dp(lab, tau, b, t_cap)
            if lay == "contiguous_block" and len(set(kd)) == 1:
                assert pdf == analytic_contiguous_pdf_uniform(tau, kd[0], t_cap)
            row = evaluate_layout_row(kd, lay, pdf, cov0, n_sh)
            if lay == "interleaved":
                inter_sig = row["sig_bytes_w21"]
            row["delta_vs_interleaved_bytes"] = row["sig_bytes_w21"] - inter_sig
            comparison_rows.append(row)
        r_for_kd = [r for r in comparison_rows if tuple(r["k_depths"]) == kd]
        summary_str = ", ".join(f"{r['layout'][:10]}={r['sig_bytes_w21']}" for r in r_for_kd[:5])
        print(f"      {kd[0]}^{tau} (L={sum(1<<k for k in kd):,}): {summary_str} ...", flush=True)

    print("[3/4] Running exhaustive partition search on (2,2,2) + random sample on (2,2,2,2)...", flush=True)
    part_222 = exhaustive_partition_check_2_2_2()
    rand_2222 = random_partition_sample_2_2_2_2(1000, seed=7)

    print("[4/4] Computing L <= 2^20 154 B / 160 B gap decomposition...", flush=True)
    gap_decomp = gap_decomposition_L2pow20()

    res = {
        "schema_version": "7D-layout-comparison-1.0",
        "brute_force_checks": bf_checks,
        "comparison_rows": comparison_rows,
        "exhaustive_partition_2_2_2": part_222,
        "random_partition_2_2_2_2": rand_2222,
        "gap_decomposition_L2pow20": gap_decomp,
        "wall_seconds": round(time.time() - t0, 2),
    }
    text = json.dumps(res, indent=2, ensure_ascii=True) + "\n"
    with open(OUT_LAYOUT_JSON, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    print(f"[WROTE] {OUT_LAYOUT_JSON} in {res['wall_seconds']}s", flush=True)
    return res


def refresh_gap_decomp_only() -> dict[str, Any]:
    """Fast refresh of `gap_decomposition_L2pow20` inside existing `track_7d_layout_results.json`."""
    t0 = time.time()
    existing = json.loads(OUT_LAYOUT_JSON.read_text(encoding="utf-8"))
    existing["gap_decomposition_L2pow20"] = gap_decomposition_L2pow20()
    text = json.dumps(existing, indent=2, ensure_ascii=True) + "\n"
    with open(OUT_LAYOUT_JSON, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    print(f"[REFRESHED] {OUT_LAYOUT_JSON} gap_decomposition_L2pow20 in {time.time() - t0:.2f}s", flush=True)
    return existing


if __name__ == "__main__":
    if "--refresh-gap-decomp" in sys.argv[1:]:
        refresh_gap_decomp_only()
    else:
        run_all()
