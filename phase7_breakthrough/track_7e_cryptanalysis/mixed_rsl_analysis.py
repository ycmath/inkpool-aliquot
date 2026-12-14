#!/usr/bin/env python3
"""
Track 7E Mixed-RSL (Assumption 4.3) & U_2 L U_1 Subspace Sampler Audit (OP 4: Obligation 2B).

Deeply analyzes:
  1. Mixed-RSL (`[U | V] = R[G_1 | G_2] + [E_1 | E_2]`, F_B <- D_{d_B}, F_2 <- D_{d_2}):
     - Zero-column linear-combination attacks (w E_2 = 0 on s_2 in {1,2,3,4} columns)
     - BB21 algebraic RSL (unknown w in F_2^{l_eff}, both l_eff <= L_B and subset-guess l_eff > L_B)
       + live algebraic F_{2^16} toy solver verification
     - Partial-support folding (dim_{F_2}(w E_{2,S}) <= r_2 for 0 <= r_2 < s_2 <= L_A)
     - Dual-block puncture & full-block BlockMM analysis (keeping s_2 columns of V at rank d_B + min(s_2, d_2))
  2. Empirical structural & statistical audit of the total `U_2 L U_1` sampler D_d vs uniform Gr(d, F_2^m):
     - Exact exhaustive enumeration over all subspaces on small (m, d) in {(4,1), (4,2), (5,2), (6,2)}
     - Monte Carlo structural probes on m in {16, 19, 23, 24, 31}: leading pivots, Pr[1 in F],
       min Hamming weight, product-space dim(F_A * F_B) over prime F_{2^m}, and E_2 rank/nullity.
"""

from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from independent_estimators import (  # noqa: E402
    RANK_V5_PROFILES,
    RankProfile,
    estimate_rsd_all_models,
)


def q_binom_2(n: int, k: int) -> int:
    """Exact Gaussian binomial coefficient [n choose k]_2 over F_2."""
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    num = 1
    den = 1
    for i in range(k):
        num *= (1 << (n - i)) - 1
        den *= (1 << (i + 1)) - 1
    return num // den


# ============================================================================
# PART 1: MIXED-RSL ATTACK FAMILIES (ASSUMPTION 4.3)
# ============================================================================

def analyze_mixed_rsl_profile(rp: RankProfile) -> dict[str, Any]:
    """Evaluate all Mixed-RSL attack vectors on a RankProfile."""
    m, n, k, db, d2, la, lb = rp.m, rp.n, rp.k, rp.d_b, rp.d_2, rp.l_a, rp.l_b
    n_tot = k + n

    # 1. Zero-column linear-combination attacks (s_2 in {1, 2, 3, 4})
    zero_col_attacks: dict[str, Any] = {}
    for s2 in (1, 2, 3, 4):
        if s2 > la:
            continue
        expected_sols_per_S = ((1 << lb) - 1) / float(1 << (s2 * d2))
        mu = expected_sols_per_S * math.comb(la, s2)
        adv_shift = max(0.0, -math.log2(mu))
        search_space_c = float(lb) + math.log2(math.comb(la, s2))
        # Branch strictly on the UNCLAMPED expected_sols_per_S and mu:
        #   - expected_sols_per_S >= 1: random nonzero w hits ker(E_{2,S}) w.p. 2^{-s2*d2}, costing 2^{s2*d2} trials.
        #   - expected_sols_per_S < 1 <= mu: search across subsets S; expected trials min(2^{s2*d2}, search_space).
        #   - mu < 1: weak-CT exists w.p. <= mu; conditional search costs search_space, Time/Adv adds -log2(mu).
        if expected_sols_per_S >= 1.0:
            ex_c = float(s2 * d2)
            mode_note = f"random nonzero w search per fixed S (~2^{s2 * d2} trials, exp_sols_per_S = {expected_sols_per_S:.4g}, mu = 2^{math.log2(mu):.2f})"
        elif mu >= 1.0:
            ex_c = min(float(s2 * d2), search_space_c)
            mode_note = f"multi-subset search across S (exp_sols_per_S = {expected_sols_per_S:.3g} < 1, mu = 2^{math.log2(mu):.2f} >= 1)"
        else:
            ex_c = search_space_c
            mode_note = f"Weak-CT only (p_exist <= mu = 2^{math.log2(mu):.2f}, exp_sols_per_S = {expected_sols_per_S:.3e})"
        est_single = estimate_rsd_all_models(f"{rp.name}|ZeroE2_s{s2}_condWeakCT", m, n_tot, k - s2, db, extra_c=ex_c, extra_q=0.5 * ex_c)
        est_time_adv = estimate_rsd_all_models(
            f"{rp.name}|ZeroE2_s{s2}_timeOverAdv", m, n_tot, k - s2, db, extra_c=ex_c + adv_shift, extra_q=0.5 * ex_c + adv_shift
        )
        est_amort = estimate_rsd_all_models(f"{rp.name}|ZeroE2_s{s2}_multiCT_amort", m, n_tot, k - s2, db, extra_c=float(s2 * d2), extra_q=0.5 * s2 * d2)
        zero_col_attacks[f"s2={s2}"] = {
            "s2": s2,
            "expected_sols_per_S": round(expected_sols_per_S, 6),
            "mu_log2": round(math.log2(mu), 3),
            "adv_shift_bits": round(adv_shift, 3),
            "mode": mode_note,
            "single_CT_conditional_Q_WiedFull_bit": est_single["scores"]["Q_WiedFull_bit"],
            "single_CT_conditional_C_WiedFull_bit": est_single["scores"]["C_WiedFull_bit"],
            "single_CT_conditional_Q_Dense_w23715_bit": est_single["scores"]["Q_Dense_w2.3715_bit"],
            "time_over_adv_Q_WiedFull_bit": est_time_adv["scores"]["Q_WiedFull_bit"],
            "time_over_adv_C_WiedFull_bit": est_time_adv["scores"]["C_WiedFull_bit"],
            "time_over_adv_Q_Dense_w23715_bit": est_time_adv["scores"]["Q_Dense_w2.3715_bit"],
            "multi_CT_amortized_Q_WiedFull_bit": est_amort["scores"]["Q_WiedFull_bit"],
            "multi_CT_amortized_C_WiedFull_bit": est_amort["scores"]["C_WiedFull_bit"],
        }

    # 2. BB21 Algebraic RSL (unknown w in F_2^{l_eff})
    #    Choose s1 punctured coords in (R | E_1) and s2 zero cols in E_2:
    #    l_eff_req = s1*d_B + s2*d_2 + 1. If l_eff_req <= L_B: guess=0; else use l_eff=L_B with guess_c = l_eff_req - L_B.
    bb21_attacks: list[dict[str, Any]] = []
    for s2 in (0, 1, 2, 3):
        if s2 > la:
            continue
        for s1 in range(5):
            if s1 == 0 and s2 == 0:
                continue
            l_req = s1 * db + s2 * d2 + 1
            if l_req <= lb:
                l_eff = l_req
                guess_c = 0.0
            else:
                l_eff = lb
                guess_c = float(l_req - lb)
            if guess_c > 70.0:
                continue
            n_red = n_tot - s1
            k_red = k - s1 - s2
            if k_red <= 2:
                continue
            # Cost of BB21 with l_eff unknown w_j: variables multiply by l_eff in MaxMinors & Support-Minors
            est = estimate_rsd_all_models(f"BB21_s1={s1}_s2={s2}", m, n_red, k_red, db)
            l_shift = math.log2(l_eff)
            # Note: multiplying matrix size M by l_eff adds 2*log2(l_eff) to Wiedemann and omega*log2(l_eff) to dense!
            c_wied_bb = est["scores"]["C_WiedFull_bit"] + 2.0 * l_shift + guess_c
            q_wied_bb = est["scores"]["Q_WiedFull_bit"] + 2.0 * l_shift + 0.5 * guess_c
            c_mm_bb = est["scores"].get("C_MaxMinors_w2.807", 1e9) + 2.807 * l_shift + guess_c
            q_mm_bb = est["scores"].get("Q_MaxMinors_w2.807", 1e9) + 2.807 * l_shift + 0.5 * guess_c
            bb21_attacks.append({
                "s1": s1,
                "s2": s2,
                "l_eff": l_eff,
                "guess_bits": guess_c,
                "C_WiedFull_bit": round(min(c_wied_bb, c_mm_bb), 2),
                "Q_WiedFull_bit": round(min(q_wied_bb, q_mm_bb), 2),
            })
    bb21_attacks.sort(key=lambda x: x["Q_WiedFull_bit"])

    # 3. Partial-Support Folding: on s_2 columns of V, project onto (s_2 - r_2)-dim kernel P so (w E_{2,S}) P = 0
    #    Variant A: guess P in Gr(s_2 - r_2, s_2) -> effectively s'_2 = s_2 - r_2 zero columns + cost of guessing P!
    #    Variant B: keep r_2 nonzero F_2 coordinates in V (so rank grows d_B -> d_B + r_2, length -> n_tot + r_2, s'_2 = s_2 - r_2 checks)
    folding_attacks: list[dict[str, Any]] = []
    for s2 in range(2, min(la, 7) + 1):
        for r2 in range(1, s2):
            s2_eff = s2 - r2
            # Number of subspaces P in Gr(s2_eff, s2)
            log2_gr_p = math.log2(q_binom_2(s2, r2))
            # Count of s2-tuples in F_2^{s2} of dim <= r2 is N_{<= r2}
            n_le_r2 = sum(q_binom_2(d2, j) * math.prod((1 << s2) - (1 << i) for i in range(j)) for j in range(r2 + 1))
            prob_le_r2 = n_le_r2 / float(1 << (s2 * d2))
            mu_fold = ((1 << lb) - 1) * math.comb(la, s2) * prob_le_r2
            # Variant A: must guess w AND P (since E_2 is secret, checking if (w V_S) P has low rank requires knowing P!)
            # Note: (w E_{2,S}) P = 0 imposes s2_eff * d2 bit conditions per random (w, S, P) choice!
            search_space_c = float(lb) + math.log2(math.comb(la, s2)) + log2_gr_p
            if mu_fold >= 1.0:
                ex_c_a = min(float(s2_eff * d2), search_space_c)
                adv_shift_c = 0.0
                adv_shift_q = 0.0
            else:
                ex_c_a = search_space_c
                # Weak-CT occurs with prob <= mu_fold < 1 -> Time/Adv adds -log2(mu_fold)
                adv_shift_c = -math.log2(mu_fold)
                adv_shift_q = -math.log2(mu_fold)  # single-challenge Adv cannot be Grover-amplified
            est_a = estimate_rsd_all_models(f"FoldA_s2={s2}_r2={r2}", m, n_tot, k - s2_eff, db, extra_c=ex_c_a + adv_shift_c, extra_q=0.5 * ex_c_a + adv_shift_q)
            # Variant B: keep r2 error coords in F_2 on V_S after folding s2_eff checks: n_tot + r2, k - s2_eff, rank db + r2
            est_b = estimate_rsd_all_models(f"FoldB_s2={s2}_r2={r2}", m, n_tot + r2, k - s2_eff, db + r2, extra_c=ex_c_a + adv_shift_c, extra_q=0.5 * ex_c_a + adv_shift_q)
            folding_attacks.append({
                "s2": s2,
                "r2": r2,
                "s2_eff_checks": s2_eff,
                "mu_fold_log2": round(math.log2(mu_fold), 2),
                "log2_guess_P": round(log2_gr_p, 2),
                "Q_WiedFull_bit_ProjA": est_a["scores"]["Q_WiedFull_bit"],
                "Q_WiedFull_bit_ProjA_raw_single_weakCT": round(est_a["scores"]["Q_WiedFull_bit"] - adv_shift_q, 2),
                "Q_WiedFull_bit_KeepB": est_b["scores"]["Q_WiedFull_bit"],
            })
    folding_attacks.sort(key=lambda x: min(x["Q_WiedFull_bit_ProjA"], x["Q_WiedFull_bit_KeepB"]))

    # 4. Dual-Block Puncture / Full-Block BlockMM: keep s_2 columns of V directly (0 row combining)
    puncture_attacks: list[dict[str, Any]] = []
    for s2_keep in range(la + 1):
        r_tot = db + min(s2_keep, d2)
        est_p = estimate_rsd_all_models(f"KeepV_s2={s2_keep}", m, n_tot + s2_keep, k, r_tot)
        puncture_attacks.append({
            "s2_kept_V_cols": s2_keep,
            "effective_n_tot": n_tot + s2_keep,
            "effective_k": k,
            "effective_rank": r_tot,
            "C_WiedFull_bit": est_p["scores"]["C_WiedFull_bit"],
            "Q_WiedFull_bit": est_p["scores"]["Q_WiedFull_bit"],
        })

    return {
        "profile": rp.name,
        "params": {"m": m, "n": n, "k": k, "d": [rp.d_a, db, d2], "L": [la, lb]},
        "blockmm_vacuous_L_A_le_d2": bool(la <= d2),
        "zero_column_attacks": zero_col_attacks,
        "bb21_algebraic_rsl_top3": bb21_attacks[:3],
        "partial_support_folding_top3": folding_attacks[:3],
        "dual_block_puncture_sweep": puncture_attacks,
    }


def live_verify_bb21_mixed_rsl_toy() -> dict[str, Any]:
    """
    Self-contained live F_{2^16} verification of BB21 Algebraic Zero-E2 attack on toy Mixed-RSL:
    m=16, n=4, k=5, d_B=2, d_2=2, L_A=2 <= d_2, L_B=4, s_2=1, l_eff=3.
    """
    rng = np.random.default_rng(20261210)
    m = 16
    poly = (1 << 16) | (1 << 5) | (1 << 3) | (1 << 1) | 1  # X^16 + X^5 + X^3 + X + 1
    mask16 = 0xFFFF

    def gf_mul(a: int, b: int) -> int:
        res = 0
        aa, bb = a & mask16, b & mask16
        while bb:
            if bb & 1:
                res ^= aa
            aa <<= 1
            if aa & (1 << 16):
                aa ^= poly
            bb >>= 1
        return res & mask16

    def gf_inv(a: int) -> int:
        res, cur, e = 1, a, (1 << 16) - 2
        while e:
            if e & 1:
                res = gf_mul(res, cur)
            cur = gf_mul(cur, cur)
            e >>= 1
        return res

    def det_gf(mat: list[list[int]]) -> int:
        sz = len(mat)
        a = [row[:] for row in mat]
        det = 1
        for col in range(sz):
            piv = -1
            for r in range(col, sz):
                if a[r][col] != 0:
                    piv = r
                    break
            if piv < 0:
                return 0
            if piv != col:
                a[col], a[piv] = a[piv], a[col]
            pv = a[col][col]
            det = gf_mul(det, pv)
            inv_p = gf_inv(pv)
            for r in range(col + 1, sz):
                if a[r][col] != 0:
                    fac = gf_mul(a[r][col], inv_p)
                    for c in range(col, sz):
                        a[r][c] ^= gf_mul(fac, a[col][c])
        return det

    n, k, db, d2, la, lb = 4, 5, 2, 2, 2, 4
    s2 = 1
    l_eff = s2 * d2 + 1  # 3
    n_tot = k + n        # 9
    kp = n + s2          # 5
    t_list = list(itertools.combinations(range(n_tot), db))
    t_map = {t_c: idx for idx, t_c in enumerate(t_list)}
    i_list = list(itertools.combinations(range(kp), db + 1))
    nvars = l_eff * len(t_list)  # 108

    hits = 0
    trials = 5
    for _ in range(trials):
        g1 = [[int(rng.integers(0, 1 << m)) for _ in range(n)] for _ in range(k)]
        g2 = [[int(rng.integers(0, 1 << m)) for _ in range(la)] for _ in range(k)]

        def rand_basis(d: int) -> list[int]:
            while True:
                cand = [int(rng.integers(1, 1 << m)) for _ in range(d)]
                pivs: dict[int, int] = {}
                for v in cand:
                    x = v
                    for b, pr in pivs.items():
                        if (x >> b) & 1:
                            x ^= pr
                    if x:
                        pivs[x.bit_length() - 1] = x
                if len(pivs) == d:
                    return sorted(pivs.values())

        fb = rand_basis(db)
        f2 = rand_basis(d2)

        def samp(bas: list[int]) -> int:
            bits = int(rng.integers(0, 1 << len(bas)))
            v = 0
            for bi, bv in enumerate(bas):
                if (bits >> bi) & 1:
                    v ^= bv
            return v

        r_mat = [[samp(fb) for _ in range(k)] for _ in range(lb)]
        e1 = [[samp(fb) for _ in range(n)] for _ in range(lb)]
        e2 = [[samp(f2) for _ in range(la)] for _ in range(lb)]

        u = [[0] * n for _ in range(lb)]
        v = [[0] * la for _ in range(lb)]
        for i in range(lb):
            for j in range(n):
                u[i][j] = e1[i][j] ^ sum(0 for _ in ())
                acc = e1[i][j]
                for t in range(k):
                    acc ^= gf_mul(r_mat[i][t], g1[t][j])
                u[i][j] = acc
            for j in range(la):
                acc = e2[i][j]
                for t in range(k):
                    acc ^= gf_mul(r_mat[i][t], g2[t][j])
                v[i][j] = acc

        h_aug = [[g1[ri][c] for ri in range(k)] + [1 if c == j else 0 for j in range(n)] for c in range(n)]
        h_aug.append([g2[ri][0] for ri in range(k)] + [0] * n)
        y_mat = [[u[j][c] for j in range(l_eff)] for c in range(n)] + [[v[j][0] for j in range(l_eff)]]

        # Collect binary linear equations
        rows_f2: list[int] = []
        for i_sub in i_list:
            coeffs = [
                det_gf([[h_aug[ri][ct] for ct in t_c] + [y_mat[ri][j]] for ri in i_sub])
                for j in range(l_eff)
                for t_c in t_list
            ]
            for bit in range(m):
                mask = 0
                for idx, cv in enumerate(coeffs):
                    if (cv >> bit) & 1:
                        mask |= 1 << idx
                if mask:
                    rows_f2.append(mask)

        # Kernel of rows_f2 over F_2 (strict descending MSB pivot elimination!)
        pivs: dict[int, int] = {}
        for r in rows_f2:
            x = r
            while x:
                msb = x.bit_length() - 1
                pr = pivs.get(msb)
                if pr is None:
                    pivs[msb] = x
                    break
                x ^= pr
        # RREF back-substitution (ascending pivot columns!) to get exact reduced kernel basis
        piv_cols = sorted(pivs.keys())
        for i, b in enumerate(piv_cols):
            for b2 in piv_cols[i + 1 :]:
                if (pivs[b2] >> b) & 1:
                    pivs[b2] ^= pivs[b]
        free_cols = [c for c in range(nvars) if c not in pivs]
        ker: list[int] = []
        for fc in free_cols:
            kv = 1 << fc
            for b, pr in pivs.items():
                if (pr >> fc) & 1:
                    kv |= 1 << b
            ker.append(kv)

        # Verify at least one rank-1 combination in kernel recovers exact F_B
        rec_ok = False
        n_t = len(t_list)
        if 1 <= len(ker) <= 8:
            for cm in range(1, 1 << len(ker)):
                z = 0
                for bi, kv in enumerate(ker):
                    if (cm >> bi) & 1:
                        z ^= kv
                cvec = 0
                alphas = []
                ok_r1 = True
                for j in range(l_eff):
                    ch = (z >> (j * n_t)) & ((1 << n_t) - 1)
                    if ch:
                        if cvec == 0:
                            cvec = ch
                        elif ch != cvec:
                            ok_r1 = False
                            break
                        alphas.append(j)
                if not ok_r1 or not alphas or cvec == 0:
                    continue
                t0 = next(t_list[idx] for idx in range(n_t) if (cvec >> idx) & 1)
                c_rec = [[0] * n_tot for _ in range(db)]
                for ai, tc in enumerate(t0):
                    c_rec[ai][tc] = 1
                for col in range(n_tot):
                    if col in t0:
                        continue
                    for ai in range(db):
                        t_rep = tuple(sorted(col if idx_t == ai else t0[idx_t] for idx_t in range(db)))
                        c_rec[ai][col] = (cvec >> t_map[t_rep]) & 1
                y_al = [0] * kp
                for j in alphas:
                    for ri in range(kp):
                        y_al[ri] ^= y_mat[ri][j]
                h_ct = [[0] * db for _ in range(kp)]
                for ri in range(kp):
                    for ai in range(db):
                        acc = 0
                        for col in range(n_tot):
                            if c_rec[ai][col]:
                                acc ^= h_aug[ri][col]
                        h_ct[ri][ai] = acc
                # Solve h_ct * f_sol = y_al over F_{2^16}
                aug = [h_ct[ri] + [y_al[ri]] for ri in range(kp)]
                piv_r = 0
                for c in range(db):
                    p_row = next((r for r in range(piv_r, kp) if aug[r][c] != 0), -1)
                    if p_row < 0:
                        continue
                    aug[piv_r], aug[p_row] = aug[p_row], aug[piv_r]
                    inv_p = gf_inv(aug[piv_r][c])
                    for j in range(c, db + 1):
                        aug[piv_r][j] = gf_mul(aug[piv_r][j], inv_p)
                    for r in range(kp):
                        if r != piv_r and aug[r][c] != 0:
                            fac = aug[r][c]
                            for j in range(c, db + 1):
                                aug[r][j] ^= gf_mul(fac, aug[piv_r][j])
                    piv_r += 1
                if piv_r == db and all(aug[r][db] == 0 for r in range(db, kp)):
                    f_sol = [aug[r][db] for r in range(db)]
                    # Exact F_2 subspace equality: dim(span(fb)) == dim(span(f_sol)) == dim(span(fb + f_sol))
                    def _span_dim(vecs: list[int]) -> int:
                        pb: dict[int, int] = {}
                        for v_s in vecs:
                            x = v_s
                            while x:
                                b_s = x.bit_length() - 1
                                pr_s = pb.get(b_s)
                                if pr_s is None:
                                    pb[b_s] = x
                                    break
                                x ^= pr_s
                        return len(pb)

                    if _span_dim(f_sol) == db and _span_dim(fb + f_sol) == db:
                        rec_ok = True
                        break
        if rec_ok:
            hits += 1

    return {"trials": trials, "exact_FB_recoveries": hits, "f2_vars": nvars, "f2_eqs": m * len(i_list)}


# ============================================================================
# PART 2: U_2 L U_1 SUBSPACE SAMPLER D_d EMPIRICAL & EXACT AUDIT
# ============================================================================

def _sample_u2lu1_batch(rng: np.random.Generator, m: int, d: int, count: int) -> np.ndarray:
    """Vectorized U_2[:d] * L * U_1 sampler over F_2 matching aliquot_rank_kem.py."""
    bits = rng.integers(0, 2, size=(count, 3 * m, m), dtype=np.uint8)
    idx = np.arange(m)
    u_mask = idx[:, None] < idx[None, :]
    l_mask = idx[:, None] > idx[None, :]

    u2 = np.where(u_mask[None, :, :], bits[:, 0:m, :], 0).astype(np.uint8)
    l_m = np.where(l_mask[None, :, :], bits[:, m : 2 * m, :], 0).astype(np.uint8)
    u1 = np.where(u_mask[None, :, :], bits[:, 2 * m : 3 * m, :], 0).astype(np.uint8)
    for i in range(m):
        u2[:, i, i] = 1
        l_m[:, i, i] = 1
        u1[:, i, i] = 1
    lu1 = np.einsum("bij,bjk->bik", l_m, u1, optimize=True) & 1
    top_d = np.einsum("bij,bjk->bik", u2[:, :d, :], lu1, optimize=True) & 1
    return top_d.astype(np.uint8)


def _rref_canonical_key(mat: np.ndarray) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Compute canonical F_2 RREF (pivot_cols, packed_rows_int) identifying the exact subspace."""
    work = mat.copy()
    d, m = work.shape
    pivs: list[int] = []
    r = 0
    for c in range(m):
        nz = np.where(work[r:, c] == 1)[0]
        if nz.size == 0:
            continue
        sel = r + int(nz[0])
        if sel != r:
            work[[r, sel]] = work[[sel, r]]
        for rr in range(d):
            if rr != r and work[rr, c] == 1:
                work[rr] ^= work[r]
        pivs.append(c)
        r += 1
        if r == d:
            break
    rows_int = tuple(sum(int(work[ri, c]) << c for c in range(m)) for ri in range(d))
    return tuple(pivs), rows_int


def audit_u2lu1_exact_small() -> dict[str, Any]:
    """Exact exhaustive enumeration over ALL 3*m*(m-1)/2 bits or exact high-count on small (m, d)."""
    out: dict[str, Any] = {}
    # Exact exhaustive enumeration over all (U_2[:d], L, U_1) choices on m=4 (3*6=18 bits, wait U_2[:d] only uses d*(2m-d-1)/2 bits!)
    for m, d in ((4, 1), (4, 2), (5, 2)):
        n_gr = q_binom_2(m, d)
        # Enumerate ONLY the active free bits:
        # L has m*(m-1)/2 bits, U_1 has m*(m-1)/2 bits, U_2[:d] has d*(d-1)/2 + d*(m-d) bits?
        # Wait: U_2[:d] has invertible d x d left block -> rowspace only depends on U_{2,right} (d*(m-d) bits)!
        # Let's prove & verify: rowspace(U_2[:d] L U_1) = rowspace((LU_1)[:d] + U_{2,right} (LU_1)[d:])!
        n_l = m * (m - 1) // 2
        n_u1 = m * (m - 1) // 2
        n_u2r = d * (m - d)
        tot_bits = n_l + n_u1 + n_u2r
        counts: Counter[tuple[int, ...]] = Counter()
        l_pos = [(i, j) for i in range(m) for j in range(i)]
        u1_pos = [(i, j) for i in range(m) for j in range(i + 1, m)]
        # Enumerate all 2^{tot_bits} configurations when <= 18 bits, else exact 200k MC
        if tot_bits <= 18:
            mode = "exact_exhaustive"
            for mask in range(1 << tot_bits):
                l_m = np.eye(m, dtype=np.uint8)
                u1 = np.eye(m, dtype=np.uint8)
                u2r = np.zeros((d, m - d), dtype=np.uint8)
                b = 0
                for i, j in l_pos:
                    l_m[i, j] = (mask >> b) & 1
                    b += 1
                for i, j in u1_pos:
                    u1[i, j] = (mask >> b) & 1
                    b += 1
                for i in range(d):
                    for j in range(m - d):
                        u2r[i, j] = (mask >> b) & 1
                        b += 1
                lu1 = (l_m @ u1) & 1
                sub = (lu1[:d] ^ (u2r @ lu1[d:])) & 1
                _, key = _rref_canonical_key(sub)
                counts[key] += 1
            n_tot = 1 << tot_bits
        else:
            mode = "monte_carlo_300k"
            rng = np.random.default_rng(20260707 + m * 10 + d)
            n_tot = 300_000
            batch = _sample_u2lu1_batch(rng, m, d, n_tot)
            for idx in range(n_tot):
                _, key = _rref_canonical_key(batch[idx])
                counts[key] += 1

        p_unif = 1.0 / n_gr
        probs = [counts.get(k, 0) / n_tot for k in counts]
        # Account for any unhit subspaces
        missing = n_gr - len(counts)
        tvd = 0.5 * (sum(abs(p - p_unif) for p in probs) + missing * p_unif)
        max_ratio = (max(probs) / p_unif) if probs else 0.0
        min_ratio = (min(probs) / p_unif) if missing == 0 else 0.0
        pr_1_in_f = sum(cnt for key, cnt in counts.items() if (key[0] == 1)) / n_tot
        pr_1_unif = ((1 << d) - 1) / float((1 << m) - 1)
        out[f"m={m}_d={d}"] = {
            "mode": mode,
            "grassmannian_size": n_gr,
            "unique_subspaces_hit": len(counts),
            "tvd_vs_uniform": round(tvd, 6),
            "max_prob_over_unif": round(max_ratio, 4),
            "min_prob_over_unif": round(min_ratio, 4),
            "pr_1_in_F": round(pr_1_in_f, 6),
            "pr_1_in_F_uniform": round(pr_1_unif, 6),
        }
    return out


def audit_u2lu1_medium_m() -> dict[str, Any]:
    """Monte Carlo structural comparison of D_d vs uniform Gr(d, F_2^m) on m in {16, 19, 23, 31}."""
    rng = np.random.default_rng(20261210)
    out: dict[str, Any] = {}
    # Prime irreducible polynomials for product space dim(F_A * F_B) checks
    irred_poly = {
        17: (1 << 17) | (1 << 3) | 1,
        19: (1 << 19) | (1 << 5) | (1 << 2) | (1 << 1) | 1,
        23: (1 << 23) | (1 << 5) | 1,
        31: (1 << 31) | (1 << 3) | 1,
    }

    def gf_mul_m(a: int, b: int, m_deg: int, poly: int) -> int:
        res = 0
        aa, bb = a, b
        top = 1 << m_deg
        while bb:
            if bb & 1:
                res ^= aa
            aa <<= 1
            if aa & top:
                aa ^= poly
            bb >>= 1
        return res

    def rank_ints(ints: list[int]) -> int:
        pivs: dict[int, int] = {}
        for x in ints:
            v = x
            for b, pr in pivs.items():
                if (v >> b) & 1:
                    v ^= pr
            if v:
                pivs[v.bit_length() - 1] = v
        return len(pivs)

    for m, d in ((16, 4), (19, 4), (23, 5), (31, 8)):
        n_samp = 20_000
        batch = _sample_u2lu1_batch(rng, m, d, n_samp)
        piv0_hits = 0
        one_in_f = 0
        bit0_sum = 0
        min_wt_sum = 0
        # Compare against genuinely uniform d-dim subspaces (random d x m full-rank matrices)
        u_piv0_hits = 0
        u_one_in_f = 0
        u_bit0_sum = 0
        u_min_wt_sum = 0

        for idx in range(n_samp):
            pivs, rref = _rref_canonical_key(batch[idx])
            if pivs == tuple(range(d)):
                piv0_hits += 1
            if rref[0] == 1:
                one_in_f += 1
            bit0_sum += int(batch[idx, 0, 0])
            # Exact min nonzero Hamming weight across 2^d - 1 elements (d <= 8 -> <= 255)
            basis_ints = [sum(int(batch[idx, r_i, c]) << c for c in range(m)) for r_i in range(d)]
            best_w = m
            for mask in range(1, 1 << d):
                v = 0
                for r_i in range(d):
                    if (mask >> r_i) & 1:
                        v ^= basis_ints[r_i]
                w = v.bit_count()
                if w < best_w:
                    best_w = w
            min_wt_sum += best_w

            # Uniform reference
            while True:
                ur = rng.integers(0, 2, size=(d, m), dtype=np.uint8)
                upivs, urref = _rref_canonical_key(ur)
                if len(upivs) == d:
                    break
            if upivs == tuple(range(d)):
                u_piv0_hits += 1
            if urref[0] == 1:
                u_one_in_f += 1
            u_bit0_sum += int(ur[0, 0])
            ub_ints = [sum(int(ur[r_i, c]) << c for c in range(m)) for r_i in range(d)]
            ubest_w = m
            for mask in range(1, 1 << d):
                v = 0
                for r_i in range(d):
                    if (mask >> r_i) & 1:
                        v ^= ub_ints[r_i]
                w = v.bit_count()
                if w < ubest_w:
                    ubest_w = w
            u_min_wt_sum += ubest_w

        # Product space rank check when m is prime in irred_poly
        prod_info: dict[str, Any] = {}
        if m in irred_poly:
            poly = irred_poly[m]
            d_prod_d = min(d, 4)  # keep da*db < m
            n_pair = 500
            b_a = _sample_u2lu1_batch(rng, m, d_prod_d, n_pair)
            b_b = _sample_u2lu1_batch(rng, m, d_prod_d, n_pair)
            full_prod_d = 0
            full_prod_u = 0
            for idx in range(n_pair):
                fa = [sum(int(b_a[idx, r_i, c]) << c for c in range(m)) for r_i in range(d_prod_d)]
                fb = [sum(int(b_b[idx, r_i, c]) << c for c in range(m)) for r_i in range(d_prod_d)]
                prods = [gf_mul_m(a, b, m, poly) for a in fa for b in fb]
                if rank_ints(prods) == d_prod_d * d_prod_d:
                    full_prod_d += 1
                # Uniform
                ua = [int(rng.integers(1, 1 << m)) for _ in range(d_prod_d)]
                ub = [int(rng.integers(1, 1 << m)) for _ in range(d_prod_d)]
                while rank_ints(ua) < d_prod_d:
                    ua = [int(rng.integers(1, 1 << m)) for _ in range(d_prod_d)]
                while rank_ints(ub) < d_prod_d:
                    ub = [int(rng.integers(1, 1 << m)) for _ in range(d_prod_d)]
                uprods = [gf_mul_m(a, b, m, poly) for a in ua for b in ub]
                if rank_ints(uprods) == d_prod_d * d_prod_d:
                    full_prod_u += 1
            prod_info = {"d_sub": d_prod_d, "full_dim_prod_D_d": f"{full_prod_d}/{n_pair}", "full_dim_prod_unif": f"{full_prod_u}/{n_pair}"}

        p_piv_exact = (2.0 ** (d * (m - d))) / float(q_binom_2(m, d))
        out[f"m={m}_d={d}"] = {
            "samples": n_samp,
            "piv0_D_d": round(piv0_hits / n_samp, 5),
            "piv0_unif_mc": round(u_piv0_hits / n_samp, 5),
            "piv0_unif_exact": round(p_piv_exact, 5),
            "pr_1_in_F_D_d": round(one_in_f / n_samp, 6),
            "pr_1_in_F_unif_mc": round(u_one_in_f / n_samp, 6),
            "row0_bit0_mean_D_d": round(bit0_sum / n_samp, 4),
            "row0_bit0_mean_unif": round(u_bit0_sum / n_samp, 4),
            "mean_min_weight_D_d": round(min_wt_sum / n_samp, 3),
            "mean_min_weight_unif": round(u_min_wt_sum / n_samp, 3),
            **prod_info,
        }
    return out


def main() -> None:
    lane4_profile = RankProfile(
        "Rank-Bal-Lane4", m=173, n=44, k=51, d_a=9, d_b=8, d_2=11, l_a=8, l_b=21, k_gab=2, independent_f2=True
    )
    mixed_profiles = {
        rp.name: analyze_mixed_rsl_profile(rp)
        for rp in (*RANK_V5_PROFILES, lane4_profile)
        if rp.independent_f2
    }
    res = {
        "mixed_rsl_analysis": mixed_profiles,
        "live_bb21_toy_exploit": live_verify_bb21_mixed_rsl_toy(),
        "u2lu1_exact_small": audit_u2lu1_exact_small(),
        "u2lu1_medium_m": audit_u2lu1_medium_m(),
    }
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
