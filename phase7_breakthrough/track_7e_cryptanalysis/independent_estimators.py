#!/usr/bin/env python3
"""
Track 7E Independent From-Scratch Cryptanalytic Estimators (OP 4: Obligations 1, 2A, 3).

Implements completely independent, from-scratch estimators using standard Python + math/scipy/numpy:
  1. Leg-1 LWR (`n=944, q=2^17, p=2^14, s=8, p_v=2^8, h=(299,87,25), H=548`, n_bar_A in {4,6,8}):
     - Exact fixed-histogram S_h cardinality, hypergeometric zero-drop & weight-pruned guessing,
       exact discrete uniform rounding error on [0,7] (sigma_e = sqrt(63/12) = 2.291288).
     - APS15 / ADPS16 Primal uSVP & BDD, Albrecht sparse-secret Primal Hybrid (zero-drop + Babai NP),
       ADPS16/Albrecht Dual & Dual Hybrid (unbounded k_g), MATZOV22 two-step Dual Hybrid (k_enum +
       modulus-switched FFT + d4f), Arora-Ge linearization, m=n vs m=2n, multi-column n_bar_A.
     - Classical (0.292*beta, 0.292*beta + 16.4) and Quantum (0.265*beta, 0.257*beta, 0.2075*beta).
  2. Leg-2 Rank-v5 (`Rank-Bal`, `Rank-CompactPK`, `Rank-StdE2`):
     - MaxMinors & Support-Minors (BBB+20, BBC+20) across omega in {2.0, 2.3715, 2.807} and
       Sparse Block Wiedemann (with/without field-op m factor and with/without rem_c pre-elim),
       hybrid guessing + quantum Grover speed-up, explicit audit of the 0.71b Rank-Bal margin,
       and concrete DFR=0 candidate bumped parameters (prime m >= N+1).
  3. Depth-Limited Quantum Witness Cost (`FHK+17` & hybrid algebraic+Grover) & Dinur21b Sensitivity:
     - F_2-MQ (n=m=168), F_16-MQ (n=m=52), F_4-MinRank (25x25, r=3, 141 syndromes) under
       FHK+17 / Hybrid Grover+Algebraic and NIST MAXDEPTH in {2^40, 2^64, 2^96} vs AES-128 Cat-1,
       plus Dinur21b polynomial prefactor sensitivity and exhaustive Crossbred scan.
"""

from __future__ import annotations

import json
import math
from dataclasses import dataclass
from decimal import Decimal, getcontext
from typing import Any


def log2_comb(n: int, k: int) -> float:
    """Exact log2(C(n, k)) via lgamma without large-int float overflow."""
    if k < 0 or k > n:
        return float("-inf")
    if k == 0 or k == n:
        return 0.0
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2.0)


def log2_sum_comb(n: int, d_max: int) -> float:
    """Exact log2(sum_{j=0}^{d_max} C(n, j))."""
    d_lim = min(n, d_max)
    if d_lim < 0:
        return float("-inf")
    total = 0
    for j in range(d_lim + 1):
        total += math.comb(n, j)
    return math.log2(max(1, total))


def log2_add(a: float, b: float) -> float:
    """Return log2(2^a + 2^b) stably."""
    if a < b:
        a, b = b, a
    if a - b > 60.0:
        return a
    return a + math.log1p(2.0 ** (b - a)) / math.log(2.0)


# ============================================================================
# PART 1: LEG-1 LWR INDEPENDENT LATTICE ESTIMATORS
# ============================================================================

def delta_bkz(beta: int) -> float:
    """Standard Chen-Nguyen / ADPS16 BKZ root Hermite factor delta_beta."""
    if beta <= 50:
        return 1.01219
    return ((math.pi * beta) ** (1.0 / beta) * beta / (2.0 * math.pi * math.e)) ** (1.0 / (2.0 * (beta - 1.0)))


def d4f_ducas(beta: int) -> int:
    """Ducas (EUROCRYPT 2018) 'dimensions for free' in BKZ sieving."""
    if beta <= 60:
        return 0
    val = beta * math.log(4.0 / 3.0) / math.log(beta / (2.0 * math.pi * math.e))
    return max(0, min(beta - 40, math.floor(val)))


def lwr_sh_stats(n: int, h1: int, h2: int, h3: int) -> dict[str, Any]:
    """Exact statistics for fixed-histogram 3-tier L1-shell S_h vs i.i.d. approximation."""
    h0 = n - h1 - h2 - h3
    l1 = h1 + 2 * h2 + 3 * h3
    l2_sq = h1 + 4 * h2 + 9 * h3
    sigma_s = math.sqrt(l2_sq / n)
    log2_card = (
        math.lgamma(n + 1) - math.lgamma(h0 + 1) - math.lgamma(h1 + 1) - math.lgamma(h2 + 1) - math.lgamma(h3 + 1)
    ) / math.log(2.0) + (h1 + h2 + h3)
    probs = [h0 / n, h1 / n, h2 / n, h3 / n]
    h_coord = -(probs[0] * math.log2(probs[0])) - sum(p * math.log2(p / 2.0) for p in probs[1:] if p > 0)
    return {
        "n": n,
        "h": [h0, h1, h2, h3],
        "l1_norm": l1,
        "l2_sq": l2_sq,
        "sigma_s": round(sigma_s, 6),
        "exact_log2_cardinality": round(log2_card, 4),
        "iid_entropy_n_hcoord": round(n * h_coord, 4),
        "histogram_entropy_gap_bits": round(n * h_coord - log2_card, 4),
        "h_coord_bits": round(h_coord, 6),
    }


def _hypergeom_zero_log2_prob(n: int, h0: int, k_g: int) -> float:
    """Exact log2 Pr[first k_g coords of uniform S_h are all zero]."""
    if k_g <= 0:
        return 0.0
    if k_g > h0:
        return float("-inf")
    return log2_comb(h0, k_g) - log2_comb(n, k_g)


def _babai_np_gsa_log2_prob(d: int, log2_vol: float, beta: int, sigma_e: float) -> float:
    """Exact GSA Babai Nearest Plane success probability (log2) with sigma_e rounding error."""
    ld = math.log2(delta_bkz(beta))
    avg = log2_vol / d
    inv_2sqrt2_se = 1.0 / (2.0 * math.sqrt(2.0) * sigma_e)
    thresh = math.log2(6.0 / inv_2sqrt2_se)
    i_start = max(0, math.floor(((d - 1) * ld + avg - thresh) / (2.0 * ld)))
    log2_p = 0.0
    for i in range(i_start, d):
        lbi = 2.0 ** ((d - 1 - 2 * i) * ld + avg)
        x = lbi * inv_2sqrt2_se
        if x < 1e-6:
            return -1e9
        p_i = math.erf(x)
        if p_i <= 0.0:
            return -1e9
        log2_p += math.log2(p_i)
        if log2_p < -60.0:
            return -1e9
    return log2_p


def _cost_from_beta(beta: int, tours: int = 1) -> dict[str, float]:
    """Return classical and quantum BKZ-beta exponents across standard literature models."""
    tour_add = math.log2(tours) if tours > 1 else 0.0
    return {
        "beta": beta,
        "C_0292": round(0.292 * beta + tour_add, 2),
        "C_matzov_gate": round(0.292 * beta + 16.4 + tour_add, 2),
        "Q_0265": round(0.265 * beta + tour_add, 2),
        "Q_0257": round(0.257 * beta + tour_add, 2),
        "Q_02075_opt": round(0.2075 * beta + tour_add, 2),
    }


def _solve_primal_usvp(
    n_rem: int, m_max: int, log_q: int, sigma_e: float, sigma_s: float, nu_equals_se: bool = True
) -> tuple[int, int]:
    """Find minimal (beta, optimal_m) for ADPS16/APS15 Kannan uSVP across m in [100, m_max]."""
    tau = sigma_e / sigma_s
    log2_tau = math.log2(tau)
    log2_se = math.log2(sigma_e)
    log2_nu = log2_se if nu_equals_se else 0.0
    best_b = 10_000
    best_m = m_max
    step = 8 if m_max > 1000 else 4
    for m in range(100, m_max + 1, step):
        d = m + n_rem + 1
        log2_vol = m * log_q + n_rem * log2_tau + log2_nu
        lo, hi = 50, min(best_b, d - 1)
        if lo > hi:
            continue
        if log2_se + 0.5 * math.log2(hi) > (2 * hi - d - 1) * math.log2(delta_bkz(hi)) + log2_vol / d:
            continue
        while lo < hi:
            mid = (lo + hi) // 2
            if log2_se + 0.5 * math.log2(mid) <= (2 * mid - d - 1) * math.log2(delta_bkz(mid)) + log2_vol / d:
                hi = mid
            else:
                lo = mid + 1
        if lo < best_b:
            best_b = lo
            best_m = m
    # Refine around best_m
    for m in range(max(100, best_m - step), min(m_max, best_m + step) + 1):
        d = m + n_rem + 1
        log2_vol = m * log_q + n_rem * log2_tau + log2_nu
        lo, hi = 50, min(best_b, d - 1)
        if lo > hi:
            continue
        if log2_se + 0.5 * math.log2(hi) > (2 * hi - d - 1) * math.log2(delta_bkz(hi)) + log2_vol / d:
            continue
        while lo < hi:
            mid = (lo + hi) // 2
            if log2_se + 0.5 * math.log2(mid) <= (2 * mid - d - 1) * math.log2(delta_bkz(mid)) + log2_vol / d:
                hi = mid
            else:
                lo = mid + 1
        if lo < best_b:
            best_b = lo
            best_m = m
    return best_b, best_m


def _solve_primal_bdd(n: int, m_max: int, log_q: int, sigma_e: float, sigma_s: float) -> dict[str, Any]:
    """
    Primal BDD (ADPS16 / lattice-estimator):
      1. Pure BKZ-beta + full Babai Nearest Plane across [0..d-1]
      2. BKZ-beta + Babai on [0..d-eta-1] + eta-dim projected CVP/BDD (lattice-estimator style)
    """
    tau = sigma_e / sigma_s
    log2_tau = math.log2(tau)
    best_babai_c, best_babai_q265, best_babai_cfg = 1e9, 1e9, {}
    best_eta_c, best_eta_q265, best_eta_cfg = 1e9, 1e9, {}
    for m in range(400, m_max + 1, 32):
        d = m + n
        log2_vol = m * log_q + n * log2_tau
        # 1. Pure Babai on full d
        lo, hi = 350, 900
        if _babai_np_gsa_log2_prob(d, log2_vol, hi, sigma_e) >= -40.0:
            while lo < hi:
                mid = (lo + hi) // 2
                if _babai_np_gsa_log2_prob(d, log2_vol, mid, sigma_e) >= -40.0:
                    hi = mid
                else:
                    lo = mid + 1
            for beta in range(lo, min(901, lo + 60), 2):
                lp = _babai_np_gsa_log2_prob(d, log2_vol, beta, sigma_e)
                if lp < -40.0:
                    continue
                rep = max(0.0, -lp)
                cc = rep + 0.292 * beta
                cq = 0.5 * rep + 0.265 * beta
                if cc < best_babai_c:
                    best_babai_c = cc
                    best_babai_cfg = {"m": m, "beta": beta, "log2_p_babai": round(lp, 2)}
                best_babai_q265 = min(best_babai_q265, cq)
                if lp > -0.05:
                    break

        # 2. BKZ-beta + eta-BDD (solving projected last eta coords cleanly once radius <= GH(L_proj))
        for beta in range(440, 650, 8):
            ld = math.log2(delta_bkz(beta))
            avg = log2_vol / d
            # Approximate projected last-eta determinant via GSA sum for i in [d-eta .. d-1]
            # ||e_proj|| ~ sqrt(eta) * sigma_e vs GH(L_proj) ~ sqrt(eta/(2*pi*e)) * (prod ||b*_i||)^{1/eta}
            # By GSA: avg log2||b*_i|| on last eta coords is avg - (d - eta)*ld; so sqrt(2*pi*e)*sigma_e <= 2^{avg - (d - eta)*ld}
            # Solving for min eta <= beta:
            rhs_eta = math.log2(math.sqrt(2.0 * math.pi * math.e) * sigma_e) - avg
            eta_req = math.ceil(d + rhs_eta / ld) if ld > 0 else d + 1
            if 50 <= eta_req <= min(d - 1, beta + 32):
                # Prob of Babai surviving first d - eta_req coordinates
                inv_2sqrt2_se = 1.0 / (2.0 * math.sqrt(2.0) * sigma_e)
                lp_head = 0.0
                ok = True
                for i in range(max(0, d - eta_req - 80), d - eta_req):
                    lbi = 2.0 ** ((d - 1 - 2 * i) * ld + avg)
                    x = lbi * inv_2sqrt2_se
                    if x < 1e-6:
                        ok = False
                        break
                    p_i = math.erf(x)
                    if p_i <= 0.0:
                        ok = False
                        break
                    lp_head += math.log2(p_i)
                if ok and lp_head >= -30.0:
                    rep = max(0.0, -lp_head)
                    c_eta = rep + log2_add(0.292 * beta, 0.292 * eta_req)
                    q_eta = 0.5 * rep + log2_add(0.265 * beta, 0.265 * eta_req)
                    if c_eta < best_eta_c:
                        best_eta_c = c_eta
                        best_eta_cfg = {"m": m, "beta": beta, "eta": eta_req, "log2_p_head": round(lp_head, 2)}
                    best_eta_q265 = min(best_eta_q265, q_eta)

    return {
        "best_C_0292": round(min(best_babai_c, best_eta_c), 2),
        "best_Q_0265": round(min(best_babai_q265, best_eta_q265), 2),
        "pure_babai_C_0292": round(best_babai_c, 2),
        "pure_babai_cfg": best_babai_cfg,
        "eta_bdd_C_0292": round(best_eta_c, 2),
        "eta_bdd_Q_0265": round(best_eta_q265, 2),
        "eta_bdd_cfg": best_eta_cfg,
    }


def _solve_dual_and_hybrid(
    n: int, h0: int, l2_sq: int, h_coord: float, m_max: int, log_q: int, sigma_e: float, sigma_s: float
) -> dict[str, Any]:
    """
    Independent Plain Dual, Albrecht Dual Hybrid (unbounded k_g, both typical-prefix & zero-drop),
    and MATZOV22 Dual Hybrid (with k_enum + k_FFT, d4f, and 0.292*beta + 16.4 gate cost).
    """
    q = float(1 << log_q)
    tau = sigma_e / sigma_s
    log2_tau = math.log2(tau)

    # 1. Plain Dual (k_g = 0), with and without d4f
    plain_dual_c0292 = 1e9
    plain_dual_gate = 1e9
    plain_dual_q265 = 1e9
    plain_cfg: dict[str, Any] = {}
    for beta in range(300, 720, 2):
        ld = math.log2(delta_bkz(beta))
        log2_vol_d = n * (log_q - log2_tau)
        m_opt = max(100, min(m_max, round(math.sqrt(log2_vol_d / ld)) - n))
        d = m_opt + n
        ratio = (2.0 ** ((d - 1) * ld + log2_vol_d / d)) * sigma_e / q
        if ratio > 2.2:
            continue
        log2_eps2 = 4.0 * (math.pi**2) * (ratio**2) / math.log(2.0)
        b_sieve = beta - d4f_ducas(beta)
        # Standard ADPS16/Albrecht sieve reuse: 2^{0.2075*b_sieve} samples per BKZ+sieve run
        c_0292 = 0.292 * beta + max(0.0, log2_eps2 - 0.2075 * beta)
        c_gate = log2_add(0.292 * b_sieve + 16.4, log2_eps2 - 0.2075 * b_sieve + 0.292 * b_sieve) if False else (
            0.292 * b_sieve + 16.4 + max(0.0, log2_eps2 - 0.2075 * b_sieve)
        )
        q_265 = 0.265 * beta + max(0.0, 0.5 * log2_eps2 - 0.2075 * beta)
        if c_0292 < plain_dual_c0292:
            plain_dual_c0292 = c_0292
            plain_cfg = {"m": m_opt, "beta": beta, "b_sieve": b_sieve, "log2_eps2": round(log2_eps2, 2)}
        plain_dual_gate = min(plain_dual_gate, c_gate)
        plain_dual_q265 = min(plain_dual_q265, q_265)

    # 2. Albrecht Dual Hybrid (unbounded k_g in 0..700):
    #    (a) Typical enumeration over k_g coordinates (cost ~ k_g * h_coord + log2(k_g*h_coord))
    #    (b) Exact hypergeometric zero-drop on k_g <= h0 coordinates (cost ~ 1/p_0(k_g), 0 table memory!)
    hd_typ_c0292, hd_typ_gate, hd_typ_q265_qram, hd_typ_q265_noqram = 1e9, 1e9, 1e9, 1e9
    hd_typ_cfg: dict[str, Any] = {}
    hd_typ_qram_cfg: dict[str, Any] = {}
    hd_typ_noqram_cfg: dict[str, Any] = {}
    hd_zdrop_c0292, hd_zdrop_q265 = 1e9, 1e9
    hd_zdrop_cfg: dict[str, Any] = {}

    for k_g in range(8, 700, 4):
        n_rem = n - k_g
        if n_rem < 150:
            break
        h_s2 = k_g * h_coord
        if h_s2 < hd_typ_c0292 + 10:
            log2_vol_d = n_rem * (log_q - log2_tau)
            for beta in range(200, 680, 4):
                ld = math.log2(delta_bkz(beta))
                m_opt = max(80, min(m_max, round(math.sqrt(log2_vol_d / ld)) - n_rem))
                d = m_opt + n_rem
                ratio = (2.0 ** ((d - 1) * ld + log2_vol_d / d)) * sigma_e / q
                if ratio > 2.2:
                    continue
                log2_eps2 = 4.0 * (math.pi**2) * (ratio**2) / math.log(2.0)
                log2_nvec = log2_eps2 + math.log2(max(2.0, 4.0 * max(1.0, h_s2) * math.log(2.0)))
                sieve_0292 = 0.292 * beta + max(0.0, log2_nvec - 0.2075 * beta)
                guess_c = h_s2 + math.log2(max(2.0, h_s2))
                tot_0292 = max(sieve_0292, guess_c)
                tot_gate = log2_add(0.292 * (beta - d4f_ducas(beta)) + 16.4 + max(0.0, log2_nvec - 0.2075 * (beta - d4f_ducas(beta))), guess_c)
                # Valid QAE-assisted QRAM Dual Hybrid (must pay sqrt(D) in inner QAE loop; also track full D-vector generation)
                q_sieve_qae = 0.265 * beta + max(0.0, 0.5 * log2_nvec - 0.2075 * beta)
                q_sieve_gen = 0.265 * beta + max(0.0, log2_nvec - 0.2075 * beta)
                tot_q_qram = max(q_sieve_qae, 0.5 * h_s2 + 0.5 * log2_nvec)
                tot_q_noqram = max(q_sieve_gen, 0.5 * h_s2 + log2_nvec)
                if tot_0292 < hd_typ_c0292:
                    hd_typ_c0292 = tot_0292
                    hd_typ_cfg = {"k_g": k_g, "m": m_opt, "beta": beta, "sieve_c": round(sieve_0292, 2), "guess_c": round(guess_c, 2)}
                hd_typ_gate = min(hd_typ_gate, tot_gate)
                if tot_q_qram < hd_typ_q265_qram:
                    hd_typ_q265_qram = tot_q_qram
                    hd_typ_qram_cfg = {"k_g": k_g, "beta": beta, "log2_nvec": round(log2_nvec, 2), "qae_loop": round(0.5 * h_s2 + 0.5 * log2_nvec, 2)}
                if tot_q_noqram < hd_typ_q265_noqram:
                    hd_typ_q265_noqram = tot_q_noqram
                    hd_typ_noqram_cfg = {"k_g": k_g, "beta": beta, "log2_nvec": round(log2_nvec, 2)}

        # (b) Exact hypergeometric zero-drop on k_g <= h0
        if k_g <= h0:
            p0_log2 = _hypergeom_zero_log2_prob(n, h0, k_g)
            drop_cost = -p0_log2
            if drop_cost < hd_zdrop_c0292 + 10:
                sigma_s_rem = math.sqrt(l2_sq / n_rem)
                log2_tau_rem = math.log2(sigma_e / sigma_s_rem)
                log2_vol_rem = n_rem * (log_q - log2_tau_rem)
                for beta in range(200, 680, 4):
                    ld = math.log2(delta_bkz(beta))
                    m_opt = max(80, min(m_max, round(math.sqrt(log2_vol_rem / ld)) - n_rem))
                    d = m_opt + n_rem
                    ratio = (2.0 ** ((d - 1) * ld + log2_vol_rem / d)) * sigma_e / q
                    if ratio > 2.2:
                        continue
                    log2_eps2 = 4.0 * (math.pi**2) * (ratio**2) / math.log(2.0)
                    c_val = drop_cost + 0.292 * beta + max(0.0, log2_eps2 - 0.2075 * beta)
                    q_val = 0.5 * drop_cost + 0.265 * beta + max(0.0, 0.5 * log2_eps2 - 0.2075 * beta)
                    if c_val < hd_zdrop_c0292:
                        hd_zdrop_c0292 = c_val
                        hd_zdrop_cfg = {"k_g": k_g, "m": m_opt, "beta": beta, "zero_drop_cost": round(drop_cost, 2)}
                    hd_zdrop_q265 = min(hd_zdrop_q265, q_val)

    # 3. MATZOV22 Dual Hybrid (two-stage: k_enum pruned guessing + k_FFT modulus-switched FFT + d4f)
    matzov_c0292, matzov_gate = 1e9, 1e9
    matzov_cfg: dict[str, Any] = {}
    for k_fft in range(4, 36, 4):
        p_fft = 8  # FFT mod 8 covers {-3..3} cleanly in Z_8^k_fft
        fft_tab = k_fft * math.log2(p_fft)
        if fft_tab > 155:
            break
        # Modulus switching noise variance from rounding q -> p_fft across k_fft coords
        var_fft = (k_fft * (sigma_s**2) * ((q / p_fft) ** 2)) / 12.0
        for k_enum in range(0, 320, 16):
            n_lat = n - k_fft - k_enum
            if n_lat < 200:
                break
            h_enum = k_enum * h_coord
            if max(h_enum, fft_tab) > matzov_c0292 + 5:
                break
            log2_vol_d = n_lat * (log_q - log2_tau)
            for beta in range(240, 660, 4):
                b_sieve = beta - d4f_ducas(beta)
                ld = math.log2(delta_bkz(beta))
                m_opt = max(80, min(m_max, round(math.sqrt(log2_vol_d / ld)) - n_lat))
                d = m_opt + n_lat
                ell_norm = (2.0 ** ((d - 1) * ld + log2_vol_d / d))
                # Total noise variance: dual_vec_var + fft_modswitch_var
                tot_std = math.sqrt((ell_norm * sigma_e) ** 2 + var_fft)
                ratio = tot_std / q
                if ratio > 2.2:
                    continue
                log2_eps2 = 4.0 * (math.pi**2) * (ratio**2) / math.log(2.0)
                # Number of dual samples needed (with 1-bit false-alarm margin over FFT table)
                log2_D = log2_eps2 + math.log2(max(2.0, 2.0 * (fft_tab + h_enum) * math.log(2.0)))
                # Sieving cost for 2^{log2_D} vectors at BKZ-beta with d4f and 2^{0.2075*b_sieve} reuse
                sieve_0292 = 0.292 * beta + max(0.0, log2_D - 0.2075 * beta)
                sieve_gate = 0.292 * b_sieve + 16.4 + max(0.0, log2_D - 0.2075 * b_sieve)
                # Guessing + FFT cost: 2^{h_enum} * (D_samples + k_fft * p_fft^{k_fft})
                fft_cost = h_enum + log2_add(log2_D, fft_tab + math.log2(3.0 * k_fft))
                c_0292 = log2_add(sieve_0292, fft_cost)
                c_gate = log2_add(sieve_gate, fft_cost)
                if c_0292 < matzov_c0292:
                    matzov_c0292 = c_0292
                    matzov_cfg = {"k_fft": k_fft, "k_enum": k_enum, "m": m_opt, "beta": beta, "b_sieve": b_sieve, "log2_D": round(log2_D, 2)}
                if c_gate < matzov_gate:
                    matzov_gate = c_gate

    return {
        "plain_dual": {
            "C_0292": round(plain_dual_c0292, 2),
            "C_matzov_gate": round(plain_dual_gate, 2),
            "Q_0265": round(plain_dual_q265, 2),
            "cfg": plain_cfg,
        },
        "albrecht_dual_hybrid_typical": {
            "C_0292": round(hd_typ_c0292, 2),
            "C_matzov_gate": round(hd_typ_gate, 2),
            "Q_0265_qram_table": round(hd_typ_q265_qram, 2),
            "Q_0265_no_qram": round(hd_typ_q265_noqram, 2),
            "cfg_classical": hd_typ_cfg,
            "cfg_qram": hd_typ_qram_cfg,
            "cfg_no_qram": hd_typ_noqram_cfg,
        },
        "albrecht_dual_hybrid_zerodrop": {
            "C_0292": round(hd_zdrop_c0292, 2),
            "Q_0265": round(hd_zdrop_q265, 2),
            "cfg": hd_zdrop_cfg,
        },
        "matzov22_fft_dual_hybrid": {
            "C_0292": round(matzov_c0292, 2),
            "C_matzov_gate": round(matzov_gate, 2),
            "cfg": matzov_cfg,
        },
    }


def _solve_primal_hybrid(
    n: int, h0: int, l2_sq: int, h_coord: float, m_max: int, log_q: int, sigma_e: float, sigma_s: float
) -> dict[str, Any]:
    """Albrecht sparse-secret Primal Hybrid: (a) MITM+Babai NP, (b) zero-drop + uSVP."""
    tau = sigma_e / sigma_s
    log2_tau = math.log2(tau)
    best_mitm_c, best_mitm_q265, best_mitm_q257 = 1e9, 1e9, 1e9
    mitm_cfg: dict[str, Any] = {}
    for k_g in range(80, 320, 8):
        n_rem = n - k_g
        h_s2 = k_g * h_coord
        for m in range(500, m_max + 1, 32):
            d = m + n_rem
            log2_vol = m * log_q + n_rem * log2_tau
            lo, hi = 350, 660
            if _babai_np_gsa_log2_prob(d, log2_vol, hi, sigma_e) < -30.0:
                continue
            while lo < hi:
                mid = (lo + hi) // 2
                if _babai_np_gsa_log2_prob(d, log2_vol, mid, sigma_e) >= -30.0:
                    hi = mid
                else:
                    lo = mid + 1
            for beta in range(lo, min(661, lo + 48), 2):
                lp = _babai_np_gsa_log2_prob(d, log2_vol, beta, sigma_e)
                if lp < -30.0:
                    continue
                rep = max(0.0, -lp)
                c_val = rep + max(0.292 * beta, 0.5 * h_s2)
                q265 = 0.5 * rep + max(0.265 * beta, 0.5 * h_s2)
                q257 = 0.5 * rep + max(0.257 * beta, 0.5 * h_s2)
                if c_val < best_mitm_c:
                    best_mitm_c = c_val
                    mitm_cfg = {"k_g": k_g, "m": m, "beta": beta, "lp_babai": round(lp, 2)}
                best_mitm_q265 = min(best_mitm_q265, q265)
                best_mitm_q257 = min(best_mitm_q257, q257)
                if lp > -0.1:
                    break

    # Sparse-secret zero-drop Primal uSVP (drop k_g coords assuming 0^{k_g})
    best_zd_c, best_zd_q265 = 1e9, 1e9
    zd_cfg: dict[str, Any] = {}
    for k_g in range(0, min(h0, 200) + 1, 16):
        n_rem = n - k_g
        drop_cost = -_hypergeom_zero_log2_prob(n, h0, k_g)
        sigma_s_rem = math.sqrt(l2_sq / n_rem)
        beta_z, m_z = _solve_primal_usvp(n_rem, m_max, log_q, sigma_e, sigma_s_rem)
        c_val = drop_cost + 0.292 * beta_z
        q_val = 0.5 * drop_cost + 0.265 * beta_z
        if c_val < best_zd_c:
            best_zd_c = c_val
            zd_cfg = {"k_g": k_g, "m": m_z, "beta": beta_z, "drop_cost": round(drop_cost, 2)}
        best_zd_q265 = min(best_zd_q265, q_val)

    return {
        "babai_mitm": {
            "C_0292": round(best_mitm_c, 2),
            "Q_0265": round(best_mitm_q265, 2),
            "Q_0257": round(best_mitm_q257, 2),
            "cfg": mitm_cfg,
        },
        "sparse_zero_drop_usvp": {
            "C_0292": round(best_zd_c, 2),
            "Q_0265": round(best_zd_q265, 2),
            "cfg": zd_cfg,
        },
    }


def analyze_leg1_lwr() -> dict[str, Any]:
    """Full Leg-1 LWR estimation (APS15/ADPS16/MATZOV22/Albrecht/BDD/Arora-Ge, m=n vs m=2n, n_bar_A)."""
    n, log_q, log_p, log_pv = 944, 17, 14, 8
    s_scale = 1 << (log_q - log_p)
    h1, h2, h3 = 299, 87, 25
    sh = lwr_sh_stats(n, h1, h2, h3)
    sigma_e_exact = math.sqrt((s_scale * s_scale - 1.0) / 12.0)  # sqrt(63/12) = 2.291288
    sigma_e_cont = s_scale / math.sqrt(12.0)                     # 2.309401 (sensitivity control)
    sigma_s = float(sh["sigma_s"])
    h0 = sh["h"][0]
    l2_sq = int(sh["l2_sq"])
    h_coord = float(sh["h_coord_bits"])

    sample_regimes: dict[str, Any] = {}
    for regime_name, m_max in (("m_eq_n_944", n), ("m_eq_2n_1888", 2 * n)):
        b_usvp, m_usvp = _solve_primal_usvp(n, m_max, log_q, sigma_e_exact, sigma_s, nu_equals_se=True)
        b_usvp_nu1, m_usvp_nu1 = _solve_primal_usvp(n, m_max, log_q, sigma_e_exact, sigma_s, nu_equals_se=False)
        b_usvp_cont, _ = _solve_primal_usvp(n, m_max, log_q, sigma_e_cont, sigma_s, nu_equals_se=True)
        bdd_res = _solve_primal_bdd(n, m_max, log_q, sigma_e_exact, sigma_s)
        dual_res = _solve_dual_and_hybrid(n, h0, l2_sq, h_coord, m_max, log_q, sigma_e_exact, sigma_s)
        hyb_primal_res = _solve_primal_hybrid(n, h0, l2_sq, h_coord, m_max, log_q, sigma_e_exact, sigma_s)

        # Minimum classical & quantum across all single-column models
        all_c0292 = [
            0.292 * b_usvp,
            bdd_res["best_C_0292"],
            dual_res["plain_dual"]["C_0292"],
            dual_res["albrecht_dual_hybrid_typical"]["C_0292"],
            dual_res["albrecht_dual_hybrid_zerodrop"]["C_0292"],
            dual_res["matzov22_fft_dual_hybrid"]["C_0292"],
            hyb_primal_res["babai_mitm"]["C_0292"],
            hyb_primal_res["sparse_zero_drop_usvp"]["C_0292"],
        ]
        all_q265_noqram = [
            0.265 * b_usvp,
            bdd_res["best_Q_0265"],
            dual_res["plain_dual"]["Q_0265"],
            dual_res["albrecht_dual_hybrid_typical"]["Q_0265_no_qram"],
            dual_res["albrecht_dual_hybrid_zerodrop"]["Q_0265"],
            hyb_primal_res["babai_mitm"]["Q_0265"],
            hyb_primal_res["sparse_zero_drop_usvp"]["Q_0265"],
        ]
        all_q265_qram = [*all_q265_noqram, dual_res["albrecht_dual_hybrid_typical"]["Q_0265_qram_table"]]
        sample_regimes[regime_name] = {
            "primal_usvp": {**_cost_from_beta(b_usvp), "m_opt": m_usvp, "beta_nu1": b_usvp_nu1, "m_opt_nu1": m_usvp_nu1, "beta_cont_unif_e": b_usvp_cont},
            "primal_bdd": bdd_res,
            "dual_and_hybrid": dual_res,
            "primal_hybrid": hyb_primal_res,
            "min_classical_core_svp_0292": round(min(all_c0292), 2),
            "min_quantum_0265_no_qram": round(min(all_q265_noqram), 2),
            "min_quantum_0265_with_qram": round(min(all_q265_qram), 2),
            "min_quantum_0257": round(min(0.257 * b_usvp, hyb_primal_res["babai_mitm"]["Q_0257"]), 2),
            "min_quantum_02075_optimistic": round(0.2075 * b_usvp, 2),
        }

    # Multi-column n_bar_A in {4, 6, 8} impact (shared A across KeyGen columns)
    multi_col: dict[str, Any] = {}
    base_c = sample_regimes["m_eq_n_944"]["min_classical_core_svp_0292"]
    base_q_noq = sample_regimes["m_eq_n_944"]["min_quantum_0265_no_qram"]
    base_q_qram = sample_regimes["m_eq_n_944"]["min_quantum_0265_with_qram"]
    for nba in (4, 6, 8):
        adv_shift = math.log2(nba)
        multi_col[f"n_bar_A={nba}"] = {
            "n_bar_A": nba,
            "distinguish_or_1col_advantage_shift_bits": round(adv_shift, 3),
            "effective_1col_distinguish_C_0292": round(base_c - adv_shift, 2),
            "effective_1col_distinguish_Q_0265_no_qram": round(base_q_noq - adv_shift, 2),
            "effective_1col_distinguish_Q_0265_qram": round(base_q_qram - adv_shift, 2),
            "full_secret_S_recovery_note": (
                f"Breaking 1 of {nba} columns leaks 1/{nba} of LWR payload (breaks IND-CPA), "
                f"while full S recovery requires all {nba} independent columns (note B gives m=n={n} samples per column)."
            ),
        }

    arora_ge = {
        "error_support_size": s_scale,
        "degree_over_Zq": s_scale,
        "monomials_log2": round(log2_comb(n + s_scale, s_scale), 2),
        "available_samples_single_key": n,
        "available_samples_max_8col": 8 * n,
        "feasible": False,
    }

    return {
        "params": {"n": n, "log_q": log_q, "log_p": log_p, "s": s_scale, "log_pv": log_pv},
        "secret_S_h": sh,
        "sigma_e_exact_discrete": round(sigma_e_exact, 6),
        "sigma_e_continuous_control": round(sigma_e_cont, 6),
        "paper_04_kems_baseline": {"primal_C": 166.44, "hybrid_dual_C": 151.26, "primal_Q_0265": 151.05, "beta": 570},
        "sample_regimes": sample_regimes,
        "multi_column_n_bar_A": multi_col,
        "arora_ge": arora_ge,
    }


# ============================================================================
# PART 2: LEG-2 RANK-v5 ESTIMATORS & MARGIN / BUMP AUDIT
# ============================================================================

@dataclass(frozen=True)
class RankProfile:
    name: str
    m: int
    n: int
    k: int
    d_a: int
    d_b: int
    d_2: int
    l_a: int
    l_b: int
    k_gab: int = 2
    independent_f2: bool = True

    @property
    def n_gab(self) -> int:
        return self.l_a * self.l_b

    @property
    def t_gab(self) -> int:
        return (self.n_gab - self.k_gab) // 2

    @property
    def max_err_rank(self) -> int:
        return self.d_a * self.d_b + (self.d_2 if self.independent_f2 else self.d_b)

    @property
    def dfr0_ok(self) -> bool:
        return self.m >= self.n_gab + 1 and self.max_err_rank <= self.t_gab and self.k > self.n

    @property
    def pk_bytes(self) -> int:
        return 32 + (self.k * self.l_a * self.m + 7) // 8

    @property
    def ct_bytes(self) -> int:
        return (self.l_b * self.n * self.m + 7) // 8 + (self.l_b * self.l_a * self.m + 7) // 8


RANK_V5_PROFILES = (
    RankProfile("Rank-Bal", m=151, n=43, k=44, d_a=8, d_b=8, d_2=10, l_a=10, l_b=15, k_gab=2, independent_f2=True),
    RankProfile("Rank-CompactPK", m=173, n=35, k=40, d_a=9, d_b=8, d_2=11, l_a=7, l_b=24, k_gab=2, independent_f2=True),
    RankProfile("Rank-StdE2", m=173, n=38, k=45, d_a=9, d_b=8, d_2=8, l_a=7, l_b=24, k_gab=2, independent_f2=False),
)


def estimate_rsd_all_models(
    label: str, m: int, n_tot: int, k_dim: int, r: int, extra_c: float = 0.0, extra_q: float = 0.0
) -> dict[str, Any]:
    """
    Independent MaxMinors & Support-Minors (BBB+20, BBC+20) estimator across ALL:
      - omega in {2.0, 2.3715, 2.807} (both with rem_c elimination M_b and without M_full)
      - Sparse Block Wiedemann (both with +log2(m) bit-cost and pure F_{2^m} field-op cost)
      - Classical and Quantum Grover hybrid guessing
    """
    omegas = (2.0, 2.3715, 2.807)
    best: dict[str, tuple[float, dict[str, Any]]] = {}

    def _upd(key: str, val: float, cfg: dict[str, Any]) -> None:
        if key not in best or val < best[key][0]:
            best[key] = (val, cfg)

    # 1. MaxMinors (b = 0): dense linear algebra in C(N', r) Plucker variables
    for n_p in range(k_dim + r + 1, n_tot + 1):
        p_ext = n_p - k_dim - 1
        if p_ext < r:
            continue
        a0_log = math.log2(m) + log2_comb(p_ext, r)
        for a in range(k_dim + 1):
            n_pp = n_p - a
            if n_pp < r:
                break
            m0_log = log2_comb(n_pp, r)
            if a0_log >= m0_log - 1e-9:
                for om in omegas:
                    _upd(f"C_MaxMinors_w{om}", extra_c + a * r + om * m0_log, {"Np": n_p, "a": a, "b": 0})
                    _upd(f"Q_MaxMinors_w{om}", extra_q + 0.5 * a * r + om * m0_log, {"Np": n_p, "a": a, "b": 0})
                    _upd(f"Q_MaxMinors_w{om}_bit", extra_q + 0.5 * a * r + om * m0_log + math.log2(m), {"Np": n_p, "a": a, "b": 0})

    # 2. Support-Minors (b >= 1): sparse bilinear Macaulay rows with row weight <= 3*(r+1)*(k_pp+1)
    for n_p in range(k_dim + r + 1, n_tot + 1):
        p_ext = n_p - k_dim - 1
        if p_ext < r:
            continue
        c_p_r = math.comb(p_ext, r)
        mm_eq = m * c_p_r
        for a in range(k_dim + 1):
            n_pp = n_p - a
            k_pp = k_dim - a
            if n_pp <= k_pp + 1 or n_pp < r:
                break
            vars_c = math.comb(n_pp, r)
            if mm_eq >= vars_c - 1:
                break
            rem_c = vars_c - mm_eq
            l_vc = math.log2(vars_c)
            for b in range(1, min(r + 1, 9) + 1):
                c_kb = math.comb(k_pp + b, b)
                mb = rem_c * c_kb
                mfull = vars_c * c_kb
                ab_sm = 0
                for i in range(1, b + 1):
                    t_n = math.comb(n_pp, r + i) if (r + i <= n_pp) else 0
                    t_p = math.comb(p_ext, r + i) if (r + i <= p_ext) else 0
                    ab_sm += (1 if (i % 2 == 1) else -1) * (t_n - t_p) * math.comb(k_pp + b - i, b - i)
                if ab_sm - c_p_r * c_kb >= mb - 1 and mb > 1:
                    l_mb = math.log2(mb)
                    l_mfull = math.log2(mfull)
                    w_term = math.log2(3 * (r + 1) * (k_pp + 1))
                    cfg = {"Np": n_p, "a": a, "b": b, "log2_Mb": round(l_mb, 2), "log2_Mfull": round(l_mfull, 2)}

                    # Wiedemann variants
                    wied_full_bit = w_term + 2.0 * l_mfull + math.log2(m)
                    wied_full_fld = w_term + 2.0 * l_mfull
                    wied_mb_bit = w_term + 2.0 * l_mb + math.log2(m)
                    _upd("C_WiedFull_bit", extra_c + a * r + wied_full_bit, cfg)
                    _upd("Q_WiedFull_bit", extra_q + 0.5 * a * r + wied_full_bit, cfg)
                    _upd("C_WiedFull_field", extra_c + a * r + wied_full_fld, cfg)
                    _upd("Q_WiedFull_field", extra_q + 0.5 * a * r + wied_full_fld, cfg)
                    _upd("Q_WiedMb_bit", extra_q + 0.5 * a * r + wied_mb_bit, cfg)

                    # Dense linear algebra variants over omega in {2.0, 2.3715, 2.807}
                    for om in omegas:
                        alg_bit = max(om * l_vc, om * l_mb + math.log2(m))
                        alg_fld = max(om * l_vc, om * l_mb)
                        _upd(f"C_Dense_w{om}_bit", extra_c + a * r + alg_bit, cfg)
                        _upd(f"Q_Dense_w{om}_bit", extra_q + 0.5 * a * r + alg_bit, cfg)
                        _upd(f"Q_Dense_w{om}_field", extra_q + 0.5 * a * r + alg_fld, cfg)
                    break

    # Combinatorial fallback if n_tot - k_dim - 1 < r or no algebraic model fired
    comb_c = min((m - r) * r if m > r else m * r, k_dim * r)
    comb_q = 0.5 * comb_c
    fallback_cfg = {"Np": n_tot, "a": k_dim, "b": -1, "note": "combinatorial_fallback"}
    for key, val in [
        ("C_WiedFull_bit", extra_c + comb_c),
        ("Q_WiedFull_bit", extra_q + comb_q),
        ("C_WiedFull_field", extra_c + comb_c),
        ("Q_WiedFull_field", extra_q + comb_q),
        ("Q_WiedMb_bit", extra_q + comb_q),
    ]:
        _upd(key, val, fallback_cfg)
    for om in omegas:
        _upd(f"C_Dense_w{om}_bit", extra_c + comb_c, fallback_cfg)
        _upd(f"Q_Dense_w{om}_bit", extra_q + comb_q, fallback_cfg)
        _upd(f"Q_Dense_w{om}_field", extra_q + comb_q, fallback_cfg)

    return {
        "label": label,
        "params": {"m": m, "n_tot": n_tot, "k_dim": k_dim, "r": r, "extra_c": round(extra_c, 2), "extra_q": round(extra_q, 2)},
        "scores": {k: round(v[0], 2) for k, v in sorted(best.items())},
        "configs": {k: v[1] for k, v in sorted(best.items()) if k in ("C_WiedFull_bit", "Q_WiedFull_bit", "Q_Dense_w2.3715_bit", "Q_Dense_w2.807_bit", "Q_WiedFull_field")},
    }


def _zero_e2_attack_params(la: int, lb: int, d2: int, s2: int) -> tuple[float, float, float, float]:
    """Compute unclamped Zero-E2 attack parameters (cond_c, adv_shift, mu, expected_sols_per_S)."""
    expected_sols_per_S = ((1 << lb) - 1) / float(1 << (s2 * d2))
    mu = expected_sols_per_S * math.comb(la, s2)
    search_space_c = float(lb) + math.log2(math.comb(la, s2))
    if expected_sols_per_S >= 1.0:
        cond_c = float(s2 * d2)
    elif mu >= 1.0:
        cond_c = min(float(s2 * d2), search_space_c)
    else:
        cond_c = search_space_c
    adv_shift = max(0.0, -math.log2(mu))
    return cond_c, adv_shift, mu, expected_sols_per_S


def is_prime(n: int) -> bool:
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def find_bumped_rank_candidates() -> list[dict[str, Any]]:
    """
    Search concrete candidate bumped parameters preserving DFR=0 (d_A*d_B + d_2 <= floor((N-K)/2),
    prime m >= N+1, k > n, L_A <= d_2) with comfortable quantum margin under BOTH WiedFull_bit (>=133b)
    and Dense w=2.3715_bit (>=129b) / WiedFull_field.
    """
    candidates: list[dict[str, Any]] = []
    specs = [
        # (target_name, m, n, k, d_a, d_b, d_2, l_a, l_b, indep_f2)
        # Lane4 (256-slot Gabidulin decoder: 2*k_g + 3*t < 256 => t <= 83, N <= 168) compatible candidates:
        ("Rank-Bal-Lane4-Bump (m=173, n=44, k=51, d=(9,8,11), L=(8,21))", 173, 44, 51, 9, 8, 11, 8, 21, True),
        ("Rank-Bal-BumpA (m=167 trinomial, n=48, k=49, d=(8,8,11), L=(10,16))", 167, 48, 49, 8, 8, 11, 10, 16, True),
        # Lane8 (512-slot expanded Gabidulin decoder, t > 83) candidates:
        ("Rank-Bal-BumpB (m=179, n=44, k=51, d=(9,8,12), L=(10,17))", 179, 44, 51, 9, 8, 12, 10, 17, True),
        ("Rank-Bal-BumpD (m=191, n=47, k=48, d=(9,9,11), L=(10,19))", 191, 47, 48, 9, 9, 11, 10, 19, True),
        ("Rank-CompactPK-Bump (m=181, n=37, k=42, d=(9,8,11), L=(7,24))", 181, 37, 42, 9, 8, 11, 7, 24, True),
        ("Rank-CompactPK-BumpF (m=191, n=40, k=45, d=(9,9,11), L=(7,27))", 191, 40, 45, 9, 9, 11, 7, 27, True),
        ("Rank-StdE2-Bump (m=181, n=42, k=49, d=(9,8,-), L=(7,24))", 181, 42, 49, 9, 8, 8, 7, 24, False),
        ("Rank-StdE2-BumpF (m=193, n=44, k=51, d=(9,9,-), L=(7,27))", 193, 44, 51, 9, 9, 8, 7, 27, False),
    ]
    for label, m, n, k, da, db, d2, la, lb, indep in specs:
        assert is_prime(m), f"{m} must be prime"
        rp = RankProfile(label, m, n, k, da, db, d2, la, lb, k_gab=2, independent_f2=indep)
        assert rp.dfr0_ok, f"DFR=0 failed for {label}"
        if indep:
            assert la <= d2, f"L_A <= d_2 violated for {label}"
        lane4_ok = (2 * rp.k_gab + 3 * rp.t_gab < 256) and (rp.n_gab <= 168)
        alice = estimate_rsd_all_models(f"{label}|Alice", m, n + k, n, da)
        if indep:
            c1, adv1, mu1, sols1 = _zero_e2_attack_params(la, lb, d2, 1)
            z1 = estimate_rsd_all_models(
                f"{label}|ZeroE2_s1", m, n + k, k - 1, db, extra_c=c1 + adv1, extra_q=0.5 * c1 + adv1
            )
            c2, adv2, mu2, sols2 = _zero_e2_attack_params(la, lb, d2, 2)
            z2 = estimate_rsd_all_models(
                f"{label}|ZeroE2_s2", m, n + k, k - 2, db, extra_c=c2 + adv2, extra_q=0.5 * c2 + adv2
            )
            c3, adv3, mu3, sols3 = _zero_e2_attack_params(la, lb, d2, 3)
            z3_cond = estimate_rsd_all_models(
                f"{label}|ZeroE2_s3_CondWeakCT", m, n + k, k - 3, db, extra_c=c3, extra_q=0.5 * c3
            )
            z3_wk = estimate_rsd_all_models(
                f"{label}|ZeroE2_s3_TimeOverAdv", m, n + k, k - 3, db, extra_c=c3 + adv3, extra_q=0.5 * c3 + adv3
            )
            ta_map = {
                "Alice": alice,
                "ZeroE2_s1": z1,
                "ZeroE2_s2": z2,
                "ZeroE2_s3_TimeOverAdv": z3_wk,
            }
            extra_info = {
                "exp_sols_per_S_s1": round(sols1, 4),
                "mu_s1": round(mu1, 3),
                "exp_sols_per_S_s2": round(sols2, 4),
                "mu_s2": round(mu2, 3),
                "exp_sols_per_S_s3": round(sols3, 6),
                "mu_s3_log2": round(math.log2(mu3), 2),
                "alice_pk": {
                    "instance": "(m, n+k, n, d_a)",
                    **{kk: alice["scores"][kk] for kk in (
                        "C_WiedFull_bit", "Q_WiedFull_bit", "Q_Dense_w2.3715_bit",
                        "Q_WiedFull_field", "Q_Dense_w2.0_bit", "Q_Dense_w2.0_field",
                    )},
                },
                "zero_e2_s1": {
                    **{kk: z1["scores"][kk] for kk in ("C_WiedFull_bit", "Q_WiedFull_bit", "Q_Dense_w2.3715_bit", "Q_WiedFull_field")},
                },
                "zero_e2_s3_cond_weak_ct": {
                    "p_exist_upper_log2": round(math.log2(mu3), 3),
                    **{kk: z3_cond["scores"][kk] for kk in ("C_WiedFull_bit", "Q_WiedFull_bit", "Q_Dense_w2.3715_bit", "Q_WiedFull_field")},
                },
                "zero_e2_s3_time_over_adv": {
                    **{kk: z3_wk["scores"][kk] for kk in ("C_WiedFull_bit", "Q_WiedFull_bit", "Q_Dense_w2.3715_bit", "Q_WiedFull_field")},
                },
            }
        else:
            h2 = estimate_rsd_all_models(f"{label}|StdH2", m, n + k + la, k, db)
            ta_map = {"Alice": alice, "StdH2": h2}
            extra_info = {
                "alice_pk": {
                    "instance": "(m, n+k, n, d_a)",
                    **{kk: alice["scores"][kk] for kk in (
                        "C_WiedFull_bit", "Q_WiedFull_bit", "Q_Dense_w2.3715_bit",
                        "Q_WiedFull_field", "Q_Dense_w2.0_bit", "Q_Dense_w2.0_field",
                    )},
                },
            }
        min_wied_inst, min_wied_bit = min(((name, d["scores"]["Q_WiedFull_bit"]) for name, d in ta_map.items()), key=lambda x: x[1])
        min_w23715_inst, min_w23715 = min(((name, d["scores"]["Q_Dense_w2.3715_bit"]) for name, d in ta_map.items()), key=lambda x: x[1])
        min_fld_inst, min_wied_fld = min(((name, d["scores"]["Q_WiedFull_field"]) for name, d in ta_map.items()), key=lambda x: x[1])
        min_c_inst, min_c_bit = min(((name, d["scores"]["C_WiedFull_bit"]) for name, d in ta_map.items()), key=lambda x: x[1])
        candidates.append({
            "label": label,
            "params": {"m": m, "n": n, "k": k, "d": [da, db, d2 if indep else None], "L": [la, lb], "N_gab": rp.n_gab, "t_gab": rp.t_gab, "max_err": rp.max_err_rank},
            "dfr0_verified": rp.dfr0_ok,
            "gabidulin_simd_width": "Lane4 (256-slot, t<=83)" if lane4_ok else "Lane8_required (512-slot, t>83)",
            "pk_bytes": rp.pk_bytes,
            "ct_bytes": rp.ct_bytes,
            "sum_bytes": rp.pk_bytes + rp.ct_bytes,
            "min_Q_WiedFull_bit": min_wied_bit,
            "min_Q_WiedFull_bit_instance": min_wied_inst,
            "min_Q_Dense_w23715_bit": min_w23715,
            "min_Q_Dense_w23715_bit_instance": min_w23715_inst,
            "min_Q_WiedFull_field": min_wied_fld,
            "min_Q_WiedFull_field_instance": min_fld_inst,
            "min_C_WiedFull_bit": min_c_bit,
            "min_C_WiedFull_bit_instance": min_c_inst,
            **extra_info,
        })
    return candidates


def analyze_leg2_rank() -> dict[str, Any]:
    """Full Leg-2 Rank-v5 estimation across all models, omega values, and margin audit."""
    profiles_out: dict[str, Any] = {}
    for rp in RANK_V5_PROFILES:
        alice = estimate_rsd_all_models(f"{rp.name}|Alice", rp.m, rp.n + rp.k, rp.n, rp.d_a)
        bob_u = estimate_rsd_all_models(f"{rp.name}|BobU", rp.m, rp.n + rp.k, rp.k, rp.d_b)
        coupled_r = rp.d_b + (min(rp.l_a, rp.d_2) if rp.independent_f2 else 0)
        coupled = estimate_rsd_all_models(f"{rp.name}|CoupledUV", rp.m, rp.n + rp.k + rp.l_a, rp.k, coupled_r)
        instances = {"Alice": alice, "BobU": bob_u, "CoupledUV": coupled}
        if rp.independent_f2:
            c1, adv1, _, _ = _zero_e2_attack_params(rp.l_a, rp.l_b, rp.d_2, 1)
            instances["ZeroE2_s1"] = estimate_rsd_all_models(
                f"{rp.name}|ZeroE2_s1", rp.m, rp.n + rp.k, rp.k - 1, rp.d_b, extra_c=c1 + adv1, extra_q=0.5 * c1 + adv1
            )
            c2, adv2, _, _ = _zero_e2_attack_params(rp.l_a, rp.l_b, rp.d_2, 2)
            instances["ZeroE2_s2"] = estimate_rsd_all_models(
                f"{rp.name}|ZeroE2_s2", rp.m, rp.n + rp.k, rp.k - 2, rp.d_b, extra_c=c2 + adv2, extra_q=0.5 * c2 + adv2
            )
            c3, adv3, _, _ = _zero_e2_attack_params(rp.l_a, rp.l_b, rp.d_2, 3)
            instances["ZeroE2_s3_WeakCT"] = estimate_rsd_all_models(
                f"{rp.name}|ZeroE2_s3_WeakCT", rp.m, rp.n + rp.k, rp.k - 3, rp.d_b, extra_c=c3, extra_q=0.5 * c3
            )
            instances["ZeroE2_s3_TimeOverAdv"] = estimate_rsd_all_models(
                f"{rp.name}|ZeroE2_s3_TimeOverAdv", rp.m, rp.n + rp.k, rp.k - 3, rp.d_b, extra_c=c3 + adv3, extra_q=0.5 * c3 + adv3
            )
            instances["ZeroE2_s3_Amortized"] = estimate_rsd_all_models(
                f"{rp.name}|ZeroE2_s3_Amort", rp.m, rp.n + rp.k, rp.k - 3, rp.d_b, extra_c=3.0 * rp.d_2, extra_q=1.5 * rp.d_2
            )

        single_ct_ta = {
            k: v for k, v in instances.items() if k not in ("ZeroE2_s3_WeakCT", "ZeroE2_s3_Amortized")
        }
        min_wied_inst, min_wied_bit = min(((name, v["scores"]["Q_WiedFull_bit"]) for name, v in single_ct_ta.items()), key=lambda x: x[1])
        min_fld_inst, min_wied_fld = min(((name, v["scores"]["Q_WiedFull_field"]) for name, v in single_ct_ta.items()), key=lambda x: x[1])
        min_w23715_inst, min_w23715 = min(((name, v["scores"]["Q_Dense_w2.3715_bit"]) for name, v in single_ct_ta.items()), key=lambda x: x[1])
        min_w20_inst, min_w20 = min(((name, v["scores"]["Q_Dense_w2.0_bit"]) for name, v in single_ct_ta.items()), key=lambda x: x[1])
        min_c_inst, min_c_bit = min(((name, v["scores"]["C_WiedFull_bit"]) for name, v in single_ct_ta.items()), key=lambda x: x[1])

        summary_dict: dict[str, Any] = {
            "min_C_WiedFull_bit": min_c_bit,
            "min_C_WiedFull_bit_instance": min_c_inst,
            "min_Q_WiedFull_bit": min_wied_bit,
            "min_Q_WiedFull_bit_instance": min_wied_inst,
            "margin_over_128_WiedFull_bit": round(min_wied_bit - 128.0, 2),
            "min_Q_WiedFull_field": min_wied_fld,
            "min_Q_WiedFull_field_instance": min_fld_inst,
            "min_Q_Dense_w23715_bit": min_w23715,
            "min_Q_Dense_w23715_bit_instance": min_w23715_inst,
            "min_Q_Dense_w20_optimistic_bit": min_w20,
            "min_Q_Dense_w20_optimistic_bit_instance": min_w20_inst,
        }
        if "ZeroE2_s3_WeakCT" in instances:
            summary_dict["cond_weak_ct_Q_Dense_w23715_bit"] = instances["ZeroE2_s3_WeakCT"]["scores"]["Q_Dense_w2.3715_bit"]

        profiles_out[rp.name] = {
            "pk_bytes": rp.pk_bytes,
            "ct_bytes": rp.ct_bytes,
            "sum_bytes": rp.pk_bytes + rp.ct_bytes,
            "dfr0_ok": rp.dfr0_ok,
            "instances": instances,
            "summary": summary_dict,
        }

    return {
        "profiles": profiles_out,
        "bumped_candidates": find_bumped_rank_candidates(),
    }


# ============================================================================
# PART 3: DEPTH-LIMITED QUANTUM WITNESS COST (FHK+17 & MAXDEPTH) & DINUR21b
# ============================================================================

def bool_dreg(n_var: int, m_eq: int, max_d: int = 40) -> int:
    """Exact semi-regular degree of regularity of m quadratic equations in n Boolean variables."""
    num = [math.comb(n_var, d) for d in range(max_d + 1)]
    den = [0] * (max_d + 1)
    for j in range(max_d // 2 + 1):
        den[2 * j] = ((-1) ** j) * math.comb(m_eq + j - 1, j)
    for d in range(1, max_d + 1):
        if sum(num[d - k] * den[k] for k in range(d + 1)) <= 0:
            return d
    return max_d


def fq_dreg(n_var: int, m_eq: int, q: int, max_d: int = 35) -> int:
    """Exact semi-regular degree of regularity over F_q (with Frobenius equations x^q - x = 0)."""
    # Series: (1 - z^2)^m / (1 - z)^n * (1 - z^q)^n / (1 - z)^n? No:
    # Over F_q, Hilbert series of semi-regular deg-2 system with field eqs x^q = x is
    # H(z) = (1 - z^2)^m * (1 - z^q)^n / (1 - z)^n = (1 + z)^m * (1 - z)^{m - n} * (1 - z^q)^n
    # More simply: [z^d] (1 - z^2)^m * (1 - z^q)^n / (1 - z)^n.
    # For q=16 and small d < 16, (1 - z^16)^n = 1 + O(z^16), matching standard Macaulay (1 - z^2)^m / (1 - z)^n!
    poly = [0] * (max_d + 1)
    poly[0] = 1
    # Multiply by (1 - z)^{-n}: coeff of z^d is C(n + d - 1, d)
    inv_term = [math.comb(n_var + d - 1, d) for d in range(max_d + 1)]
    # Multiply by (1 - z^2)^m:
    sq_term = [0] * (max_d + 1)
    for j in range(max_d // 2 + 1):
        if j <= m_eq:
            sq_term[2 * j] = ((-1) ** j) * math.comb(m_eq, j)
    # Convolve inv_term and sq_term
    base = [sum(inv_term[d - k] * sq_term[k] for k in range(d + 1)) for d in range(max_d + 1)]
    # Apply (1 - z^q)^n for small powers of q
    cur = base
    if q <= max_d:
        q_term = [0] * (max_d + 1)
        for j in range(max_d // q + 1):
            if j <= n_var:
                q_term[q * j] = ((-1) ** j) * math.comb(n_var, j)
        cur = [sum(base[d - k] * q_term[k] for k in range(d + 1)) for d in range(max_d + 1)]
    for d in range(1, max_d + 1):
        if cur[d] <= 0:
            return d
    return max_d


def maxdepth_grover_tradeoff(log2_space: float, log2_g_oracle: float, log2_d_oracle: float, log2_maxdepth: float | None) -> dict[str, Any]:
    """
    Zalka optimal Grover parallelization under NIST MAXDEPTH:
      - Unparallelized iterations: N_iter = (pi/4) * 2^{space/2}
      - Total sequential depth: D_seq = N_iter * D_oracle
      - If MAXDEPTH is finite and D_oracle > MAXDEPTH: INFEASIBLE (oracle alone exceeds MAXDEPTH)
      - Else if D_seq > MAXDEPTH: split space into P = ceil((D_seq / MAXDEPTH)^2) instances,
        so total gates = P * (MAXDEPTH / D_oracle) * G_oracle = (pi^2/16) * 2^{space} * D_oracle * G_oracle / MAXDEPTH.
    """
    log2_pi4 = math.log2(math.pi / 4.0)
    log2_niter = log2_pi4 + 0.5 * log2_space
    log2_dseq = log2_niter + log2_d_oracle
    log2_gseq = log2_niter + log2_g_oracle

    if log2_maxdepth is None or log2_dseq <= log2_maxdepth:
        return {
            "feasible": True,
            "parallel_instances_log2": 0.0,
            "depth_log2": round(log2_dseq, 2),
            "gate_cost_log2": round(log2_gseq, 2),
            "dw_cost_log2": round(log2_dseq + log2_g_oracle - log2_d_oracle, 2) if False else None,
        }
    if log2_d_oracle > log2_maxdepth:
        return {
            "feasible": False,
            "reason": f"oracle_depth 2^{log2_d_oracle:.2f} > MAXDEPTH 2^{log2_maxdepth:.0f}",
            "gate_cost_log2": float("inf"),
        }
    log2_p = 2.0 * (log2_dseq - log2_maxdepth)
    log2_gates = log2_p + (log2_maxdepth - log2_d_oracle) + log2_g_oracle
    return {
        "feasible": True,
        "parallel_instances_log2": round(log2_p, 2),
        "depth_log2": round(log2_maxdepth, 2),
        "gate_cost_log2": round(log2_gates, 2),
    }


def analyze_f2_mq(n: int = 168, m: int = 168) -> dict[str, Any]:
    """Dinur21b polynomial sensitivity, Crossbred exhaustive scan, and FHK+17 MAXDEPTH quantum cost."""
    # 1. Classical Dinur21b polynomial factor sensitivity
    base_exp = 0.6943 * n
    dinur_sens = {
        "pure_asymptotic_1": round(base_exp, 2),
        "factor_n": round(base_exp + math.log2(n), 2),
        "factor_16n": round(base_exp + math.log2(16 * n), 2),
        "factor_48n_paper": round(base_exp + math.log2(48 * n), 2),
        "factor_n2": round(base_exp + 2.0 * math.log2(n), 2),
        "factor_48n2": round(base_exp + math.log2(48 * n * n), 2),
        "dinur21a_0805n_plus_log2_n2": round(0.805 * n + 2.0 * math.log2(n), 2),
    }

    # 2. Classical Crossbred (JV17) across all (D, d, k)
    cb_best = float(n)
    cb_cfg: dict[str, Any] = {}
    for D in range(3, 11):
        # Independent eqs up to deg D in m eqs of n vars
        c_num = [math.comb(n, t) for t in range(D + 1)]
        c_den = [0] * (D + 1)
        for j in range(D // 2 + 1):
            val = math.comb(m + j - 1, j)
            c_den[2 * j] = val if (j % 2 == 0) else -val
        rem_dim = 0
        for deg in range(D + 1):
            c = sum(c_num[deg - t] * c_den[t] for t in range(deg + 1))
            if c > 0:
                rem_dim += c
            else:
                break
        tot_mon = sum(math.comb(n, t) for t in range(D + 1))
        indep_r = tot_mon - rem_dim
        for d in range(1, min(4, D)):
            for k in range(1, n - 4):
                n_rem = n - k
                # Monomials of degree <= D having degree <= d in the n_rem remaining vars
                m_keep = sum(
                    math.comb(n_rem, b) * sum(math.comb(k, a) for a in range(min(D - b, k) + 1))
                    for b in range(min(d, n_rem) + 1)
                )
                m_elim = tot_mon - m_keep
                m_sub_d = sum(math.comb(n_rem, b) for b in range(min(d, n_rem) + 1))
                if indep_r >= m_elim + m_sub_d and m_elim > 0:
                    c_pre = math.log2(3 * (n * (n + 1) // 2)) + 2.0 * math.log2(max(2, m_elim))
                    # Solve linearized d-deg sys of size m_sub_d on each of 2^k guesses
                    c_onl = k + (2.807 * math.log2(max(2, m_sub_d)) if d > 1 else math.log2(max(2, n_rem**3)))
                    tot = max(c_pre, c_onl)
                    if tot < cb_best:
                        cb_best = tot
                        cb_cfg = {"D": D, "d": d, "k": k, "log2_m_elim": round(math.log2(m_elim), 2), "c_pre": round(c_pre, 2), "c_onl": round(c_onl, 2)}

    # 3. FHK+17 & Hybrid Grover+XL across MAXDEPTH in {None, 40, 64, 96}
    # Pure Grover on n=168: reversible evaluation of 168 MQ equations in 168 vars uses ~n*(n+1)*m/2 AND/CNOT gates
    g_mq_eval = math.log2(0.5 * n * (n + 1) * m)  # ~ 21.25 bits (~2.5M gates)
    d_mq_eval = math.log2(2.0 * n)                # parallelized inner-product XOR tree depth ~ 8.4 bits

    maxdepths: list[float | None] = [None, 40.0, 64.0, 96.0]
    grover_pure: dict[str, Any] = {}
    fhk_results: dict[str, Any] = {}

    for md in maxdepths:
        md_key = "unbounded" if md is None else f"MAXDEPTH_2^{int(md)}"
        grover_pure[md_key] = maxdepth_grover_tradeoff(float(n), g_mq_eval, d_mq_eval, md)

        # Scan all k in [0..n-4] for FHK+17 GroverXL
        best_wied = {"gate_cost_log2": 1e9}
        best_w2807 = {"gate_cost_log2": 1e9}
        best_w23715 = {"gate_cost_log2": 1e9}
        best_w20 = {"gate_cost_log2": 1e9}
        for k in range(n - 4):
            nv = n - k
            d_reg = bool_dreg(nv, m)
            l_M = log2_sum_comb(nv, d_reg)
            rw = (nv * (nv + 1)) // 2 + 1
            # Oracle gate cost & depth models:
            # (a) Sparse Wiedemann: G = 3*rw*M^2, D = 3*rw*M (or parallel matvec D = 3*M*log2(rw))
            g_wied = math.log2(3 * rw) + 2.0 * l_M
            d_wied = math.log2(3) + l_M + math.log2(max(2.0, math.log2(rw)))
            tr_wied = maxdepth_grover_tradeoff(float(k), g_wied, d_wied, md)
            if tr_wied["feasible"] and tr_wied["gate_cost_log2"] < best_wied["gate_cost_log2"]:
                best_wied = {**tr_wied, "k": k, "nv": nv, "d_reg": d_reg, "log2_M": round(l_M, 2)}

            # (b) Dense linear algebra omega in {2.0, 2.3715, 2.807}, parallel depth ~ M (Csanky/prefix >= log2(M)^2 only at M^3 qubits; reversible Gaussian elim depth >= M)
            for om, holder in ((2.807, best_w2807), (2.3715, best_w23715), (2.0, best_w20)):
                g_om = om * l_M
                d_om = l_M  # optimistic parallel reversible GE depth ~ M (note: sequential GE is M^2)
                tr_om = maxdepth_grover_tradeoff(float(k), g_om, d_om, md)
                if tr_om["feasible"] and tr_om["gate_cost_log2"] < holder["gate_cost_log2"]:
                    holder.clear()
                    holder.update({**tr_om, "k": k, "nv": nv, "d_reg": d_reg, "log2_M": round(l_M, 2)})

        fhk_results[md_key] = {
            "wiedemann": best_wied,
            "omega_2.807": best_w2807,
            "omega_2.3715": best_w23715,
            "omega_2.0_opt": best_w20,
        }

    return {
        "instance": {"field": "F_2", "n": n, "m": m, "witness_bits": n},
        "dinur21b_classical_sensitivity": dinur_sens,
        "crossbred_classical": {"best_bits": round(cb_best, 2), "cfg": cb_cfg},
        "pure_grover": grover_pure,
        "fhk17_grover_xl": fhk_results,
    }


def analyze_f16_mq(n: int = 52, m: int = 52) -> dict[str, Any]:
    """F_16-MQ (n=m=52, 208b) classical Hybrid-XL + quantum FHK+17/GroverXL under MAXDEPTH."""
    q = 16
    log2q = 4.0
    # 1. Classical Hybrid XL
    best_wied_c, best_w2807_c, best_w23715_c = 1e9, 1e9, 1e9
    c_cfg: dict[str, Any] = {}
    for k in range(n - 4):
        nv = n - k
        d = fq_dreg(nv, m, q)
        l_M = log2_comb(nv + d, d)
        rw = (nv + 2) * (nv + 1) // 2
        cw = k * log2q + math.log2(3 * rw) + 2.0 * l_M + math.log2(4)
        c28 = k * log2q + 2.807 * l_M + math.log2(4)
        c23 = k * log2q + 2.3715 * l_M + math.log2(4)
        if cw < best_wied_c:
            best_wied_c = cw
            c_cfg = {"k": k, "d_reg": d, "log2_M": round(l_M, 2)}
        best_w2807_c = min(best_w2807_c, c28)
        best_w23715_c = min(best_w23715_c, c23)

    # 2. Quantum Pure Grover + Hybrid GroverXL under MAXDEPTH
    g_eval = math.log2(0.5 * n * (n + 1) * m * 16.0)  # ~ 20.1 bits gates
    d_eval = math.log2(4.0 * n)                       # ~ 7.7 bits depth
    maxdepths: list[float | None] = [None, 40.0, 64.0, 96.0]
    grover_pure: dict[str, Any] = {}
    fhk_results: dict[str, Any] = {}
    for md in maxdepths:
        md_key = "unbounded" if md is None else f"MAXDEPTH_2^{int(md)}"
        grover_pure[md_key] = maxdepth_grover_tradeoff(n * log2q, g_eval, d_eval, md)
        best_wied = {"gate_cost_log2": 1e9}
        best_w2807 = {"gate_cost_log2": 1e9}
        best_w23715 = {"gate_cost_log2": 1e9}
        for k in range(n - 4):
            nv = n - k
            d = fq_dreg(nv, m, q)
            l_M = log2_comb(nv + d, d)
            rw = (nv + 2) * (nv + 1) // 2
            g_wied = math.log2(3 * rw) + 2.0 * l_M + math.log2(4)
            d_wied = math.log2(3) + l_M + math.log2(max(2.0, math.log2(rw)))
            tr_w = maxdepth_grover_tradeoff(k * log2q, g_wied, d_wied, md)
            if tr_w["feasible"] and tr_w["gate_cost_log2"] < best_wied["gate_cost_log2"]:
                best_wied = {**tr_w, "k": k, "d_reg": d, "log2_M": round(l_M, 2)}
            for om, holder in ((2.807, best_w2807), (2.3715, best_w23715)):
                tr_o = maxdepth_grover_tradeoff(k * log2q, om * l_M + math.log2(4), l_M, md)
                if tr_o["feasible"] and tr_o["gate_cost_log2"] < holder["gate_cost_log2"]:
                    holder.clear()
                    holder.update({**tr_o, "k": k, "d_reg": d, "log2_M": round(l_M, 2)})
        fhk_results[md_key] = {"wiedemann": best_wied, "omega_2.807": best_w2807, "omega_2.3715": best_w23715}

    return {
        "instance": {"field": "F_16", "n": n, "m": m, "witness_bits": 4 * n},
        "classical": {"wiedemann_xl": round(best_wied_c, 2), "strassen_xl_2807": round(best_w2807_c, 2), "cw_xl_23715": round(best_w23715_c, 2), "cfg": c_cfg},
        "pure_grover": grover_pure,
        "fhk_grover_xl": fhk_results,
    }


def analyze_f4_minrank(m: int = 25, n: int = 25, r: int = 3, k_par: int = 141) -> dict[str, Any]:
    """F_4-MinRank (25x25, r=3, 141 syndromes) classical + quantum Hybrid Kernel/SM under MAXDEPTH."""
    q = 4
    log2q = 2.0

    def mon_count(kp: int, d: int) -> int:
        if d < 0:
            return 0
        if d < q:
            return math.comb(kp + d - 1, d)
        return max(0, math.comb(kp + d - 1, d) - kp * math.comb(kp + d - q - 1, d - q))

    # Build list of all feasible (guess_bits, log2_g_oracle, log2_d_oracle, desc) across kernel + SM
    configs: list[tuple[float, float, float, float, dict[str, Any]]] = []
    # Pure kernel subspace search (2^{132} C, 2^{66} Grover iters)
    sub_bits = float(r * (m - r) * 2)
    configs.append((sub_bits, math.log2(2 * m * m * n), math.log2(m), math.log2(2 * m * m * n), {"mode": "pure_kernel_search", "guess_bits": sub_bits}))

    for wp in range(r + 1, m + 1):
        gb = r * (m - wp) * log2q
        k_sub = n * wp - k_par
        if k_sub <= 0:
            g_lin = math.log2(max(2, (n * wp) ** 3))
            configs.append((gb, g_lin, math.log2(n * wp), g_lin, {"mode": "kernel_lin_elim", "wp": wp, "gb": gb, "k_sub": k_sub}))
            continue
        # Guessing k_sub directly
        configs.append((gb + k_sub * log2q, math.log2(2 * m * m * n), math.log2(m), math.log2(2 * m * m * n), {"mode": "kernel_plus_ksub_guess", "wp": wp, "gb": gb, "k_sub": k_sub}))
        for me, ne in ((wp, n), (n, wp)):
            for np_c in sorted({ne, max(r + 2, ne - 2), r + 2}):
                if np_c > ne or np_c < r + 2:
                    continue
                c_nr = math.comb(np_c, r)
                for a in range(min(k_sub, 20) + 1):
                    kp = k_sub - a
                    if kp <= 0:
                        break
                    guess_b = gb + a * log2q
                    for b in range(1, min(r + 1, 4) + 1):
                        mb = c_nr * mon_count(kp, b)
                        lm = math.log2(max(2, mb))
                        ab_eq = 0
                        for i in range(1, b + 1):
                            if r + i > np_c:
                                break
                            ab_eq += (
                                (1 if i % 2 == 1 else -1)
                                * math.comb(np_c, r + i)
                                * math.comb(me + i - 1, i)
                                * mon_count(kp, b - i)
                            )
                        if ab_eq >= mb - 1 and mb > 1:
                            g_wied = math.log2(3 * (r + 1) * (kp + 1)) + 2.0 * lm + math.log2(2)
                            d_wied = math.log2(3) + lm + math.log2(max(2.0, math.log2((r + 1) * (kp + 1))))
                            g_str = 2.807 * lm + math.log2(2)
                            configs.append((guess_b, g_wied, d_wied, g_str, {"mode": "hybrid_kernel_sm", "wp": wp, "a": a, "b": b, "np_c": np_c, "log2_Mb": round(lm, 2)}))
                            break

    # Classical minimum
    c_best_wied = min(g_b + g_w for g_b, g_w, _, _, _ in configs)
    c_best_str = min(g_b + g_s for g_b, _, _, g_s, _ in configs)
    c_cfg = min(configs, key=lambda x: x[0] + x[1])[4]

    # Quantum under MAXDEPTH
    maxdepths: list[float | None] = [None, 40.0, 64.0, 96.0]
    q_by_md: dict[str, Any] = {}
    for md in maxdepths:
        md_key = "unbounded" if md is None else f"MAXDEPTH_2^{int(md)}"
        best_pure = maxdepth_grover_tradeoff(sub_bits, math.log2(2 * m * m * n), math.log2(m), md)
        best_hyb_wied = {"gate_cost_log2": 1e9}
        for g_b, g_w, d_w, _, desc in configs:
            tr = maxdepth_grover_tradeoff(g_b, g_w, d_w, md)
            if tr["feasible"] and tr["gate_cost_log2"] < best_hyb_wied["gate_cost_log2"]:
                best_hyb_wied = {**tr, **desc}
        q_by_md[md_key] = {"pure_kernel_grover": best_pure, "hybrid_kernel_sm_grover": best_hyb_wied}

    return {
        "instance": {"field": "F_4", "matrix": f"{m}x{n}", "r": r, "syndromes": k_par, "witness_bits": 2 * (m * r + r * (n - r))},
        "search_space_metadata": {
            "modes_evaluated": ["pure_kernel_search", "kernel_lin_elim", "kernel_plus_ksub_guess", "hybrid_kernel_support_minors"],
            "wp_range": [r + 1, m],
            "orientations": ["(wp, n)", "(n, wp)"],
            "np_c_candidates": ["ne", "max(r+2, ne-2)", "r+2"],
            "a_range": "0..min(k_sub, 20)",
            "b_range": f"1..{min(r + 1, 4)}",
            "num_configs_evaluated": len(configs),
        },
        "classical": {"min_wied_bits": round(c_best_wied, 2), "min_strassen_bits": round(c_best_str, 2), "cfg": c_cfg},
        "quantum_maxdepth": q_by_md,
    }


def aes128_nist_cat1_reference() -> dict[str, Any]:
    """
    Primary-source NIST Category 1 AES-128 Grover reference from Jaques, Naehrig,
    Roetteler, and Virdia (EUROCRYPT 2020, arXiv:1910.01700, Table 13(a), full G-cost).
    """
    jnrv_rows = {
        "unbounded": (1.34, 83, "1.34 * 2^83"),
        "MAXDEPTH_2^40": (1.07, 117, "1.07 * 2^117"),
        "MAXDEPTH_2^64": (1.07, 93, "1.07 * 2^93"),
        "MAXDEPTH_2^96": (1.34, 83, "1.34 * 2^83"),
    }
    return {
        "oracle_model": {
            "source": "Jaques, Naehrig, Roetteler, Virdia (EUROCRYPT 2020, arXiv:1910.01700, Table 13(a))",
            "metric": "AES-128 Grover full G-cost (total gates under MAXDEPTH)",
            "table_13a_values": {k: expr for k, (_, _, expr) in jnrv_rows.items()},
        },
        **{
            md_key: {
                "feasible": True,
                "gate_cost_log2": round(math.log2(coeff) + exp, 2),
                "jnrv20_table_13a_g_cost": expr,
            }
            for md_key, (coeff, exp, expr) in jnrv_rows.items()
        },
    }


def syzygy_corrected_sm_counts(
    m: int,
    n_p: int,
    k_dim: int,
    r: int,
    a: int,
    b: int,
) -> dict[str, Any]:
    """Compare BBC+20 Support-Minors counts against Bardet et al. 2022 Prop 7 syzygy-corrected counts."""
    p_ext = n_p - k_dim - 1
    n_pp = n_p - a
    k_pp = k_dim - a
    d_lin = math.comb(n_pp, r) - m * math.comb(p_ext, r)

    # BBC+20 original counts (exponent basis k' + b)
    c_kb_bbc = math.comb(k_pp + b, b)
    mb_bbc = d_lin * c_kb_bbc
    nb_bbc = -math.comb(p_ext, r) * c_kb_bbc
    for i in range(1, b + 1):
        t_n = math.comb(n_pp, r + i) if (r + i <= n_pp) else 0
        t_p = math.comb(p_ext, r + i) if (r + i <= p_ext) else 0
        nb_bbc += (1 if (i % 2 == 1) else -1) * (t_n - t_p) * math.comb(k_pp + b - i, b - i)

    # Bardet et al. 2022 Prop 7 syzygy-corrected counts (non-homogeneous principal basis k' + b - 1)
    c_kb_p7 = math.comb(k_pp + b - 1, b)
    mb_prop7 = d_lin * c_kb_p7
    nb_prop7 = -math.comb(p_ext, r) * c_kb_p7 - math.comb(p_ext + 1, r + b)
    for i in range(1, b + 1):
        t_n = math.comb(n_pp, r + i) if (r + i <= n_pp) else 0
        t_p = (m - 1) * (math.comb(p_ext, r + i) if (r + i <= p_ext) else 0)
        nb_prop7 += (1 if (i % 2 == 1) else -1) * (t_n - t_p) * math.comb(k_pp + b - i - 1, b - i)

    return {
        "m": m,
        "Np": n_p,
        "k": k_dim,
        "r": r,
        "a": a,
        "b": b,
        "p_ext": p_ext,
        "n_pp": n_pp,
        "k_pp": k_pp,
        "M_b_bbc20": mb_bbc,
        "N_b_bbc20": nb_bbc,
        "linearizable_bbc20": (nb_bbc >= mb_bbc - 1) and (mb_bbc > 1),
        "M_b_prop7": mb_prop7,
        "N_b_prop7": nb_prop7,
        "ratio_prop7": round(nb_prop7 / mb_prop7, 6) if mb_prop7 > 0 else 0.0,
        "linearizable_prop7": (nb_prop7 >= mb_prop7 - 1) and (mb_prop7 > 1),
    }


def f2_binary_maxminors_rect(
    m: int,
    n_tot: int,
    k_dim: int,
    r: int,
    a: int,
    omegas: tuple[float, ...] = (2.3715, 2.0, 2.807),
) -> dict[str, Any]:
    """Binary F_2 MaxMinors rectangular complexity N_eq * N_var^{omega - 1} (no spurious +log2(m))."""
    p_ext = n_tot - k_dim - 1
    n_pp = n_tot - a
    n_var = math.comb(n_pp, r)
    n_eq = m * math.comb(p_ext, r)
    assert n_eq > n_var > 0
    l_var = math.log2(n_var)
    l_eq = math.log2(n_eq)
    scores: dict[str, dict[str, float]] = {}
    for om in omegas:
        q_rect = 0.5 * a * r + om * l_var + (l_eq - l_var)
        q_sq = 0.5 * a * r + om * l_var
        c_rect = a * r + om * l_var + (l_eq - l_var)
        scores[f"w={om}"] = {
            "Q_rect_bits": round(q_rect, 2),
            "Q_square_bits": round(q_sq, 2),
            "C_rect_bits": round(c_rect, 2),
        }
    return {
        "instance": (m, n_tot, k_dim, r),
        "a": a,
        "N_var": n_var,
        "N_eq": n_eq,
        "log2_N_var": round(l_var, 4),
        "log2_N_eq": round(l_eq, 4),
        "scores": scores,
    }


def gl8_mixed_rsl_s3_analysis() -> dict[str, Any]:
    """Exact GL_8(F_2) Mixed-RSL s=3 kernel analysis on Rank-v7-Bal-Lane4 (L_A=8, L_B=21, d_2=11)."""
    def _qbinom(n_q: int, k_q: int) -> int:
        if k_q < 0 or k_q > n_q:
            return 0
        num = 1
        den = 1
        for i in range(k_q):
            num *= (1 << (n_q - i)) - 1
            den *= (1 << (i + 1)) - 1
        return num // den

    qb_8_3 = _qbinom(8, 3)
    nz_w = (1 << 21) - 1
    expected_pairs = nz_w * qb_8_3 * (2.0 ** (-33))

    p_rk_le5 = 0.0
    rank_probs: dict[str, float] = {}
    for rk in range(6):
        cnt = _qbinom(8, rk) * math.prod((1 << 11) - (1 << i) for i in range(rk))
        pr = cnt / float(1 << 88)
        p_rk_le5 += pr
        rank_probs[f"rk={rk}"] = pr

    expected_w_rk_le5 = nz_w * p_rk_le5
    paley_zygmund_lb = expected_w_rk_le5 / (expected_w_rk_le5 + 1.0 - p_rk_le5)
    assert qb_8_3 == 97155
    assert abs(expected_w_rk_le5 - 23.385952) < 1e-5
    assert paley_zygmund_lb >= 0.95899

    return {
        "qbinom_8_3": qb_8_3,
        "expected_w_T_pairs_s3": round(expected_pairs, 6),
        "expected_nonzero_w_rk_le_5": round(expected_w_rk_le5, 6),
        "paley_zygmund_lower_bound": round(paley_zygmund_lb, 7),
        "paley_zygmund_pct": round(paley_zygmund_lb * 100.0, 2),
        "joint_mrd_e2_mitigation": (
            "A [7,2] binary Gabidulin subcode C in F_2^{7x8} (dim 14) enforces rk_2(C_w) >= 6 "
            "for all 16,383 nonzero w, pinning dim ker(C_w) <= 2 and deterministically eliminating "
            "all s >= 3 zero-column kernel projections."
        ),
    }


def verify_lwr_h549_sharpness_witness() -> dict[str, Any]:
    """Constructive sharpness witness at H=549 proving H=548 is sharp for norm-only LWR DFR=0."""
    n, log_q, log_p, log_pv, b_bits = 944, 17, 14, 8, 4
    q, p, p_v = 1 << log_q, 1 << log_p, 1 << log_pv
    s = q // p
    s_v = (2 * q) // p_v
    r_vec = [-1] + [1] * 548 + [0] * (n - 549)
    s_vec = [1] * 7 + [-1] * 542 + [0] * (n - 549)
    x_vec = [7, 136] + [0] * (n - 2)
    y_vec = [87] + [7] * 6 + [0] * (n - 7)
    assert sum(abs(v) for v in r_vec) == 549 and sum(abs(v) for v in s_vec) == 549
    rx = sum(r_vec[i] * x_vec[i] for i in range(n))
    ys = sum(y_vec[i] * s_vec[i] for i in range(n))
    assert rx == 129 and ys == 129

    # A = x * e_1^T + e_2 * (y - 129 * e_1^T) mod q -> A*S = x and R*A = y
    a_r0 = [(x_vec[0] if j == 0 else 0) % q for j in range(n)]
    a_r1 = [((x_vec[1] if j == 0 else 0) + (y_vec[j] - (129 if j == 0 else 0))) % q for j in range(n)]
    b_vec = [sum(a_r0[j] * s_vec[j] for j in range(n)) % q // s, sum(a_r1[j] * s_vec[j] for j in range(n)) % q // s] + [0] * (n - 2)
    u_vec = [((r_vec[0] * a_r0[j] + r_vec[1] * a_r1[j]) % q) // s for j in range(n)]

    rb = sum(r_vec[i] * b_vec[i] for i in range(n))
    us = sum(u_vec[j] * s_vec[j] for j in range(n))
    w_2q = (2 * s * rb + (s - 1) * sum(r_vec)) % (2 * q)
    u_2q = (2 * s * us + (s - 1) * sum(s_vec)) % (2 * q)
    v_pv = w_2q // s_v  # message z = 0
    d_4q = (2 * s_v * v_pv + (s_v - 1) - 2 * u_2q) % (4 * q)
    m_hat = ((d_4q + ((2 * q) >> b_bits)) % (4 * q)) >> ((log_q + 2) - b_bits)
    assert (w_2q, v_pv, d_4q, m_hat) == (4101, 4, 16385, 1)
    return {
        "n": n,
        "H": 549,
        "Rx": rx,
        "yS": ys,
        "W_2q": w_2q,
        "V": v_pv,
        "D_4q": d_4q,
        "decoded_symbol_for_0": m_hat,
        "H_548_norm_only_sharp": True,
    }


def alice_multicol_rank_loss_prob(d: int = 9, n_tot: int = 95, num_cols: int = 8) -> dict[str, Any]:
    """Exact Decimal probability that any of num_cols random Alice public columns loses rank < d."""
    getcontext().prec = 100
    prod_ok = Decimal(1)
    p_1col = Decimal(0)
    two = Decimal(2)
    for i in range(d):
        t = two ** (i - n_tot)
        p_1col += prod_ok * t
        prod_ok *= Decimal(1) - t
    p_all = Decimal(1) - (Decimal(1) - p_1col) ** num_cols
    ln2 = two.ln()
    return {
        "d": d,
        "n_tot": n_tot,
        "num_cols": num_cols,
        "log2_p_1col": round(float(p_1col.ln() / ln2), 4),
        "log2_p_8cols": round(float(p_all.ln() / ln2), 4),
    }


def main() -> None:
    results = {
        "leg1_lwr": analyze_leg1_lwr(),
        "leg2_rank": analyze_leg2_rank(),
        "witness_quantum_and_dinur": {
            "aes128_cat1_ref": aes128_nist_cat1_reference(),
            "f2_mq_168": analyze_f2_mq(168, 168),
            "f16_mq_52": analyze_f16_mq(52, 52),
            "f4_minrank_25x25_r3": analyze_f4_minrank(25, 25, 3, 141),
            "f4_minrank_28x28_r3": analyze_f4_minrank(28, 28, 3, 159),
        },
        "phase8_addenda": {
            "support_minors_prop7": {
                "(a=8,b=1)": syzygy_corrected_sm_counts(173, 95, 44, 9, 8, 1),
                "(a=3,b=5)": syzygy_corrected_sm_counts(173, 95, 44, 9, 3, 5),
            },
            "f2_binary_maxminors_a10": f2_binary_maxminors_rect(173, 95, 44, 9, 10, (2.3715, 2.0)),
            "gl8_mixed_rsl_s3": gl8_mixed_rsl_s3_analysis(),
            "lwr_h549_sharpness_witness": verify_lwr_h549_sharpness_witness(),
            "alice_8col_rank_loss": alice_multicol_rank_loss_prob(9, 95, 8),
        },
    }
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
