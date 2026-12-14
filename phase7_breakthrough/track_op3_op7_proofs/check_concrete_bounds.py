#!/usr/bin/env python3
"""
Concrete Security-Bounds & Zero-Knowledge Simulator Verification Script
for Track OP3 / OP7 / Conjecture 4.5 (`phase7_breakthrough/track_op3_op7_proofs/`).

Executes with `python -B` (read-only imports from `phase5_horizon/analysis` and
`phase6_frontier/h2_4_dual_cat1`) and checks:
  1. Conjecture 4.5 (Dual KEM): LWR & Rank gamma-spreadness, A-matrix injectivity
     union bound, sorting-network tie/min-entropy bounds, Leg-2 sampler rare events,
     v6-Dual-Cat1 Gabidulin minimum-distance canonicality, and live toy checks.
  2. OP 7 (InkPool-LRS-Tensor-128): exact witness/constraint/signature accounting,
     Stage-1/Stage-2 bounds, zero-key exclusion necessity demo, quantum collision
     costs (BHT, CNS, Algebraic Differential-Linearization + Grover + MAXDEPTH),
     and live toy F: F_2^16 -> F_2^24 differential linearization experiment.
  3. OP 3 (VOLEitH/TCitH Signatures): exact (q_H, q_S) EUF-CMA classical ROM & QROM
     bounds across all 6 production profiles, plus a LIVE witness-free capped-cover
     ZK simulator verified against the real unmerged & hardened-merged verifiers.
"""

from __future__ import annotations

import hashlib
import math
import os
import sys
import unittest.mock
from pathlib import Path
from typing import Any

import numpy as np

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
P5_ANALYSIS = REPO_ROOT / "phase5_horizon" / "analysis"
P6_DUAL = REPO_ROOT / "phase6_frontier" / "h2_4_dual_cat1"
for _p in (str(P5_ANALYSIS), str(P6_DUAL)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import axis5a_sig_design as sig_mod  # noqa: E402
import axis5b_kem_design as kem_mod  # noqa: E402
import axis5c_privacy_design as priv_mod  # noqa: E402
import dual_cat1_proto as cat1_mod  # noqa: E402

# ============================================================================
# PART 1: CONJECTURE 4.5 (DUAL KEM) CONCRETE BOUNDS & CHECKS
# ============================================================================

def lwr_shell_size(n: int, h1: int, h2: int, h3: int) -> int:
    h0 = n - h1 - h2 - h3
    return (math.factorial(n) // (math.factorial(h1) * math.factorial(h2) * math.factorial(h3) * math.factorial(h0))) << (
        h1 + h2 + h3
    )


def analyze_conjecture_4_5() -> dict[str, Any]:
    print("=" * 88)
    print("[1] Conjecture 4.5 — Dual KEM Concrete Spreadness, Injectivity & ROM Bounds")
    print("=" * 88)

    lwr_profiles = [
        kem_mod.ALIQUOT_LWR_V5_TOY,
        kem_mod.ALIQUOT_LWR_V5_BAL_128,
        kem_mod.ALIQUOT_LWR_V5_MID_128,
        kem_mod.ALIQUOT_LWR_V5_LOWPK_128,
        cat1_mod.ALIQUOT_LWR_V6_CAT1_LOWPK_128,
        cat1_mod.ALIQUOT_LWR_V6_CAT1_BAL_128,
    ]
    lwr_stats: dict[str, Any] = {}
    for lp in lwr_profiles:
        sh_sz = lwr_shell_size(lp.n, lp.h1, lp.h2, lp.h3)
        log2_sh = math.log2(sh_sz)
        n_nz = lp.h1 + lp.h2 + lp.h3
        # Exact tie probability of 56-bit uniform sort keys
        p_tie_union = math.comb(lp.n, 2) * (2.0**-56)
        log2_tie = math.log2(p_tie_union)
        # Strict conservative upper-bound rounding (toward zero) matching proof notes
        log2_tie_cons = math.ceil(log2_tie * 100.0) / 100.0
        # Per-column collision probability upper bound over uniform A in Z_q^{n x n}:
        # For r1 != r2 in S_h, |d_k| <= 6 => gcd(d_k, q) <= 4 => Pr_A[floor(r1*a/s)==floor(r2*a/s)] <= 2s/q
        # (Exact check across g in {1,2,4}: g=1 gives (2s-1)/q = 15/2^17; g=2,4 give 16/2^17 = 2s/q)
        col_log2 = math.log2((2 * lp.scale_s) / lp.q)  # -13.0 for q=2^17, s=8
        total_coll_log2 = lp.n * col_log2
        # Union over all unordered pairs in S_h: C(|S_h|, 2) * (2s/q)^n
        pair_log2 = 2.0 * log2_sh - 1.0
        bad_a_log2 = pair_log2 + total_coll_log2
        bad_a_log2_cons = math.ceil(bad_a_log2 * 10.0) / 10.0
        assert bad_a_log2 < (-8000.0 if lp.n >= 944 else -500.0), f"A-injectivity margin unexpected on {lp.name}: {bad_a_log2}"

        # Verify unconditional tie-aware duplicate-key min-entropy loss < 1e-9 bits/row
        tie_excess = 0.0
        p_t = p_tie_union
        for s_dup in range(1, 20):
            tie_excess += ((4.0 * p_t) ** s_dup) / math.factorial(s_dup)
        tie_aware_loss_bits = math.log2(1.0 + tie_excess)
        assert tie_aware_loss_bits < 1e-9, f"Unexpected tie-aware loss: {tie_aware_loss_bits}"
        # Stronger sorting-permutation raw entropy bound Pr[R = r0] <= e^{p_tie} / |S_h|
        gamma_1_perm = lp.nbar_b * (log2_sh - p_tie_union / math.log(2.0))
        if lp.n == 944:
            expected_perm = {6: 10580.8167, 8: 14107.7556, 11: 19398.1640, 16: 28215.5112}
            if lp.nbar_b in expected_perm:
                assert abs(gamma_1_perm - expected_perm[lp.nbar_b]) < 0.01
        # Conservative sign-only min-entropy lower bound (ignoring sort permutation entropy!)
        gamma_1_signs_only = n_nz * lp.nbar_b
        # Full ideal uniform shell entropy across nbar_b rows
        gamma_1_ideal = log2_sh * lp.nbar_b
        # Check exact spare bits in LWR CT
        u_spare = (lp.u_bytes * 8) - (lp.nbar_b * lp.n * lp.log_p)
        v_spare = (lp.v_bytes * 8) - (lp.nbar_b * lp.nbar_a * lp.log_pv)
        lwr_stats[lp.name] = {
            "log2_Sh": round(log2_sh, 4),
            "n_nz": n_nz,
            "log2_tie_prob": round(log2_tie, 4),
            "log2_tie_prob_conservative": log2_tie_cons,
            "tie_aware_entropy_loss_bits": tie_aware_loss_bits,
            "log2_bad_A_inj_union": round(bad_a_log2, 2),
            "log2_bad_A_inj_union_conservative": bad_a_log2_cons,
            "gamma1_signs_only_bits": gamma_1_signs_only,
            "gamma1_perm_bits": round(gamma_1_perm, 4),
            "gamma1_ideal_bits": round(gamma_1_ideal, 2),
            "u_spare_bits": u_spare,
            "v_spare_bits": v_spare,
        }
        print(
            f"  LWR {lp.name:28s} | log2|S_h|={log2_sh:8.4f} | tie<2^{log2_tie_cons:6.2f} | "
            f"Pr[non-inj A]<2^{bad_a_log2_cons:8.1f} | signs={gamma_1_signs_only:5d}b | "
            f"ideal={gamma_1_ideal:8.1f}b | CT spare=({u_spare},{v_spare})"
        )

    rank_profiles = [
        kem_mod.ALIQUOT_RANK_V5_TOY,
        kem_mod.ALIQUOT_RANK_V5_BAL_128,
        kem_mod.ALIQUOT_RANK_V5_COMPACTPK_128,
        kem_mod.ALIQUOT_RANK_V5_STDE2_128,
        kem_mod.ALIQUOT_RANK_V7_BAL_LANE4,
    ]
    rank_stats: dict[str, Any] = {}
    for rp in rank_profiles:
        d2_eff = rp.d_2 if rp.independent_f2 else rp.d_b
        e1_bits = rp.d_b * rp.l_b * rp.n
        e2_bits = d2_eff * rp.l_b * rp.l_a
        gamma_2_raw = e1_bits + e2_bits
        u_spare = (rp.u_bytes * 8) - (rp.l_b * rp.n * rp.m)
        v_spare = (rp.v_bytes * 8) - (rp.l_b * rp.l_a * rp.m)
        d_min_gab = rp.n_gab - rp.k_gab + 1
        assert d_min_gab > 2 * rp.t_gab
        samp = kem_mod.rank_sampler_bad_event_stats(
            rp.m, rp.d_a, rp.d_b, rp.d_2, rp.n_gab, rp.independent_f2
        )
        # Verify exact GrassmannU2LU1.lean TVD and Pr[1 in F] formulas + p_rank
        from decimal import Decimal, getcontext

        getcontext().prec = 100

        def _dec_fail(dim: int, cols: int) -> Decimal:
            prod_ok = Decimal(1)
            p_fail = Decimal(0)
            for j_idx in range(dim):
                term = Decimal(2) ** (j_idx - cols)
                p_fail += prod_ok * term
                prod_ok *= Decimal(1) - term
            return p_fail

        def _dec_pr1(dim: int, m_deg: int) -> Decimal:
            return (Decimal(2**dim - 1) / Decimal(2**m_deg)) + Decimal(2) ** (dim - 2 * m_deg)

        p_rank_dec = _dec_fail(rp.d_2, rp.n_gab)
        p_a_dec = _dec_pr1(rp.d_a, rp.m)
        p_b_dec = _dec_pr1(rp.d_b, rp.m)
        p_f2_dec = _dec_pr1(rp.d_2, rp.m) if rp.independent_f2 else Decimal(0)
        delta_dec = p_a_dec + p_b_dec + p_f2_dec + p_rank_dec
        tv_joint = _dec_fail(rp.d_a, rp.m - rp.d_a) + _dec_fail(rp.d_b, rp.m - rp.d_b) + (
            _dec_fail(rp.d_2, rp.m - rp.d_2) if rp.independent_f2 else Decimal(0)
        )
        ln2_d = Decimal(2).ln()
        decoupled_delta_log2 = float(delta_dec.ln() / ln2_d)
        rank_stats[rp.name] = {
            "e1_bits": e1_bits,
            "e2_bits": e2_bits,
            "gamma2_raw_bits": gamma_2_raw,
            "u_spare_bits": u_spare,
            "v_spare_bits": v_spare,
            "d_min_gab": d_min_gab,
            "2_t_gab": 2 * rp.t_gab,
            "sampler_bad_events": samp,
            "p_rank_log2_exact": round(float(p_rank_dec.ln() / ln2_d), 6),
            "decoupled_delta_log2": round(decoupled_delta_log2, 4),
            "u2lu1_tvd_joint_log2": round(float(tv_joint.ln() / ln2_d), 4),
        }
        samp_q1_cons = math.ceil(float(samp["log2_pr_any_bad_event_union"]) * 100.0) / 100.0
        print(
            f"  Rank {rp.name:27s} | E1={e1_bits:4d}b E2={e2_bits:4d}b (sum={gamma_2_raw:4d}b) | "
            f"d_min={d_min_gab}>2t={2*rp.t_gab} | CT spare=({u_spare},{v_spare}) | "
            f"samp(Q=1)<2^{samp_q1_cons:.2f}"
        )

    # Check exact Cat-1 Gab[150,2] cross-message collision impossibility and live tamper
    toy_cat1 = cat1_mod.ALIQUOT_V6_DUAL_CAT1_TOY
    kem_cat1 = cat1_mod.AliquotV6DualCat1KEM(toy_cat1)
    pk_c1, sk_c1 = kem_cat1.keygen(b"conj45-cat1-test")
    det = kem_cat1.encaps_detailed(pk_c1, b"conj45-cat1-enc")
    ct_c1, ss_c1 = det["ct"], det["ss"]
    assert kem_cat1.decaps(sk_c1, ct_c1) == ss_c1
    # Verify non-zero spare bits in Rank CT (if any) are strictly rejected by ReEnc comparison
    v_spare_toy = (toy_cat1.rank.v_bytes * 8) - (toy_cat1.rank.l_b * toy_cat1.rank.l_a * toy_cat1.rank.m)
    if v_spare_toy > 0:
        bad_spare = bytearray(ct_c1)
        bad_spare[-1] ^= 0x80
        assert kem_cat1.decaps(sk_c1, bytes(bad_spare)) != ss_c1
    # Verify non-canonical upper 128 bits in Rank plaintext fail ReEnc equality
    ct2_noncanon = kem_cat1.leg_rank.pke_encrypt(
        pk_c1[toy_cat1.lwr.pk_bytes :], det["m2"] + b"\x01" + b"\x00" * 15, det["theta2"]
    )
    assert kem_cat1.decaps(sk_c1, det["ct1"] + ct2_noncanon) != ss_c1
    print("  Live v6-Dual-Cat1-Toy canonicality & spare-bit rejection checks: PASS")

    # Concrete Classical ROM & QROM error terms at q in {2^40, 2^64, 2^80}
    rom_table: dict[str, Any] = {}
    for q_exp in (40, 64, 80):
        q = 2.0**q_exp
        # Classical ROM additive error (assuming q_M + q_split <= q, q_D <= q, XOF RO):
        # (q_M + q_split)/2^256 + q_D * ((q/2^256 + 2^-2466)*(q/2^256 + 2^-6660)) + 2^-8745
        prehash_err = q * (2.0**-256)
        unq_per_dec = (q * (2.0**-256) + 2.0**-2466) * (q * (2.0**-256) + 2.0**-6660)
        unq_single_leg = q * (2.0**-256) + 2.0**-6660
        q_dec_err_dual = q * unq_per_dec
        q_dec_err_single = q * unq_single_leg
        qrom_o2h_prehash = q * (2.0**-128)
        qrom_two_sided_hidden = min(1.0, 8.0 * (q**2) * (2.0**-256))
        qrom_hct_coll = (q**3) * (2.0**-256)
        qrom_fct_54 = min(1.0, 54.0 * ((2.0 * q + 3.0) ** 3) * (2.0**-256))
        if q_exp == 64:
            assert abs(math.log2(unq_single_leg * q) - (-128.0)) < 1e-9
            assert abs(math.log2(qrom_two_sided_hidden) - (-125.0)) < 1e-9
        rom_table[f"q=2^{q_exp}"] = {
            "classical_prehash_log2": round(math.log2(prehash_err), 2),
            "classical_unqueried_dual_log2": round(math.log2(q_dec_err_dual), 2),
            "classical_unqueried_single_leg_log2": round(math.log2(q_dec_err_single), 2),
            "qrom_o2h_prehash_log2": round(math.log2(qrom_o2h_prehash), 2),
            "qrom_two_sided_hidden_log2": round(math.log2(qrom_two_sided_hidden), 2),
            "qrom_hct_coll_log2": round(math.log2(qrom_hct_coll), 2),
            "qrom_fct_54_log2": round(math.log2(qrom_fct_54), 2),
            "qrom_v8_hrej_eps_ct": 0.0,
        }
        print(
            f"  At q=2^{q_exp:2d} | CROM: prehash=2^{math.log2(prehash_err):6.1f}, "
            f"unq_dual=2^{math.log2(q_dec_err_dual):7.1f}, unq_1leg=2^{math.log2(q_dec_err_single):6.1f} | "
            f"QROM: O2H=2^{math.log2(qrom_o2h_prehash):6.1f}, Hct_coll=2^{math.log2(qrom_hct_coll):6.1f}"
        )
    return {"lwr": lwr_stats, "rank": rank_stats, "query_bounds": rom_table}


# ============================================================================
# PART 2: OP 7 (LRS-TENSOR-128) CONCRETE BOUNDS & QUANTUM COLLISION ANALYSIS
# ============================================================================

def gf2_rank_rows(rows: list[int]) -> int:
    pivs: dict[int, int] = {}
    for x in rows:
        v = x
        while v:
            msb = v.bit_length() - 1
            p = pivs.get(msb)
            if p is None:
                pivs[msb] = v
                break
            v ^= p
    return len(pivs)


def gf2_solve(mat_rows: list[int], rhs_bits: int, n_cols: int) -> int | None:
    """Solve M * s = rhs over F_2 where mat_rows[i] has n_cols bits (LSB=col 0). Returns one solution or None."""
    pivs: dict[int, tuple[int, int]] = {}
    for row_idx, r_val in enumerate(mat_rows):
        v = r_val
        b = (rhs_bits >> row_idx) & 1
        for col, (prow, pb) in pivs.items():
            if (v >> col) & 1:
                v ^= prow
                b ^= pb
        if v == 0:
            if b != 0:
                return None
            continue
        pivs[v.bit_length() - 1] = (v, b)
    s = 0
    for col in sorted(pivs.keys()):
        prow, pb = pivs[col]
        parity = (prow & s).bit_count() & 1
        if parity ^ pb:
            s |= 1 << col
    return s


def analyze_op7_lrs() -> dict[str, Any]:
    print("\n" + "=" * 88)
    print("[2] OP 7 — InkPool-LRS-Tensor-128 Accounting, Zero-Key Demo & Quantum Collision on F")
    print("=" * 88)

    for lp in (priv_mod.INKPOOL_LRS_128, priv_mod.INKPOOL_LRS_128_FAST):
        tau = lp.vole.tau
        p_hchk = math.comb(tau, 2) * (2.0 ** (-(8 * lp.vole.h_chk_bytes)))
        p_chi = tau * (2.0**-256)
        s1_bits = -math.log2(p_hchk + p_chi)
        s2_bits = lp.vole.b_chal_bits + lp.vole.w_grind - 2
        # Exact constraint count from _build_lrs_deg4_callback + pad_zero_bits:
        # 4*(1 sum + 32 bool + 496 ortho) = 2116; + <=4 prefix guards; + 4 tensor lanes;
        # + 20 Rain256DM (3*2*3 + 2); + 2 witness byte-padding bits (1168 - 1166 = 2)
        pad_bits = lp.wit_bytes * 8 - lp.wit_bits
        assert lp.wit_bits == 1166 and lp.wit_bytes == 146 and pad_bits == 2
        ell_bytes_exact = lp.wit_bytes + lp.vole.h_chk_bytes + 96
        assert ell_bytes_exact == 274 and ell_bytes_exact * 8 == 2192
        proof_bytes_exact = (
            16
            + 4
            + 32
            + ell_bytes_exact
            + (tau - 1) * ell_bytes_exact
            + lp.vole.t_open * 16
            + tau * 32
        )
        assert 32 + proof_bytes_exact == lp.sig_bytes
        assert s2_bits == 128
        n_eq_full = 2116 + 0 + lp.n_pk_lanes + 20 + pad_bits
        n_eq_nonfull = 2116 + 4 + lp.n_pk_lanes + 20 + pad_bits
        print(
            f"  {lp.name:18s} | PK={lp.pk_bytes}B Sig={lp.sig_bytes}B | wit={lp.wit_bits}b (+{pad_bits}b pad) | "
            f"eqs={n_eq_full}..{n_eq_nonfull} | S1={s1_bits:.4f}b | S2={s2_bits:.2f}b"
        )
        assert abs(s1_bits - lp.stage1_union_bits) < 1e-9

    # Live constraint count check for InkPool-LRS-128 at R=8
    lrs_prod = priv_mod.InkPoolLRS(priv_mod.INKPOOL_LRS_128)
    pks_8 = [lrs_prod.keygen()[0] for _ in range(8)]
    rt_8 = lrs_prod.prepare_ring_tensor(pks_8)
    cb_8 = priv_mod.Deg4QuickSilverBuilder(False, enforce_prover_zero=False)
    wp_prod = lrs_prod.params.wit_bytes * 8
    w_dummy = priv_mod.BitWireVec(False, np.zeros(wp_prod, dtype=np.uint8), np.zeros((wp_prod, 2), dtype=np.uint64), None)
    lrs_prod._build_lrs_deg4_callback(rt_8, b"\x00" * 32, np.zeros((3, 256), dtype=np.uint8))(
        cb_8, w_dummy.slice(0, lrs_prod.params.wit_bits), b"\x00" * 32
    )
    cb_8.add_zero_poly(priv_mod.PolyWireVec.from_bitwire_scalars(w_dummy.slice(lrs_prod.params.wit_bits, wp_prod), None))
    assert cb_8.total_constraints == 2146, f"Expected 2146 constraints at R=8, got {cb_8.total_constraints}"

    # Zero-key exclusion necessity & live Admit enforcement demo on Toy LRS:
    lrs_toy = priv_mod.InkPoolLRS(priv_mod.INKPOOL_LRS_TOY)
    pk_honest, _sk_honest = lrs_toy.keygen(b"honest-user-1")
    pk_zero = b"\x00" * priv_mod.INKPOOL_LRS_TOY.pk_bytes
    ring_with_zero = [pk_zero, pk_honest]
    # Confirm F(0)=0 and G(0)=0 creates a trivial s=0 preimage when pk=0 is NOT blocked:
    s_zero = np.zeros(priv_mod.INKPOOL_LRS_TOY.n_s_bits, dtype=np.uint8)
    _pk_z_bits, k_z_bits = lrs_toy._eval_quad_crs(s_zero)
    assert np.all(_pk_z_bits == 0) and np.all(k_z_bits == 0)
    # Confirm production Admit (prepare_ring_tensor) now actively rejects pk_i == 0:
    rejected_zero = False
    try:
        lrs_toy.prepare_ring_tensor(ring_with_zero)
    except ValueError:
        rejected_zero = True
    assert rejected_zero, "Expected prepare_ring_tensor to reject all-zero public key"
    print("  Zero-key F(0)=0 trap confirmed & live Admit pk!=0 rejection: PASS")

    # Quantum collision attack evaluation on F: F_2^264 -> F_2^424
    n_s, m_pk = 264, 424
    bht_log2 = m_pk / 3.0
    cns_log2 = 2.0 * m_pk / 5.0
    cns_mem_log2 = m_pk / 5.0
    diff_codim = m_pk - (n_s - 1)  # 424 - 263 = 161
    exp_coll_pairs_log2 = 2 * n_s - 1 - m_pk  # 527 - 424 = 103
    grover_iters_log2 = math.log2(math.pi / 4.0) + 0.5 * diff_codim
    # Reversible Gaussian elimination on m_pk x (n_s + 1) binary matrix:
    # Conservative gate model: ~ n_s * m_pk * (n_s / 2) ops (~2^23.8) + matrix build (~2^23.8)
    g_elim_ops = n_s * m_pk * (n_s // 2)
    g_build_ops = (n_s * (n_s - 1) // 2) * m_pk
    g_iter_total = g_elim_ops + g_build_ops
    g_iter_log2 = math.log2(g_iter_total)
    # Depth estimate per reversible Gaussian elimination: ~2^14 (parallelized column ops) to ~2^18 (low-ancilla)
    d_iter_opt_log2 = 14.0
    total_gates_no_maxdepth = grover_iters_log2 + g_iter_log2
    print(
        f"  F: F_2^{n_s} -> F_2^{m_pk} Quantum Collision Costs:\n"
        f"    - Generic BHT (QRAM 2^{bht_log2:.2f}): 2^{bht_log2:.2f} queries\n"
        f"    - Generic CNS (no QRAM, Mem 2^{cns_mem_log2:.1f}): 2^{cns_log2:.2f} queries\n"
        f"    - Algebraic Diff-Lin Grover: codim={diff_codim}b, ~2^{exp_coll_pairs_log2} pairs, "
        f"iters=2^{grover_iters_log2:.2f}, G_iter~2^{g_iter_log2:.2f}, total~2^{total_gates_no_maxdepth:.2f} gates"
    )
    jnrv20_aes_g_log2 = {
        96: math.log2(1.34 * (2.0**83)),
        64: math.log2(1.07 * (2.0**93)),
        40: math.log2(1.07 * (2.0**117)),
    }
    maxdepth_table: dict[str, Any] = {}
    for dmax_exp in (96, 64, 40):
        # Parallel Grover instances S = ceil((iters * D_iter / D_max)^2), clamped >= 1
        d_seq_serial = grover_iters_log2 + d_iter_opt_log2
        s_log2 = max(0.0, 2.0 * (d_seq_serial - dmax_exp))
        # Total gates = S * (iters / sqrt(S)) * G_iter = sqrt(S) * iters * G_iter
        tot_g_log2 = 0.5 * s_log2 + grover_iters_log2 + g_iter_log2
        # Primary-source JNRV20 (arXiv:1910.01700, Table 13(a)) AES-128 full G-cost
        aes_tot_g_log2 = jnrv20_aes_g_log2[dmax_exp]
        maxdepth_table[f"MAXDEPTH=2^{dmax_exp}"] = {
            "S_parallel_log2": round(s_log2, 2),
            "diffcoll_total_gates_log2": round(tot_g_log2, 2),
            "aes128_jnrv20_table13a_gates_log2": round(aes_tot_g_log2, 2),
        }
        print(
            f"      MAXDEPTH=2^{dmax_exp:2d}: S=2^{s_log2:6.2f}, DiffColl G=2^{tot_g_log2:6.2f} "
            f"(vs JNRV20 Table 13(a) AES-128 2^{aes_tot_g_log2:6.2f}, margin +{tot_g_log2 - aes_tot_g_log2:.2f}b)"
        )

    # Live toy F: F_2^16 -> F_2^24 differential linearization density & collision verification
    n_toy, m_toy = 16, 24
    rng = np.random.default_rng(20261210)
    n_pairs_toy = n_toy * (n_toy - 1) // 2
    q_cols = rng.integers(0, 1 << m_toy, size=n_pairs_toy, dtype=np.int64)
    l_cols = rng.integers(0, 1 << m_toy, size=n_toy, dtype=np.int64)
    iu, ju = np.triu_indices(n_toy, k=1)

    def eval_toy_f(s_int: int) -> int:
        out = 0
        for j in range(n_toy):
            if (s_int >> j) & 1:
                out ^= int(l_cols[j])
        for idx in range(n_pairs_toy):
            if ((s_int >> int(iu[idx])) & 1) and ((s_int >> int(ju[idx])) & 1):
                out ^= int(q_cols[idx])
        return out

    # Precompute bilinear matrix B[a, b] for F_toy
    b_mat = np.zeros((n_toy, n_toy), dtype=np.int64)
    for idx in range(n_pairs_toy):
        a, b = int(iu[idx]), int(ju[idx])
        b_mat[a, b] = int(q_cols[idx])
        b_mat[b, a] = int(q_cols[idx])

    trials = 16384
    hits = 0
    max_rk = 0
    verified_colls = 0
    for t_i in range(1, trials + 1):
        delta = t_i  # nonzero 16-bit delta
        # Build D_delta(s) = B_Q(s, delta) column-by-column in m_toy x n_toy row form
        cols_d = [0] * n_toy
        for b in range(n_toy):
            if (delta >> b) & 1:
                for a in range(n_toy):
                    cols_d[a] ^= int(b_mat[a, b])
        # Convert to m_toy rows of n_toy-bit ints
        d_rows = []
        for r_bit in range(m_toy):
            row_int = 0
            for c_bit in range(n_toy):
                if (cols_d[c_bit] >> r_bit) & 1:
                    row_int |= 1 << c_bit
            d_rows.append(row_int)
        rk = gf2_rank_rows(d_rows)
        if rk > max_rk:
            max_rk = rk
        f_delta = eval_toy_f(delta)
        sol = gf2_solve(d_rows, f_delta, n_toy)
        if sol is not None:
            hits += 1
            s1 = sol
            s2 = s1 ^ delta
            assert s1 != s2 and eval_toy_f(s1) == eval_toy_f(s2)
            verified_colls += 1
    emp_rate = hits / trials
    pred_rate = 2.0 ** (-(m_toy - (n_toy - 1)))  # 2^-9
    assert max_rk <= n_toy - 1
    print(
        f"  Live Toy F: F_2^{n_toy}->F_2^{m_toy} Diff-Lin ({trials} deltas): "
        f"max_rk={max_rk}<={n_toy-1}, hits={hits}/{trials} ({emp_rate:.5f} vs 2^-{m_toy-(n_toy-1)}={pred_rate:.5f}), "
        f"verified_collisions={verified_colls}"
    )

    # Verify concrete (q_H, q_S, q_U) security template & m_pk=424 vs 520 trade-off
    lrs_concrete: dict[str, Any] = {}
    for qh_exp, qs_exp, qu_exp in ((64, 30, 20), (80, 40, 20)):
        qh_v = 2.0**qh_exp
        qs_v = 2.0**qs_exp
        qu_v = 2.0**qu_exp
        for lp in (priv_mod.INKPOOL_LRS_128, priv_mod.INKPOOL_LRS_128_FAST):
            tau_v = lp.vole.tau
            l_ggm = sum(1 << k for k in lp.vole.k_depths)
            w_approx = 2.0**24.7 if tau_v == 7 else 2.0**15.8
            s2_v = lp.vole.b_chal_bits + lp.vole.w_grind - 2
            # eps_zk including H_Rand terms (q_H/2^256 + q_S^2/2^257)
            eps_zk_v = (
                qh_v * (2.0**-256)
                + (qs_v**2) * (2.0**-257)
                + (qs_v**2) * (2.0**-129)
                + qh_v * (2.0**-128)
                + qs_v * (2.0 * qh_v + qs_v) * (2.0**-256)
                + qs_v * math.exp(-(2.0**32) / w_approx)
            )
            for tag_mode, i_fresh in (("NF", 1), ("Link", int(qu_v) + 1)):
                s1_v = qh_v * (
                    math.comb(tau_v, 2) * (2.0**-256)
                    + tau_v * (2.0**-256)
                    + qs_v * l_ggm * (2.0**-256)
                )
                s2_err = (qh_v + i_fresh) * (2.0 ** (-s2_v))
                coll_v = (
                    4.0 * ((qh_v + qs_v + i_fresh) ** 2)
                    + 3.0 * ((qh_v + (qs_v + i_fresh) * l_ggm) ** 2)
                ) * (2.0**-257)
                pre_v = (6.0 * qh_v + (4.0 + l_ggm) * i_fresh) * (2.0**-256)
                eps_ext_v = s1_v + s2_err + coll_v + pre_v
                lrs_concrete[f"{lp.name}_({qh_exp},{qs_exp},{qu_exp})_{tag_mode}"] = {
                    "eps_zk_log2": round(math.log2(eps_zk_v), 2),
                    "eps_ext_joint_log2": round(math.log2(eps_ext_v), 2),
                    "tag_coll_log2": round(math.log2((qu_v**2) * qs_v * (2.0**-256)), 2),
                }
        assert 2 * int(qu_v) < math.comb(int(qu_v), 2)

    qrom_pk_520_codim = 520 - 263
    qrom_pk_520_iters = math.log2(math.pi / 4.0) + 0.5 * qrom_pk_520_codim
    assert abs(qrom_pk_520_iters - 128.151) < 0.01

    return {
        "bht_log2": round(bht_log2, 2),
        "cns_log2": round(cns_log2, 2),
        "diff_codim": diff_codim,
        "grover_iters_log2": round(grover_iters_log2, 2),
        "g_iter_log2": round(g_iter_log2, 2),
        "total_gates_log2": round(total_gates_no_maxdepth, 2),
        "maxdepth": maxdepth_table,
        "toy_diffcoll": {"trials": trials, "hits": hits, "max_rk": max_rk, "pred_rate": pred_rate},
        "lrs_concrete_bounds": lrs_concrete,
        "m_pk_520_q128": {
            "pk_bytes": 65,
            "codim": qrom_pk_520_codim,
            "grover_iters_log2": round(qrom_pk_520_iters, 3),
            "bht_log2": round(520 / 3.0, 2),
            "cns_log2": round(2.0 * 520 / 5.0, 2),
        },
    }


# ============================================================================
# PART 3: OP 3 (SIGNATURE ROM BOUNDS & LIVE CAPPED-COVER ZK SIMULATOR)
# ============================================================================

def simulate_capped_cover_signature(
    signer: sig_mod.Axis5ASign,
    pk: bytes,
    message: bytes,
    ro_ch2_overrides: dict[bytes, bytes],
) -> bytes:
    """
    Witness-FREE Zero-Knowledge Simulator for BOTH unmerged (`tcith_subfield_qs`)
    and 144-bit hardened merged (`merged_btree_vole`) engines!
    Receives ONLY `(pk, message)` — NEVER touches `sk` or `seed_w` or witness `x`.
    """
    p = signer.params
    assert p.engine in ("tcith_subfield_qs", "merged_btree_vole")
    assert len(pk) == p.pk_bytes
    seed_h, y_raw = pk[:32], pk[32:]
    tr = sig_mod._shake256(b"InkPool-V5-PK|" + signer._param_tag + pk, 32)
    n, m, wb = p.n_dim, p.m_dim, p.wit_bytes

    # Step S1: Sample fresh salt16 and c_2 FIRST, then run the exact honest grinding
    # predicate (w_grind zero bits + nonzero if merged + cov(S) <= T_open) on H_Grind!
    salt16 = os.urandom(16)
    c_2 = os.urandom(32)
    nonce, deltas, punctures, delta_int, expected_cov_len = signer._grind_challenge2(c_2)

    # Step S2: Sample ONLY cover seeds uniformly (never generating root_seed!), expand
    # opened leaves, and sample uniform dummy 256-bit commitments for punctured leaves.
    cover = [os.urandom(16) for _ in range(expected_cov_len)]
    cover_bytes = sig_mod.pack_fixed_cover(cover, p.t_open)
    cover_unpacked = sig_mod.unpack_fixed_cover(cover_bytes, expected_cov_len, p.t_open)
    assert cover_unpacked is not None
    rec_leaves = sig_mod.reconstruct_complete_btree_v5(salt16, 0, p.total_leaves, punctures, cover_unpacked)
    assert rec_leaves is not None
    unopened_coms = os.urandom(p.tau * 32)
    u_all, h_com = signer._expand_opened_leaves_verifier(salt16, rec_leaves, punctures, unopened_coms)

    if p.engine == "tcith_subfield_qs":
        # Step S3 (Unmerged TCitH): Sample uniform d^{(e)} (spare bits zeroed) and a1^{(e)}
        d_list = []
        for _ in range(p.tau):
            d_e = bytearray(os.urandom(wb))
            if p.pad_zero_bits > 0:
                d_e[-1] &= (1 << (p.wit_bits & 7)) - 1
            d_list.append(bytes(d_e))
        d_all_bytes = b"".join(d_list)
        a1_all = np.frombuffer(os.urandom(p.tau * 17), dtype=np.uint8).reshape(p.tau, 17).copy()
        a1_bytes = a1_all.tobytes()

        h_1 = sig_mod._shake256(
            b"InkPool-V5-TCitH-Ch1|" + signer._param_tag + tr + message + salt16 + h_com + d_all_bytes, 32
        )
        chi_all = np.frombuffer(
            sig_mod._shake256(b"InkPool-V5-TCitH-Chi|" + signer._param_tag + h_1, p.tau * m * 17), dtype=np.uint8
        ).reshape(p.tau, m, 17)

        # Compute deterministic a0_hat from opened leaves & (d_all, a1_all) using verifier identity
        f_pairs, l_lin = signer._expand_mq2(seed_h)
        y_bits = np.unpackbits(np.frombuffer(y_raw, dtype=np.uint8), bitorder="little")[:m].astype(bool)
        tri_i, tri_j = np.triu_indices(n, k=1)
        wbits = p.wit_bits
        a0_hat_all = np.zeros((p.tau, 17), dtype=np.uint8)
        for e, k_e in enumerate(p.k_depths):
            n_v = 1 << k_e
            hidden_d = deltas[e]
            z_e = sig_mod.chal_int_to_gf136(hidden_d)
            z_e_sq = sig_mod.gf136_mul_one(z_e, z_e)
            pos_arr = [p.leaf_pos(e, d) for d in range(n_v)]
            u_e = u_all[pos_arr]
            u_e_wit_bits = np.unpackbits(u_e[:, :wb], axis=1, bitorder="little")[:, :wbits]
            u_e_qs = u_e[:, wb:]
            w_idx = np.arange(n_v, dtype=np.uint32) ^ np.uint32(hidden_d)
            q_raw_bits = np.zeros((wbits, 136), dtype=np.uint8)
            q_star_e = np.zeros(17, dtype=np.uint8)
            for beta in range(k_e):
                mask = ((w_idx >> beta) & 1) == 1
                q_raw_bits[:, beta] = np.bitwise_xor.reduce(u_e_wit_bits[mask], axis=0)
                qs_sum_b = np.bitwise_xor.reduce(u_e_qs[mask], axis=0)
                q_star_e ^= sig_mod.gf136_mul_one(qs_sum_b, sig_mod.chal_int_to_gf136(1 << beta))
            q_raw_u8 = np.packbits(q_raw_bits, axis=1, bitorder="little").reshape(wbits, 17)
            d_e_bits = np.unpackbits(np.frombuffer(d_all_bytes[e * wb : (e + 1) * wb], dtype=np.uint8), bitorder="little")[:wbits]
            q_e = q_raw_u8 ^ (d_e_bits[:, None] * z_e[None, :])
            w_pairs_e = sig_mod.f2_mat_mul_tags_bytes(f_pairs, chi_all[e])
            l_w_e = sig_mod.f2_mat_mul_tags_bytes(l_lin, chi_all[e])
            wq_j = sig_mod.gf136_mul_batch(w_pairs_e, q_e[tri_j])
            qr_mat = np.zeros((n, 17), dtype=np.uint8)
            np.bitwise_xor.at(qr_mat, tri_i, wq_j)
            quad_sum = np.bitwise_xor.reduce(sig_mod.gf136_mul_batch(q_e, qr_mat), axis=0)
            lin_sum = np.bitwise_xor.reduce(sig_mod.gf136_mul_batch(l_w_e, q_e), axis=0)
            y_chi = np.bitwise_xor.reduce(chi_all[e][y_bits], axis=0) if np.any(y_bits) else np.zeros(17, dtype=np.uint8)
            q_eval = q_star_e ^ quad_sum ^ sig_mod.gf136_mul_one(z_e, lin_sum) ^ sig_mod.gf136_mul_one(z_e_sq, y_chi)
            a0_hat_all[e] = q_eval ^ sig_mod.gf136_mul_one(z_e, a1_all[e])

        h_v = sig_mod._shake256(b"InkPool-V5-TCitH-Hv|" + signer._param_tag + a0_hat_all.tobytes(), 32)
        ch2_in = b"InkPool-V5-TCitH-Ch2|" + signer._param_tag + h_1 + a1_bytes + h_v
        assert ch2_in not in ro_ch2_overrides
        ro_ch2_overrides[ch2_in] = c_2
        return salt16 + nonce.to_bytes(4, "little") + c_2 + d_all_bytes + a1_bytes + cover_bytes + unopened_coms

    # Step S3 (Merged VOLEitH): Sample uniform d_0, c_corrs (spare bits zeroed), u_tilde (18B), a1 (17B)
    d_0_arr = bytearray(os.urandom(wb))
    if p.pad_zero_bits > 0:
        d_0_arr[-1] &= (1 << (p.wit_bits & 7)) - 1
    d_0 = bytes(d_0_arr)

    c_corr_chunks = []
    for _ in range(p.tau - 1):
        ce = bytearray(os.urandom(p.ell_bytes))
        if p.pad_zero_bits > 0:
            ce[wb - 1] &= (1 << (p.wit_bits & 7)) - 1
        c_corr_chunks.append(bytes(ce))
    c_corrs = b"".join(c_corr_chunks)
    u_tilde = os.urandom(18)
    a1_bytes = os.urandom(17)

    # Reconstruct q_raw, v_tilde_chk, a0_hat deterministically as the verifier does
    q_bits_136 = np.zeros((p.ell_vole, 136), dtype=np.uint8)
    bit_off = 0
    for e, k_e in enumerate(p.k_depths):
        n_v = 1 << k_e
        hidden_d = deltas[e]
        pos_list = [p.leaf_pos(e, d) for d in range(n_v)]
        u_e_bits = np.unpackbits(u_all[pos_list], axis=1, bitorder="little")[:, : p.ell_vole]
        w_idx = np.arange(n_v, dtype=np.uint32) ^ np.uint32(hidden_d)
        c_e_bits = (
            np.unpackbits(
                np.frombuffer(c_corrs[(e - 1) * p.ell_bytes : e * p.ell_bytes], dtype=np.uint8),
                bitorder="little",
            )[: p.ell_vole]
            if e >= 1
            else None
        )
        for beta in range(k_e):
            mask_rows = ((w_idx >> beta) & 1) == 1
            col_q = np.bitwise_xor.reduce(u_e_bits[mask_rows], axis=0)
            if c_e_bits is not None and ((hidden_d >> beta) & 1):
                col_q = col_q ^ c_e_bits
            q_bits_136[:, bit_off + beta] = col_q
        bit_off += k_e
    q_raw_u8 = np.packbits(q_bits_136, axis=1, bitorder="little").reshape(p.ell_vole, 17)

    h_1 = sig_mod._shake256(
        b"InkPool-V5-Ch1|" + signer._param_tag + tr + message + salt16 + h_com + d_0 + c_corrs, 32
    )
    wp = p.wit_padded_bits
    main_len = wp + 136
    h_chk_raw = np.frombuffer(
        sig_mod._shake128(b"InkPool-V5-Hchk|" + signer._param_tag + h_1, 144 * (main_len // 8)), dtype=np.uint8
    ).reshape(144, main_len // 8)
    h_chk_bits = np.unpackbits(h_chk_raw, axis=1, bitorder="little")[:, :main_len]
    chi_eq = np.frombuffer(
        sig_mod._shake256(b"InkPool-V5-Chi|" + signer._param_tag + h_1, m * 17), dtype=np.uint8
    ).reshape(m, 17)

    q_wit_raw_u8 = q_raw_u8[:wp]
    q_chk_u8 = q_raw_u8[wp : wp + 144]
    q_qs_u8 = q_raw_u8[wp + 144 :]
    q_main_u8 = np.vstack([q_wit_raw_u8, q_qs_u8])
    u_tilde_bits = np.unpackbits(np.frombuffer(u_tilde, dtype=np.uint8), bitorder="little")[:144]
    z_d = sig_mod.chal_int_to_gf136(delta_int)
    z_d_sq = sig_mod.gf136_mul_one(z_d, z_d)
    v_tilde_chk = sig_mod.f2_mat_mul_tags_bytes(h_chk_bits, q_main_u8) ^ q_chk_u8 ^ (u_tilde_bits[:, None] * z_d[None, :])

    d0_bits = np.unpackbits(np.frombuffer(d_0, dtype=np.uint8), bitorder="little")[: p.wit_bits]
    q_e = q_wit_raw_u8[: p.wit_bits] ^ (d0_bits[:, None] * z_d[None, :])
    q_star = np.bitwise_xor.reduce(sig_mod.gf136_mul_batch(sig_mod._GF136_BASIS, q_qs_u8), axis=0)

    f_pairs, l_lin = signer._expand_mq2(seed_h)
    w_pairs = sig_mod.f2_mat_mul_tags_bytes(f_pairs, chi_eq)
    l_w = sig_mod.f2_mat_mul_tags_bytes(l_lin, chi_eq)
    tri_i, tri_j = np.triu_indices(n, k=1)
    wq_j = sig_mod.gf136_mul_batch(w_pairs, q_e[tri_j])
    qr_mat = np.zeros((n, 17), dtype=np.uint8)
    np.bitwise_xor.at(qr_mat, tri_i, wq_j)
    quad_sum = np.bitwise_xor.reduce(sig_mod.gf136_mul_batch(q_e, qr_mat), axis=0)
    lin_sum = np.bitwise_xor.reduce(sig_mod.gf136_mul_batch(l_w, q_e), axis=0)
    y_bits = np.unpackbits(np.frombuffer(y_raw, dtype=np.uint8), bitorder="little")[:m].astype(bool)
    y_chi = np.bitwise_xor.reduce(chi_eq[y_bits], axis=0) if np.any(y_bits) else np.zeros(17, dtype=np.uint8)

    q_eval = q_star ^ quad_sum ^ sig_mod.gf136_mul_one(z_d, lin_sum) ^ sig_mod.gf136_mul_one(z_d_sq, y_chi)
    a0_hat = q_eval ^ sig_mod.gf136_mul_one(z_d, np.frombuffer(a1_bytes, dtype=np.uint8))

    h_v = sig_mod._shake256(b"InkPool-V5-Hv|" + signer._param_tag + v_tilde_chk.tobytes() + a0_hat.tobytes(), 32)
    ch2_in = b"InkPool-V5-Ch2|" + signer._param_tag + h_1 + u_tilde + a1_bytes + h_v
    assert ch2_in not in ro_ch2_overrides
    ro_ch2_overrides[ch2_in] = c_2
    return salt16 + nonce.to_bytes(4, "little") + c_2 + d_0 + u_tilde + a1_bytes + c_corrs + cover_bytes + unopened_coms


def analyze_op3_signatures() -> dict[str, Any]:
    print("\n" + "=" * 88)
    print("[3] OP 3 — Capped-Cover ZK Simulator Verification & Explicit (q_H, q_S) ROM Bounds")
    print("=" * 88)

    # Live witness-free ZK simulation check on BOTH unmerged TCitH and hardened merged VOLEitH toys!
    for tp in (sig_mod.INKPOOL_V5_MQ2_TCITH_TOY, sig_mod.INKPOOL_V5_MQ2_BTREE_TOY):
        signer = sig_mod.Axis5ASign(tp)
        pk, sk = signer.keygen(b"op3-zk-sim-test-" + tp.name.encode())
        ro_overrides: dict[bytes, bytes] = {}
        orig_shake256 = sig_mod._shake256

        def ro_shake256(
            data: bytes,
            length: int,
            ctr: Any = None,
            _overrides: dict[bytes, bytes] = ro_overrides,
            _orig: Any = orig_shake256,
        ) -> bytes:
            if data in _overrides:
                return _overrides[data][:length]
            return _orig(data, length, ctr)

        n_sim = 25
        sim_sigs = []
        sim_covs = []
        sim_zero_chals = 0
        with unittest.mock.patch.object(sig_mod, "_shake256", side_effect=ro_shake256):
            for idx in range(n_sim):
                msg = f"op3-sim-msg-{idx}".encode()
                s_sim = simulate_capped_cover_signature(signer, pk, msg, ro_overrides)
                assert len(s_sim) == tp.sig_bytes
                assert signer.verify(pk, msg, s_sim), f"ZK Simulator signature rejected on {tp.name} #{idx}!"
                # Inspect simulated challenge & cover size
                c2_sim = s_sim[20:52]
                nonce_sim = int.from_bytes(s_sim[16:20], "little")
                n_gbytes = 4 + ((tp.b_chal_bits + 7) // 8)
                dig = hashlib.shake_256(
                    b"InkPool-V5-Grind|" + signer._param_tag + c2_sim + nonce_sim.to_bytes(4, "little")
                ).digest(n_gbytes)
                res = signer._derive_deltas_from_digest(dig)
                assert res is not None
                _deltas, _punc, chal_int, cov_len = res
                assert cov_len <= tp.t_open
                if chal_int == 0:
                    sim_zero_chals += 1
                sim_covs.append(cov_len)
                sim_sigs.append(s_sim)
            # Confirm real signatures also verify under the same RO
            real_covs = []
            for idx in range(n_sim):
                msg = f"op3-real-msg-{idx}".encode()
                s_real = signer.sign(sk, msg)
                assert signer.verify(pk, msg, s_real)
                c2_r = s_real[20:52]
                nonce_r = int.from_bytes(s_real[16:20], "little")
                n_gbytes = 4 + ((tp.b_chal_bits + 7) // 8)
                dig = hashlib.shake_256(
                    b"InkPool-V5-Grind|" + signer._param_tag + c2_r + nonce_r.to_bytes(4, "little")
                ).digest(n_gbytes)
                res = signer._derive_deltas_from_digest(dig)
                assert res is not None
                real_covs.append(res[3])

        print(
            f"  LIVE ZK Simulator [{tp.name:25s}]: {n_sim}/{n_sim} PASS verify (0 witness used!) | "
            f"mean_cov(sim={np.mean(sim_covs):.2f}, real={np.mean(real_covs):.2f}, T_open={tp.t_open}) | "
            f"zero_chals={sim_zero_chals}"
        )

    # Verify exact conditional distribution of accepted challenges on tiny toy parameters
    # by testing 2,000 H_Grind acceptances vs exact uniform over admissible set
    tiny_prof = sig_mod.Axis5ASignParams(
        name="Tiny-Dist-Check",
        engine="tcith_subfield_qs",
        mode="f2_mq",
        m_dim=40,
        n_dim=40,
        r_rank=0,
        k_par=40,
        k_depths=(2, 2, 2),
        t_open=4,
        w_grind=2,
    )
    tiny_signer = sig_mod.Axis5ASign(tiny_prof)
    n_leaves = tiny_prof.total_leaves  # 3 * 4 = 12
    admissible = []
    for c_int in range(1 << tiny_prof.b_chal_bits):
        punc = [tiny_prof.leaf_pos(e, (c_int >> (2 * e)) & 3) for e in range(3)]
        if sig_mod.count_complete_steiner_cover(n_leaves, punc) <= tiny_prof.t_open:
            admissible.append(c_int)
    n_adm = len(admissible)
    counts_sim = dict.fromkeys(admissible, 0)
    for trial in range(4000):
        c2_t = hashlib.shake_256(f"dist-check-{trial}".encode()).digest(32)
        _n, _d, _p, c_int, _cl = tiny_signer._grind_challenge2(c2_t)
        assert c_int in counts_sim
        counts_sim[c_int] += 1
    expected_per = 4000.0 / n_adm
    chi2 = sum(((cnt - expected_per) ** 2) / expected_per for cnt in counts_sim.values())
    print(
        f"  Conditional Challenge Uniformity Check (64 total, {n_adm} with cov<=4, 4000 grind runs): "
        f"chi2={chi2:.2f} on df={n_adm-1} (expected ~{n_adm-1})"
    )

    # Exact EUF-CMA ROM Bounds across all 6 production profiles
    prod_profiles = [
        sig_mod.INKPOOL_V5_MQ2_FLOORBREAKER_128,
        sig_mod.INKPOOL_V5_TCITH_COMPACT_128,
        sig_mod.INKPOOL_V5_TCITH_TURBO_128,
        sig_mod.INKPOOL_V5_MQ2_TURBO_128,
        sig_mod.INKPOOL_V5_MQ16_TURBO_128,
        sig_mod.INKPOOL_V5_MR4_TURBO_128,
    ]
    prod_bounds: dict[str, Any] = {}
    print("\n  Production Profile Concrete EUF-CMA ROM Bounds:")
    for sp in prod_profiles:
        kz = sig_mod.kz20_soundness_estimator(sp)
        if sp.engine == "tcith_subfield_qs":
            p_stage1 = sp.tau * (2.0**-136)
            s1_bits = -math.log2(p_stage1)
            s2_bits = float(sum(d - 1 for d in sp.k_depths) + sp.w_grind)
        else:
            p_stage1 = math.comb(sp.tau, 2) * (2.0**-144) + sp.tau * (2.0**-136)
            s1_bits = -math.log2(p_stage1)
            s2_bits = float(sp.b_chal_bits + sp.w_grind - 1)
        p_stage2 = 2.0 ** (-s2_bits)

        # Evaluate at benchmark (q_H = 2^80, q_S = 2^40) and (q_H = 2^64, q_S = 2^30)
        q_benchmarks = {}
        for qh_exp, qs_exp in ((64, 30), (80, 40), (100, 40)):
            qh, qs = 2.0**qh_exp, 2.0**qs_exp
            eps_salt = (qs**2) * (2.0**-129)
            eps_ggm = qh * (2.0**-128) + (qs * qh) * (2.0**-256)
            eps_prog = qs * (qh + qs) * (2.0**-256)
            eps_exhaust_1salt = qs * math.exp(-(2.0**32) / (2.0**25))
            eps_coll = (4.0 * ((qh + qs) ** 2) + qh * (qh + 2.0 * qs)) * (2.0**-257)
            eps_leaf_coll_suf = 2.0 * ((qh + qs * sp.total_leaves + sp.total_leaves) ** 2) * (2.0**-257)
            eps_pre_guess = (4.0 * qh + 4.0) * (2.0**-256)
            eps_post_sim_leaf = qh * qs * sp.total_leaves * (2.0**-256)
            eps_suf_replay = (qh + 1.0) * (2.0 ** -(sp.b_chal_bits + sp.w_grind)) + (qh + sp.total_leaves) * (2.0**-256)
            eps_sound = qh * p_stage1 + qh * p_stage2
            eps_zk = eps_salt + eps_ggm + eps_prog + eps_exhaust_1salt
            eps_tot_euf = eps_zk + eps_coll + eps_pre_guess + eps_sound + eps_post_sim_leaf
            eps_tot_suf = eps_tot_euf + eps_leaf_coll_suf + eps_suf_replay
            q_benchmarks[f"qH=2^{qh_exp},qS=2^{qs_exp}"] = {
                "eps_zk_log2": round(math.log2(eps_zk), 2),
                "eps_sound_log2": round(math.log2(eps_sound), 2),
                "eps_total_log2": round(math.log2(eps_tot_euf), 2),
                "eps_total_suf_log2": round(math.log2(eps_tot_suf), 2),
            }
        prod_bounds[sp.name] = {
            "engine": sp.engine,
            "sig_bytes": sp.sig_bytes,
            "stage1_bits": round(s1_bits, 4),
            "stage2_bits": round(s2_bits, 2),
            "kz20_min_bits": kz["kz20_min_bits"],
            "query_evals": q_benchmarks,
        }
        b80 = q_benchmarks["qH=2^80,qS=2^40"]
        print(
            f"    {sp.name:30s} | Sig={sp.sig_bytes:4d}B | S1={s1_bits:7.4f}b | S2={s2_bits:6.2f}b | "
            f"@(2^80,2^40): ZK=2^{b80['eps_zk_log2']:6.2f}, Sound=2^{b80['eps_sound_log2']:6.2f}, "
            f"EUF=2^{b80['eps_total_log2']:6.2f}, SUF=2^{b80['eps_total_suf_log2']:6.2f}"
        )

    return {"tiny_chi2": round(chi2, 3), "prod_bounds": prod_bounds}


def main() -> None:
    analyze_conjecture_4_5()
    analyze_op7_lrs()
    analyze_op3_signatures()
    print("\n[ALL CONCRETE BOUNDS & LIVE SIMULATOR CHECKS PASSED]")


if __name__ == "__main__":
    main()
