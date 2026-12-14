#!/usr/bin/env python3
"""Context-bound number gate for the standalone signature-floor LNCS paper.

    python -B verify_sig_numbers.py                   # verify paper + 12-mutation self-test
    python -B verify_sig_numbers.py --write-manifest  # freeze Tier 4 manifest
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
from decimal import ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_UP, Decimal
from fractions import Fraction
from functools import cache
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
RESULTS = REPO / "results"
P7 = REPO / "phase7_breakthrough"
SECTION_DIR = HERE / "sections"
FIGURE_DIR = HERE / "figures"
MANIFEST = HERE / "number_manifest.json"


@cache
def load(path: Path) -> dict:
    with open(path, encoding="utf-8") as fh:
        return json.load(fh)


def entry(matrix: dict, name: str) -> dict:
    hits = [k for k in matrix if k == name or k.startswith(name + " (")]
    if len(hits) != 1:
        raise KeyError(f"{name!r}: expected 1 ledger match, got {hits}")
    return matrix[hits[0]]


def fmt(value: float, decimals: int = 0, rounding: str = ROUND_HALF_UP) -> str:
    q = Decimal(repr(float(value))).quantize(Decimal(1).scaleb(-decimals), rounding=rounding)
    return f"{q:,.{decimals}f}".replace(",", "{,}")


def down(value: float, decimals: int) -> str:
    return fmt(value, decimals, ROUND_FLOOR)


def up(value: float, decimals: int) -> str:
    return fmt(value, decimals, ROUND_CEILING)


def source_has(rel: str, pattern: str) -> bool:
    return re.search(pattern, (REPO / rel).read_text(encoding="utf-8")) is not None


@cache
def facts() -> dict:
    p5 = load(RESULTS / "phase5_comparison_matrix.json")
    p6 = load(RESULTS / "phase6_frontier_matrix.json")
    p7 = load(RESULTS / "phase7_breakthrough_matrix.json")
    p8 = load(RESULTS / "phase8_breakthrough_matrix.json")
    b7 = load(RESULTS / "phase7_breakthrough_benchmarks.json")
    t8 = load(REPO / "phase8_breakthrough" / "track_sig_theory" / "sig_p8_theory_results.json")
    r8 = load(REPO / "phase8_breakthrough" / "track_sig_streaming" / "rust_p8_bench.json")
    rt5 = load(RESULTS / "phase5_redteam_elimination.json")
    opt = load(RESULTS / "phase5_axis5a_interleaved_optimum.json")
    dp = load(P7 / "track_7d_sig_gap" / "track_7d_dp_results.json")
    lay = load(P7 / "track_7d_sig_gap" / "track_7d_layout_results.json")
    est = load(P7 / "track_7e_cryptanalysis" / "track_7e_estimates.json")
    sigm = p5["signature_comparison_matrix"]
    floors = p5["phase5_redteam_and_referee_audit_ledger"]["theorem_p5_5a1_universal_floor_verification"]
    lean_lb = p6["track_h4_4_lean4_formal_verification"]["verified_pillars"]["pillar_1_theorem_p5_5a1"]["universal_lower_bounds_proved"]
    fl = {
        "20.0.u": floors["l20_w0_universal_tcith_bytes"],
        "20.0.m": floors["l20_w0_merged_bytes"],
        "20.16.u": floors["l20_w16_universal_tcith_bytes"],
        "20.16.m": floors["l20_w16_merged_bytes"],
        "20.21.u": floors["l20_w21_tcith_bytes"],
        "20.21.m": floors["l20_w21_merged_bytes"],
        "30.0.u": lean_lb["L_le_2_pow_30"]["w_ge_0"]["TCitH_bytes"],
        "30.0.m": lean_lb["L_le_2_pow_30"]["w_ge_0"]["Merged64_bytes"],
        "30.16.u": floors["l30_w16_universal_tcith_bytes"],
        "30.16.m": floors["l30_w16_merged_bytes"],
        "30.21.u": floors["l30_w21_universal_tcith_bytes"],
        "30.21.m": floors["l30_w21_merged_bytes"],
    }
    return {"p5": p5, "p6": p6, "p7": p7, "p8": p8, "b7": b7, "t8": t8, "r8": r8, "rt5": rt5, "opt": opt, "dp": dp, "lay": lay, "est": est, "sigm": sigm, "fl": fl}


DECLARED = {
    "aes.jnrv.c96": ("1.34", "JNRV20 Table 13(a) AES-128 full G-cost coefficient at MAXDEPTH >= 2^96 (1.34 * 2^83)"),
    "aes.jnrv.c40": ("1.07", "JNRV20 Table 13(a) AES-128 full G-cost coefficient at MAXDEPTH 2^64 and 2^40 (1.07 * 2^93, 1.07 * 2^117)"),
    "lit.cw23715": ("2.3715", "Williams et al., SODA 2024 fast matrix multiplication exponent"),
    "lit.fhk.ssr": ("0.17", "Faugere et al., ePrint 2017/1236, Theorem 7 strong semi-regularity parameter"),
    "mq2.exp": ("0.6943", "axis5a_sig_design.py baseline exponential coefficient"),
    "op3.chi2": ("30.26", "check_concrete_bounds.py 4,000-sample deterministic grinding chi2"),
    "op3.df": ("23", "check_concrete_bounds.py 24 admissible tuples df = 23"),
    "op3.samples": ("4{,}000", "check_concrete_bounds.py grinding distribution check sample count"),
    "stage2.bits": ("128.00", "Target second-stage soundness bits across production profiles"),
    "p8.keccak.w": ("1600", "Keccak-f[1600] state width in bits"),
    "lean.l1b.m14": ("117.426", "SteinerGrid13_14.lean:53 log2 M_{2^20,14}(74) overflow above 2^117"),
    "p8.6x21t101.wm": ("8.28", "axis5a_sign.rs:564 expected grinding trials (in millions) for (6,21,101)"),
    "p8.lcp.ragged": ("1{,}400", "btree_ggm.rs:1330 randomized ragged-tree LCP differential test threshold"),
    "p8.carry.leaves": ("393{,}216", "main.rs:3102 CarryBinAgg benchmark leaf count (6 * 2^16)"),
    "op3.fb.logw": ("24.53", "op3_sig_rom_proof.md log2 of FloorBreaker expected trials (24.16M)"),
}


@cache
def registry() -> dict[str, str]:
    f = facts()
    p5, p7, p8, b7, t8, r8, rt5, opt, dp, lay, est, sigm, fl = (
        f["p5"], f["p7"], f["p8"], f["b7"], f["t8"], f["r8"], f["rt5"], f["opt"], f["dp"], f["lay"], f["est"], f["sigm"], f["fl"]
    )
    reg: dict[str, str] = {}
    for k, v in fl.items():
        reg[f"fl.{k}"] = fmt(v)
    reg["tau37.min"] = fmt(52 + 37 * 49)
    reg["p4.floor"] = fmt(p5["executive_headline_comparisons"]["five_phase_signature_trajectory_128bit"]["phase4_inkpool_v4_mq2_vole_sign"]["theorem_p4_2b_128b_witness_floor_bytes"])
    reg["p4.merged.cost"] = fmt(rt5["module_5a_signature_floor_and_speed"]["eliminated_sub1800b_shortcuts"]["TRAP_5A_Merged128_MultiWit_KZ20"]["legacy_tau12_multiwit_kz20_bits"], 2)
    reg["sig.merged.stage1"] = down(136 - math.log2(12 + math.comb(12, 2) / 256), 2)
    reg["op3.s1.m"] = reg["sig.merged.stage1"]
    reg["sig.unmerged.stage1"] = down(136 - math.log2(12), 2)

    q_h, q_s = 2.0**80, 2.0**40
    zk_err = (
        q_h * 2**-256
        + q_s**2 * 2**-257
        + q_s**2 * 2**-129
        + q_h * 2**-128
        + q_s * q_h * 2**-256
        + q_s * (q_h + q_s) * 2**-256
        + q_s * math.exp(-(2**32) / (2**25))
    )
    l_mrg = 12 * (1 << 10)
    ext_euf = (
        (4 * (q_h + q_s) ** 2 + q_h * (q_h + 2 * q_s)) * 2**-257
        + (4 * q_h + 4 + q_h * q_s * l_mrg) * 2**-256
        + q_h * (math.comb(12, 2) * 2**-144 + 12 * 2**-136)
        + q_h * 2**-128
    )
    suf_extra = (
        2 * (q_h + q_s * l_mrg + l_mrg) ** 2 * 2**-257
        + (q_h + 1) * 2**-129
        + (q_h + l_mrg) * 2**-256
    )
    reg["op3.euf80"] = down(-math.log2(zk_err + ext_euf), 1)
    reg["op3.total80"] = down(-math.log2(zk_err + ext_euf + suf_extra), 1)
    reg["op3.suf80.m"] = fmt(-math.log2(zk_err + ext_euf + suf_extra), 2)
    l_fb = 6 * (1 << 19)
    ext_fb = (
        (4 * (q_h + q_s) ** 2 + q_h * (q_h + 2 * q_s)) * 2**-257
        + (4 * q_h + 4 + q_h * q_s * l_fb) * 2**-256
        + q_h * (6 * 2**-136 + 2**-128)
    )
    reg["op3.euf80.u"] = fmt(-math.log2(zk_err + ext_fb), 2)
    reg["op3.qrom.coll"] = fmt(256 / 3, 1)
    reg["op3.qrom.s1"] = fmt(float(reg["op3.s1.m"]) / 2, 1)

    dy = t8["dyadic_top_octave_split"]
    reg["dyadic.u20.eq"] = fmt(dy["H20_tau7_T90_unmerged"]["equal_quarters_log2"], 6)
    reg["dyadic.u20.dy"] = fmt(dy["H20_tau7_T90_unmerged"]["dyadic_0_10_110_111_log2"], 6)
    reg["dyadic.m30.eq"] = fmt(dy["H30_tau5_T89_merged"]["equal_quarters_log2"], 6)
    reg["dyadic.m30.dy"] = fmt(dy["H30_tau5_T89_merged"]["dyadic_0_10_110_111_log2"], 6)

    pr = t8["random_subtree_pruning_and_dp"]
    arb = pr["arbitrary_partition_floors"]
    reg["fl.arb20.21"] = fmt(arb["L_le_2_20_w21"]["floor_B"])
    reg["fl.arb20.16"] = fmt(arb["L_le_2_20_w16"]["floor_B"])
    reg["fl.arb24.21"] = fmt(arb["L_le_2_24_w21"]["floor_B"])
    reg["fl.arb24.16"] = fmt(arb["L_le_2_24_w16"]["floor_B"])
    reg["arb20.gap"] = fmt(arb["L_le_2_20_w21"]["gap_B"])
    for cert in pr["lean_integer_certificates"]:
        reg[f"prune.{cert['H']}.{cert['t']}"] = fmt(cert["log2_ub"], 6)
    c178 = pr["intrinsic_17_pow8_T86"]
    reg["prune.178.m86"] = fmt(c178["unrestricted_M_log2"], 6)
    reg["prune.178.ub86"] = fmt(c178["pruning_A86_upper_log2"], 6)
    reg["prune.178.exact"] = fmt(c178["unavoidable_partition_loss_bits"], 6)
    reg["prune.178.cert"] = fmt(5291 / 1250, 4)
    reg["prune.5291"] = "5291"
    reg["prune.1250"] = "1250"

    l16 = t8["layout_16leaf_pareto_and_12leaf"]["16_leaf_layouts"]
    reg["lay.16.intl5"] = fmt(l16["interleaved_0123012301230123"]["A5"])
    reg["lay.16.dom5"] = fmt(l16["dominates_3210312032103120"]["A5"])
    reg["lay.16.samp5"] = fmt(l16["sampled_max78_3210302132103120"]["A5"])
    reg["lay.16.max5"] = fmt(l16["optimal_T5_80_3120312032103021"]["A5"])

    for r in pr["residual_5_uniform_2_24_checks"]:
        reg[f"dp24.{r['t']}.{r['K']}"] = fmt(r["exact_log2_AT"], 6)

    l40 = p8["lean4_formal_verification_40_160"]
    reg["lean.mods"] = fmt(l40["lean_module_count"])
    reg["lean.lines"] = fmt(l40["total_lines"])
    reg["lean.bytes"] = fmt(l40["total_bytes"])
    reg["lean.thms"] = fmt(l40["audited_theorems"])
    reg["opt.min24"] = fmt(l40["uniform_grid_optimality_L24"]["w_ge_21_TCitH_bytes"])
    reg["opt.min24.w16"] = fmt(l40["uniform_grid_optimality_L24"]["w_ge_16_TCitH_bytes"])

    dp7 = p7["track_7d_streaming_signature_floor"]
    reg["dp.unif"] = fmt(dp7["dp_grid_counts"]["uniform_rows_evaluated"])
    reg["dp.mix"] = fmt(dp7["dp_grid_counts"]["mixed_rows_evaluated"])
    reg["dp.total"] = fmt(dp7["dp_grid_counts"]["total_rows_evaluated"])
    reg["dp.bgt136"] = fmt(sum(sum(r["k_depths"]) > 136 for r in dp["uniform_rows"] + dp["mixed_rows"]))
    reg["dp.u16.22"] = fmt(dp7["dp_optima"]["unmerged_w16"]["L_le_2pow22"]["min_sig_bytes"])
    reg["dp.u16.24"] = fmt(dp7["dp_optima"]["unmerged_w16"]["L_le_2pow24"]["min_sig_bytes"])
    reg["opt.min20"] = fmt(p7["track_7b_lean4_closure"]["uniform_grid_optimality_L20"]["w_ge_21_bytes"])
    reg["opt.min20.w16"] = fmt(p7["track_7b_lean4_closure"]["uniform_grid_optimality_L20"]["w_ge_16_bytes"])
    reg["opt.gap20"] = fmt(int(p7["track_7b_lean4_closure"]["uniform_grid_optimality_L20"]["w_ge_21_bytes"]) - fl["20.21.u"])

    adm20 = sum(1 for K in range(1, 21) for tau in range(1, (1 << (20 - K)) + 1) if max(0, 128 + tau - tau * K) <= 25)
    nontriv20 = sum(1 for K in range(1, 21) for tau in range(1, 30) if tau * (1 << K) <= (1 << 20) and max(0, 128 + tau - tau * K) <= 25)
    reg["unif.adm20"] = fmt(adm20)
    reg["unif.nontriv20"] = fmt(nontriv20)

    dp_u = {tuple(r["k_depths"]): r for r in dp["uniform_rows"]}
    fb = entry(sigm, "InkPool-v5-MQ2-FloorBreaker-128")["sizes_bytes"]
    reg["fb.sig"] = fmt(fb["signature_bytes"])
    reg["fb.leaves"] = fmt(fb["total_leaves"])
    reg["mldsa.sig"] = fmt(entry(sigm, "ML-DSA-44")["sizes_bytes"]["signature_bytes"])
    reg["mq2.sig"] = fmt(entry(sigm, "InkPool-v5-MQ2-Turbo-128")["sizes_bytes"]["signature_bytes"])
    reg["mq16.sig"] = fmt(entry(sigm, "InkPool-v5-MQ16-Turbo-128")["sizes_bytes"]["signature_bytes"])

    rows = {tuple(r["k_depths"]): r for r in opt["rows"]}
    budget = 1 << opt["cost_model"]["grind_budget_log2"]
    r620 = rows[(20,) * 6]
    reg["opt.budget"] = fmt(budget)
    reg["opt.6-20.sig"] = fmt(r620["signature_bytes_at_min_t_open"])
    reg["opt.6-20.t"] = fmt(r620["min_t_open"])
    reg["opt.6-20.wbelow"] = fmt(r620["expected_trials_at_min_t_open_minus_1"], 2)
    reg["opt.6-20.excess"] = fmt(r620["expected_trials_at_min_t_open_minus_1"] - budget, 2)
    reg["opt.6-20.pct"] = fmt(100 * (r620["expected_trials_at_min_t_open_minus_1"] - budget) / budget, 4)
    reg["opt.8-17.sig"] = fmt(dp_u[(17,) * 8]["unmerged"]["sig_bytes_w21"])

    s7 = b7["track_7d_signatures"]
    s7_18, s7_19, s7_21, s7_m67 = (
        s7["InkPool-v7-MQ2-7x18-2110"],
        s7["InkPool-v7-MQ2-7x19-2094"],
        s7["InkPool-v7-MQ2-6x21-2056"],
        s7["InkPool-v7-MQ2-Merged67-6x19-2116"],
    )
    reg["v7.7x18.sig"] = fmt(s7_18["sig_bytes"])
    reg["v7.7x18.leaves"] = fmt(s7_18["total_leaves"])
    reg["v7.7x18.leafdrop"] = fmt(100 * (fb["total_leaves"] - s7_18["total_leaves"]) / fb["total_leaves"], 2)
    reg["v7.7x19.sig"] = fmt(s7_19["sig_bytes"])
    reg["v7.6x21.sig"] = fmt(s7_21["sig_bytes"])
    reg["v7.6x21.leaves"] = fmt(s7_21["total_leaves"])
    reg["v7.6x21.unstr.s"] = fmt(s7_21["external_peak_rss_os"]["prior_unstreamed_signer_est_mib"], 1)
    reg["v7.6x21.unstr.v"] = fmt(s7_21["external_peak_rss_os"]["prior_unstreamed_verifier_est_mib"], 1)
    reg["v7.m67.sig"] = fmt(s7_m67["sig_bytes"])
    reg["v7.m67.t"] = fmt(s7_m67["t_open"])
    reex = t8["exact_reexpansion_count"]
    reg["v7.reexpand.calls"] = fmt(reex["7x19"]["max_post_grind_expansions"])
    reg["v8.reexpand.6x21"] = fmt(reex["6x21"]["max_post_grind_expansions"])
    r8s = r8["signature_profiles"]
    rss_vals = [e["external_peak_rss_os"][k] for e in r8s.values() for k in ("sign_delta_kib", "verify_delta_kib")]
    reg["p8.rss.min"] = fmt(min(rss_vals))
    reg["p8.rss.max"] = fmt(max(rss_vals))
    reg["v7.rss.max"] = reg["p8.rss.max"]

    mb = r8["microbenchmarks"]
    asm = r8["release_asm_audit"]["inkpool_v5_rs_bin_keccak_f1600_x4_avx2"]
    reg["p8.k4x.spd"] = fmt(mb["keccak_4x_speedup_x"], 2)
    reg["p8.k4x.ns"] = fmt(mb["keccak_4x_ns"], 1)
    reg["p8.k1x.ns"] = fmt(mb["keccak_1x_x4_ns"], 2)
    reg["p8.asm.ymm"] = fmt(asm["ymm_refs"])
    reg["p8.btree.spd"] = fmt(mb["short_prefix_btree_speedup_x"], 2)
    reg["p8.btree.4x"] = fmt(mb["short_prefix_btree_4x_ns"], 2)
    reg["p8.btree.1x"] = fmt(mb["short_prefix_btree_4x1x_ns"], 2)
    reg["p8.leaf.spd"] = fmt(mb["short_prefix_leaf_speedup_x"], 2)
    reg["p8.leaf.4x"] = fmt(mb["short_prefix_leaf_4x_ns"], 2)
    reg["p8.leaf.1x"] = fmt(mb["short_prefix_leaf_4x1x_ns"], 2)
    reg["p8.lcp.t6"] = fmt(mb["lcp_tau6_speedup_x"], 1)
    reg["p8.lcp.t6.ns"] = fmt(mb["lcp_cover_tau6_L6x2p21_ns"], 2)
    reg["p8.heap.t6.ns"] = fmt(mb["heap_cover_tau6_L6x2p21_ns"], 2)
    reg["p8.lcp.t98"] = fmt(mb["lcp_t98_speedup_x"], 2)
    reg["p8.lcp.t98.ns"] = fmt(mb["lcp_cover_t98_L2p20_ns"], 2)
    reg["p8.heap.t98.ns"] = fmt(mb["heap_cover_t98_L2p20_ns"], 2)
    reg["p8.carry.spd"] = fmt(mb["carry_agg_speedup_x"], 1)
    reg["p8.carry.ms"] = fmt(mb["carry_agg_393k_ms"], 3)
    reg["p8.xor.ms"] = fmt(mb["direct_xor_agg_393k_ms"], 3)

    sp_tot = p8["track_p8_streaming_and_hardening"]["total_speedup_range_x"]
    reg["p8.spd.tot.min"] = fmt(sp_tot[0], 2)
    reg["p8.spd.tot.max"] = fmt(sp_tot[1], 2)
    reg["p8.spd.tot.7x18"] = fmt(r8s["InkPool-v7-MQ2-7x18-2110"]["vs_phase7_before"]["total_speedup_x"], 2)
    reg["p8.spd.tot.7x19"] = fmt(r8s["InkPool-v7-MQ2-7x19-2094"]["vs_phase7_before"]["total_speedup_x"], 2)
    reg["p8.spd.sign.7x19"] = fmt(r8s["InkPool-v7-MQ2-7x19-2094"]["vs_phase7_before"]["sign_speedup_x"], 2)
    reg["p8.spd.sign.7x18"] = fmt(r8s["InkPool-v7-MQ2-7x18-2110"]["vs_phase7_before"]["sign_speedup_x"], 2)
    reg["p8.spd.tot.6x20"] = fmt(r8s["InkPool-v7-MQ2-6x20-2088"]["vs_phase7_before"]["total_speedup_x"], 2)
    reg["p8.spd.tot.6x21"] = fmt(r8s["InkPool-v7-MQ2-6x21-2056"]["vs_phase7_before"]["total_speedup_x"], 2)
    reg["p8.spd.tot.m67"] = fmt(r8s["InkPool-v7-MQ2-Merged67-6x19-2116"]["vs_phase7_before"]["total_speedup_x"], 2)

    reg["p8.7x18.ver.s"] = fmt(r8s["InkPool-v7-MQ2-7x18-2110"]["after_verify_ms"] / 1000, 2)
    reg["p8.7x19.sign.s"] = fmt(r8s["InkPool-v7-MQ2-7x19-2094"]["after_sign_ms"] / 1000, 2)
    reg["p8.7x19.ver.s"] = fmt(r8s["InkPool-v7-MQ2-7x19-2094"]["after_verify_ms"] / 1000, 2)
    reg["v8.7x19t98.sig"] = fmt(r8s["InkPool-v8-MQ2-7x19-T98"]["sig_bytes"])
    reg["v8.6x21t101.sig"] = fmt(r8s["InkPool-v8-MQ2-6x21-T101"]["sig_bytes"])
    reg["v8.192var.sig"] = fmt(r8s["InkPool-v8-MQ2-192var"]["sig_bytes"])
    reg["p8.6x21t101.sign.s"] = fmt(r8s["InkPool-v8-MQ2-6x21-T101"]["after_sign_ms"] / 1000, 2)
    reg["p8.6x21t101.ver.s"] = fmt(r8s["InkPool-v8-MQ2-6x21-T101"]["after_verify_ms"] / 1000, 2)
    reg["p8.dd.max"] = fmt(r8["dudect"]["max_observed_abs_t"], 4)
    dd192 = [t["welch_abs_t"] for t in r8["dudect"]["targets"] if "192var" in t["label"]]
    assert len(dd192) == 1
    reg["p8.dd.192"] = fmt(dd192[0], 4)
    assert source_has("phase5_horizon/prototype/inkpool_v5_rs/src/axis5a_sign.rs", r"8\.28M")
    assert source_has("phase5_horizon/prototype/inkpool_v5_rs/src/btree_ggm.rs", r"total_cases >= 1400")
    assert source_has("phase6_frontier/h4_4_lean4/InkPoolProofs/SteinerGrid13_14.lean", r"117\.426")
    fb_row = dp_u[(19,) * 6]["unmerged"]
    reg["op3.fb.wm"] = fmt(fb_row["expected_trials"] / 1e6, 2)
    reg["op3.exhaust.fb.bits"] = down((1 << 32) / fb_row["expected_trials"] * math.log2(math.e), 1)
    reg["op3.exhaust.qs"] = down(-math.log2(q_s * math.exp(-(2**32) / budget)), 2)
    reg["op3.exhaust.2salt"] = str(int(2 * ((1 << 32) / budget * math.log2(math.e))))

    u7_18 = dp_u[(18,) * 7]["unmerged"]
    u7_19 = dp_u[(19,) * 7]["unmerged"]
    reg["v7.7x18.wm"] = fmt(u7_18["expected_trials"] / 1e6, 2)
    reg["v7.7x19.wm"] = fmt(u7_19["expected_trials"] / 1e6, 2)
    reg["v7.salt.min"] = down((1 << 32) / u7_18["expected_trials"] * math.log2(math.e), 1)
    reg["v7.salt.max"] = down((1 << 32) / u7_19["expected_trials"] * math.log2(math.e), 1)
    reg["sig.exhaust.w25"] = down((1 << 32) / budget * math.log2(math.e), 2)

    comp = {(tuple(r["k_depths"]), r["layout"]): r for r in lay["comparison_rows"]}
    reg["lay.contig.178"] = fmt(comp[((17,) * 8, "contiguous_block")]["sig_bytes_w21"])
    reg["lay.contig.177"] = fmt(comp[((17,) * 7, "contiguous_block")]["sig_bytes_w21"])
    il_saved = [r["expected_varlen_saved_bytes"] for r in lay["comparison_rows"] if r["layout"] == "interleaved"]
    reg["lay.varlen.min"] = fmt(min(il_saved), 2)
    reg["lay.varlen.max"] = fmt(max(il_saved), 2)
    reg["lay.parts"] = fmt(lay["exhaustive_partition_2_2_2"]["total_distinct_balanced_partitions"])
    r2222 = lay["random_partition_2_2_2_2"]
    reg["lay.rand"] = fmt(r2222["n_random_samples"])
    reg["lay.rmean4"], reg["lay.rmean5"], reg["lay.rmean6"] = [fmt(x, 2) for x in r2222["sample_mean_cum_T4_5_6"]]
    g20 = lay["gap_decomposition_L2pow20"]
    reg["lay.ppart"] = fmt(g20["random_balanced_partition_tau8"]["collision_free_prob_approx"], 6)
    reg["lay.pen"] = fmt(g20["random_balanced_partition_tau8"]["log2_penalty_bits"], 4)
    reg["lay.def"] = fmt(g20["interleaved_tau8_L2pow20"]["log2_deficit_at_86_vs_2pow111"], 4)
    inter_86 = int(g20["interleaved_tau8_L2pow20"]["admitted_at_86"])
    exp_86_log2 = g20["random_balanced_partition_tau8"]["expected_admitted_at_T86_log2"]
    reg["lay.rand86.exp"] = fmt(exp_86_log2, 4)
    reg["lay.int86.exp"] = down(math.log2(inter_86), 4)
    assert abs((math.log2(inter_86) - exp_86_log2) - g20["random_balanced_partition_tau8"]["log2_inter86_over_expected_rand86"]) < 1e-12
    reg["lay.gain"] = fmt(g20["random_balanced_partition_tau8"]["log2_inter86_over_expected_rand86"], 5)
    reg["fl.8-17.exp"] = down(math.log2(int(g20["universal_floor_tau8_M_at_86"])), 2)
    reg["fl.tau7.20"] = fmt(g20["tau7_unrestricted_L2pow20_sig_w21"])

    weak25 = 1 - math.prod(1 - Fraction(4) ** (i - 25) for i in range(3))
    weak28 = 1 - math.prod(1 - Fraction(4) ** (i - 28) for i in range(3))
    reg["mr4.weak"] = down(-math.log2(weak25), 1)
    reg["op3.mr4.weak"] = reg["mr4.weak"]
    reg["mr4v7.weak"] = down(-math.log2(weak28), 1)

    mr4_7 = b7["track_7e_mr4_v7_cat1"]
    assert mr4_7["params"]["m_dim"] == 28 and mr4_7["params"]["n_dim"] == 28 and mr4_7["params"]["k_par"] == 159
    reg["mr4v7.pk"] = fmt(mr4_7["params"]["pk_bytes"])
    reg["mr4v7.sig"] = fmt(mr4_7["params"]["sig_bytes"])
    reg["mr4v7.sign"] = fmt(mr4_7["rust_audit"]["sign"]["mean_us"] / 1000, 2)
    wq = est["obligation_1_and_2a_and_3"]["witness_quantum_and_dinur"]
    din = wq["f2_mq_168"]["dinur21b_classical_sensitivity"]
    assert source_has("phase5_horizon/analysis/axis5a_sig_design.py", r"0\.6943 \* n")
    reg["mq2.expterm"] = fmt(0.6943 * 168, 2)
    reg["mq2.polyterm"] = fmt(math.log2(48 * 168), 2)
    reg["mq2.classical"] = fmt(entry(sigm, "InkPool-v5-MQ2-FloorBreaker-128")["security_analysis"]["witness_classical_min_bits"], 2)
    reg["mq2.d1"] = fmt(din["pure_asymptotic_1"], 2)
    reg["mq2.dn"] = fmt(din["factor_n"], 2)
    reg["mq2.d16n"] = fmt(din["factor_16n"], 2)
    reg["mq2.d48n2"] = fmt(din["factor_48n2"], 2)
    reg["mq2.crossbred"] = fmt(wq["f2_mq_168"]["crossbred_classical"]["best_bits"], 2)
    reg["wit.f2.unb"] = fmt(wq["f2_mq_168"]["fhk17_grover_xl"]["unbounded"]["omega_2.3715"]["gate_cost_log2"], 2)
    aes = wq["aes128_cat1_ref"]
    mr25 = wq["f4_minrank_25x25_r3"]["quantum_maxdepth"]
    mr27 = mr4_7["independent_estimator"]
    reg["wit.aes.40"] = fmt(aes["MAXDEPTH_2^40"]["gate_cost_log2"], 2)
    reg["wit.aes.64"] = fmt(aes["MAXDEPTH_2^64"]["gate_cost_log2"], 2)
    reg["wit.aes.96"] = fmt(aes["MAXDEPTH_2^96"]["gate_cost_log2"], 2)
    reg["wit.mr25.40"] = fmt(mr25["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr25.64"] = fmt(mr25["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr25.gap"] = fmt(aes["MAXDEPTH_2^40"]["gate_cost_log2"] - mr25["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr25.gap96"] = fmt(aes["MAXDEPTH_2^96"]["gate_cost_log2"] - mr25["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr27.c"] = fmt(mr27["classical"]["min_strassen_bits"], 2)
    reg["wit.mr27.40"] = fmt(mr27["quantum_maxdepth"]["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr27.64"] = fmt(mr27["quantum_maxdepth"]["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr27.96"] = fmt(mr27["quantum_maxdepth"]["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    assert aes["MAXDEPTH_2^96"]["jnrv20_table_13a_g_cost"] == "1.34 * 2^83"
    assert aes["MAXDEPTH_2^40"]["jnrv20_table_13a_g_cost"] == "1.07 * 2^117"

    reg["slh.sig"] = fmt(entry(sigm, "SLH-DSA-SHAKE-128s")["sizes_bytes"]["signature_bytes"])
    reg["ct.p7.per"] = fmt(b7["dudect_constant_time_audit"]["targets"][0]["total_measurements"])
    reg["ct.p7.pairs"] = fmt(b7["dudect_constant_time_audit"]["targets"][0]["total_measurements"] // 2)
    reg["p7.ram"] = fmt(b7["platform_metadata"]["total_physical_ram_gib"], 2)
    mr4_dd = [t["welch_abs_t"] for t in b7["dudect_constant_time_audit"]["targets"] if "MR4-Cat1-Turbo" in t["label"]]
    assert len(mr4_dd) == 2
    reg["ct.mr4v7.max"] = fmt(max(mr4_dd), 2)
    assert source_has("phase5_horizon/prototype/inkpool_v5_rs/src/dudect.rs", r"4\.5")
    reg["ct.thr"] = "4.5"

    for k, (val, _) in DECLARED.items():
        reg[k] = val
    return reg


@cache
def tables() -> dict[str, list[list[str]]]:
    f = facts()
    b7, r8, dp, lay, est, sigm = f["b7"], f["r8"], f["dp"], f["lay"], f["est"], f["sigm"]
    out: dict[str, list[list[str]]] = {}

    comp = {(tuple(r["k_depths"]), r["layout"]): r for r in lay["comparison_rows"]}
    scheds = [
        ("17^{7}", (17,) * 7),
        ("17^{8}", (17,) * 8),
        ("18,17^{6}", (18,) + (17,) * 6),
        ("18^{7}", (18,) * 7),
        ("19^{6}", (19,) * 6),
        ("20^{6}", (20,) * 6),
        ("21^{6}", (21,) * 6),
        ("10^{12}", (10,) * 12),
    ]
    out["tab:layouts"] = []
    for lbl, kd in scheds:
        il = comp[(kd, "interleaved")]
        def _col(layout_name: str, k_tup: tuple[int, ...] = kd) -> str:
            r = comp[(k_tup, layout_name)]
            return f"{fmt(r['sig_bytes_w21'])} (+{r['delta_vs_interleaved_bytes']})"
        out["tab:layouts"].append([
            lbl, fmt(il["leaves"]), fmt(il["sig_bytes_w21"]),
            _col("contiguous_block"), _col("bitrev_of_interleaved"), _col("clustered_pair_block"), _col("hybrid_2group"),
            fmt(il["expected_varlen_saved_bytes"], 2),
        ])

    dp_u = {tuple(r["k_depths"]): r for r in dp["uniform_rows"]}
    dp_m = {tuple(r["k_depths"]): r for r in dp["mixed_rows"]}
    fb_leaves = entry(sigm, "InkPool-v5-MQ2-FloorBreaker-128")["sizes_bytes"]["total_leaves"]
    spec = [
        ("21^{6}", (21,) * 6, "unmerged", "v7-6x21 (L\\le 2^{24} opt.)"),
        ("20^{6}", (20,) * 6, "unmerged", "v7-6x20"),
        ("19^{7}", (19,) * 7, "unmerged", "v7-7x19 (L\\le 2^{22} opt.)"),
        ("18^{7}", (18,) * 7, "unmerged", f"v7-7x18 (-{fmt(100 * (fb_leaves - dp_u[(18,) * 7]['leaves']) / fb_leaves, 1)}\\% leaves)"),
        ("19^{6}", (19,) * 6, "merged", "v7-Merged67-6x19"),
        ("19^{6}", (19,) * 6, "unmerged", "FloorBreaker"),
        ("17^{7}", (17,) * 7, "unmerged", "Lean 4 L\\le 2^{20} opt."),
        ("18,17^{6}", (18,) + (17,) * 6, "unmerged", "two-depth tie at 2^{20}"),
        ("17^{8}", (17,) * 8, "unmerged", "8-rep perfect tree"),
        ("16^{8}", (16,) * 8, "unmerged", ""),
        ("16^{7}", (16,) * 7, "unmerged", ""),
    ]
    out["tab:dp-opt"] = []
    for lbl, kd, eng, rem in spec:
        row = dp_u[kd] if kd in dp_u else dp_m[kd]
        sub = row["unmerged"] if eng == "unmerged" else row["merged67"]
        out["tab:dp-opt"].append([
            lbl, eng, fmt(row["leaves"]), str(sub["w_grind"]), str(sub["min_t_open"]),
            fmt(sub["expected_trials"] / 1e6, 2), "128", fmt(sub["sig_bytes_w21"]), rem,
        ])

    wq = est["obligation_1_and_2a_and_3"]["witness_quantum_and_dinur"]
    aes, f2q, f16q = wq["aes128_cat1_ref"], wq["f2_mq_168"]["fhk17_grover_xl"], wq["f16_mq_52"]["fhk_grover_xl"]
    mr25q = wq["f4_minrank_25x25_r3"]["quantum_maxdepth"]
    mr4_7 = b7["track_7e_mr4_v7_cat1"]
    mr27q = mr4_7["independent_estimator"]["quantum_maxdepth"]
    out["tab:witness-q"] = [
        ["AES-128 Cat-1 ref.", "128.00", fmt(aes["unbounded"]["gate_cost_log2"], 2), fmt(aes["MAXDEPTH_2^96"]["gate_cost_log2"], 2), fmt(aes["MAXDEPTH_2^64"]["gate_cost_log2"], 2), fmt(aes["MAXDEPTH_2^40"]["gate_cost_log2"], 2)],
        ["\\F_2-MQ (168\\times 168)", fmt(wq["f2_mq_168"]["crossbred_classical"]["best_bits"], 2), fmt(f2q["unbounded"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f2q["MAXDEPTH_2^96"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f2q["MAXDEPTH_2^64"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f2q["MAXDEPTH_2^40"]["omega_2.3715"]["gate_cost_log2"], 2)],
        ["\\F_{16}-MQ (52\\times 52)", fmt(wq["f16_mq_52"]["classical"]["wiedemann_xl"], 2), fmt(f16q["unbounded"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f16q["MAXDEPTH_2^96"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f16q["MAXDEPTH_2^64"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f16q["MAXDEPTH_2^40"]["omega_2.3715"]["gate_cost_log2"], 2)],
        ["\\F_4-MinRank (25\\times 25, r=3)", fmt(wq["f4_minrank_25x25_r3"]["classical"]["min_strassen_bits"], 2), fmt(mr25q["unbounded"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr25q["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr25q["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr25q["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)],
        ["MR4-v7 (28\\times 28, r=3)", fmt(mr4_7["independent_estimator"]["classical"]["min_strassen_bits"], 2), fmt(mr27q["unbounded"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr27q["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr27q["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr27q["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)],
    ]

    s7 = b7["track_7d_signatures"]
    r8s = r8["signature_profiles"]
    out["tab:sig-v7-eval"] = []
    for lbl, pid in (
        ("v7-MQ2-7x18", "InkPool-v7-MQ2-7x18-2110"),
        ("v7-MQ2-7x19", "InkPool-v7-MQ2-7x19-2094"),
        ("v7-MQ2-6x20", "InkPool-v7-MQ2-6x20-2088"),
        ("v7-MQ2-6x21", "InkPool-v7-MQ2-6x21-2056"),
        ("v7-Merged67-6x19", "InkPool-v7-MQ2-Merged67-6x19-2116"),
    ):
        e = s7[pid]
        p8e = r8s[pid]
        pr, unstr = p8e["external_peak_rss_os"], e["external_peak_rss_os"]
        out["tab:sig-v7-eval"].append([
            lbl, f"{e['tau']}\\times {e['k_depths'][0]}", str(e["t_open"]), str(e["w_grind"]), fmt(e["sig_bytes"]),
            f"{fmt(p8e['after_sign_ms'] / 1000, 2)} / {fmt(p8e['after_verify_ms'] / 1000, 2)}",
            f"{fmt(pr['sign_delta_kib'])} / {fmt(pr['verify_delta_kib'])}",
            f"{fmt(unstr['prior_unstreamed_signer_est_mib'], 1)} / {fmt(unstr['prior_unstreamed_verifier_est_mib'], 1)}",
        ])
    for lbl, pid, tau_v, k_v, top_v, wg_v, u_s_mib, u_v_mib in (
        ("v8-MQ2-7x19-T98", "InkPool-v8-MQ2-7x19-T98", 7, 19, 98, 2, "241.5", "196.0"),
        ("v8-MQ2-6x21-T101", "InkPool-v8-MQ2-6x21-T101", 6, 21, 101, 8, "828.0", "672.0"),
        ("v8-MQ2-192var", "InkPool-v8-MQ2-192var", 6, 21, 101, 8, None, None),
    ):
        p8e = r8s[pid]
        pr = p8e["external_peak_rss_os"]
        unstr_str = f"{u_s_mib} / {u_v_mib}" if u_s_mib is not None else "---"
        out["tab:sig-v7-eval"].append([
            lbl, f"{tau_v}\\times {k_v}", str(top_v), str(wg_v), fmt(p8e["sig_bytes"]),
            f"{fmt(p8e['after_sign_ms'] / 1000, 2)} / {fmt(p8e['after_verify_ms'] / 1000, 2)}",
            f"{fmt(pr['sign_delta_kib'])} / {fmt(pr['verify_delta_kib'])}",
            unstr_str,
        ])
    mp, ma = mr4_7["params"], mr4_7["rust_audit"]
    out["tab:sig-v7-eval"].append([
        "MR4-v7-Cat1-Turbo", f"{mp['tau']}\\times {mp['k_depths'][0]}", str(mp["t_open"]), str(mp["w_grind"]), fmt(mp["sig_bytes"]),
        f"{fmt(ma['sign']['mean_us'] / 1e6, 3)} / {fmt(ma['verify']['mean_us'] / 1e6, 3)}", "---", "---",
    ])
    for lbl, key in (
        ("MQ2-Turbo", "InkPool-v5-MQ2-Turbo-128"),
        ("MQ16-Turbo", "InkPool-v5-MQ16-Turbo-128"),
        ("TCitH-Turbo", "InkPool-v5-TCitH-Turbo-128"),
        ("FloorBreaker", "InkPool-v5-MQ2-FloorBreaker-128"),
    ):
        e = entry(sigm, key)
        s, lat = e["sizes_bytes"], e["rust_ct_latency_ms"]
        out["tab:sig-v7-eval"].append([
            lbl, f"{s['tau']}\\times {s['k_depths'][0]}", str(s["t_open"]), str(s["w_grind"]), fmt(s["signature_bytes"]),
            f"{fmt(lat['sign_mean_ms'] / 1000, 3)} / {fmt(lat['verify_mean_ms'] / 1000, 3)}", "---", "---",
        ])
    mldsa = entry(sigm, "ML-DSA-44")["sizes_bytes"]
    slh = entry(sigm, "SLH-DSA-SHAKE-128s")["sizes_bytes"]
    out["tab:sig-v7-eval"].append(["ML-DSA-44", "---", "---", "---", fmt(mldsa["signature_bytes"]), "---", "---", "---"])
    out["tab:sig-v7-eval"].append(["SLH-DSA-128s", "---", "---", "---", fmt(slh["signature_bytes"]), "---", "---", "---"])

    q_h, q_s = 2.0**80, 2.0**40
    eps_zk = (
        q_h * 2**-256
        + q_s**2 * 2**-257
        + q_s**2 * 2**-129
        + q_h * 2**-128
        + q_s * q_h * 2**-256
        + q_s * (q_h + q_s) * 2**-256
        + q_s * math.exp(-(2**32) / (2**25))
    )
    out["tab:op3-bounds"] = []
    for lbl, key, eng_label, is_mrg in (
        ("FloorBreaker", "InkPool-v5-MQ2-FloorBreaker-128", "Unmerged", False),
        ("TCitH-Compact", "InkPool-v5-TCitH-Compact-128", "Unmerged", False),
        ("TCitH-Turbo", "InkPool-v5-TCitH-Turbo-128", "Unmerged", False),
        ("MQ2-Turbo", "InkPool-v5-MQ2-Turbo-128", "Merged 144b", True),
        ("MQ16-Turbo", "InkPool-v5-MQ16-Turbo-128", "Merged 144b", True),
        ("MR4-Turbo", "InkPool-v5-MR4-Turbo-128", "Merged 144b", True),
    ):
        s = entry(sigm, key)["sizes_bytes"]
        tau_o, k_list, wg_o, l_o = s["tau"], s["k_depths"], s["w_grind"], s["total_leaves"]
        b_o = sum(k_list)
        if is_mrg:
            p1 = math.comb(tau_o, 2) * 2**-144 + tau_o * 2**-136
            s2 = float(b_o + wg_o - 1)
        else:
            p1 = tau_o * 2**-136
            s2 = float(sum(d - 1 for d in k_list) + wg_o)
        eps_snd = q_h * p1 + q_h * (2.0**-s2)
        eps_coll = (4.0 * (q_h + q_s) ** 2 + q_h * (q_h + 2.0 * q_s)) * 2**-257
        eps_pre = (4.0 * q_h + 4.0 + q_h * q_s * l_o) * 2**-256
        eps_euf = eps_zk + eps_coll + eps_pre + eps_snd
        eps_suf = eps_euf + 2.0 * (q_h + q_s * l_o + l_o) ** 2 * 2**-257 + (q_h + 1.0) * 2**-(b_o + wg_o) + (q_h + l_o) * 2**-256
        out["tab:op3-bounds"].append([
            lbl, eng_label, fmt(s["signature_bytes"]),
            fmt(-math.log2(p1), 2), fmt(s2, 2),
            f"2^{{-{fmt(-math.log2(eps_zk), 1)}}}",
            f"2^{{-{fmt(-math.log2(eps_snd), 1)}}}",
            f"2^{{-{fmt(-math.log2(eps_euf), 2)}}}",
            f"2^{{-{fmt(-math.log2(eps_suf), 2)}}}",
        ])
    out["tab:lean-layers"] = [
        ["0. Arithmetic", "\\le 6, \\ge 37", fmt(sum(1 for K in range(1, 21) for tau in range(1, (1 << (20 - K)) + 1) if (tau <= 6 or tau >= 37) and max(0, 128 + tau - tau * K) <= 25)), "omega (K cap / 52+70\\tau\\ge 2{,}642)", "inadmiss. / \\ge 2{,}642"],
        ["1a. Reuse", "15\\le\\tau\\le 36", fmt(sum(1 for K in range(1, 21) for tau in range(15, 37) if tau * (1 << K) <= (1 << 20) and max(0, 128 + tau - tau * K) <= 25)), "existing TheoremP5_5A1 U_h envelopes", "\\ge 2{,}152"],
        ["1b. Row-13", "\\tau\\in\\set{13,14}", fmt(sum(1 for K in range(1, 21) for tau in (13, 14) if tau * (1 << K) <= (1 << 20) and max(0, 128 + tau - tau * K) <= 25)), "unrestricted M row check at T\\le 74", "\\ge 2{,}152"],
        ["2. Dyadic z=\\tfrac{1}{2}", "\\tau\\in\\set{10,11,12}", fmt(sum(1 for K in range(1, 21) for tau in (10, 11, 12) if tau * (1 << K) <= (1 << 20) and max(0, 128 + tau - tau * K) <= 25)), "\\Z/\\tau\\Z-orbit shift Chernoff (2^{80} fixed-pt.)", "\\ge 2{,}160"],
        ["3a. Vat DP", "\\tau=8", fmt(sum(1 for K in range(1, 21) if 8 * (1 << K) <= (1 << 20) and max(0, 128 + 8 - 8 * K) <= 25)), "\\mathrm{Aut}(B_3) 41-class partition DP", "\\ge 2{,}148"],
        ["3b. Kronecker", "\\tau\\in\\set{7,9}", fmt(sum(1 for K in range(1, 21) for tau in (7, 9) if tau * (1 << K) <= (1 << 20) and max(0, 128 + tau - tau * K) <= 25)), "cyclic k_{\\mathrm{Base}}=2^{288}/2^{192} decide + (7,17,100)", "\\ge 2{,}142"],
    ]
    return out


NV = re.compile(r"\\nv\{([^{}]*)\}\{((?:[^{}]|\{,\})*)\}")
TABLE = re.compile(r"\\begin\{table\}.*?\\end\{table\}", re.S)
GROUPED = re.compile(r"\d{1,3}(?:\{,\}\d{3})+(?:\.\d+)?")
NUMBER_WORDS = (
    "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven", "twelve", "thirteen",
    "fourteen", "fifteen", "sixteen", "seventeen", "eighteen", "nineteen", "twenty", "thirty", "forty",
    "fifty", "sixty", "hundred", "thousand", "million", "twice",
)
NUMBER = re.compile(
    r"(?<![A-Za-z\\])(?:\d{1,3}(?:\{,\}\d{3})+(?:\.\d+)?|\d+\.\d+|\d+)"
    r"|(?<![A-Za-z\\])(?:" + "|".join(NUMBER_WORDS) + r")(?![A-Za-z])",
    re.IGNORECASE,
)
RELATION_TOKEN = re.compile(
    r"\\(?:le|ge|leq|geq|ll|gg|lesssim|gtrsim|neq|ne)(?![A-Za-z])|<|>"
    r"|\b(?:at least|at most|below|above|less than|more than|smaller than|larger than|fewer than|greater than|exceeds|exceed|exceeding)\b",
    re.IGNORECASE,
)
SEQUENCE_TOKEN = re.compile(
    r"\\nv\{(?P<nv>[^{}]*)\}\{(?:[^{}]|\{,\})*\}"
    r"|(?P<rel>(?i:" + RELATION_TOKEN.pattern + r"))"
    r"|(?P<lit>(?i:" + NUMBER.pattern + r"))"
)
STRIP = [
    r"\\(?:label|cref|Cref|ref|code|url|input|bibliographystyle|bibliography|title|titlerunning|author|authorrunning|institute|email)\{[^{}]*\}",
    r"~?\\cite(?:\[[^\]]*\])?\{[^{}]*\}",
    r"\\includegraphics(?:\[[^\]]*\])?\{[^{}]*\}",
    r"\\texttt\{0x[0-9A-Fa-f]+\}",
    r"\\begin\{(?:tabular|minipage|description|enumerate|itemize|figure|table)\}(?:\[[^\]]*\])?(?:\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\})?",
    r"\d+(?:\.\d+)?\s*(?:pt|mm|cm|em|ex)\b",
]
HEADERS = {
    "tab:layouts": [["Schedule", "L", "Interleaved", "Contig. (\\Delta)", "Bitrev(intl.)", "Clustered blk.", "2-grp hybrid", "VarLen (B)"]],
    "tab:dp-opt": [["Depths", "Engine", "Leaves L", r"\wgrind", r"min. \Topen", "W (10^6)", "Bits", "Sig. (B)", "Remark"]],
    "tab:lean-layers": [["Layer", r"\tau range", "Pairs", "Kernel verification mechanism", r"Bound (w\ge 21)"]],
    "tab:witness-q": [["Problem instance", "Classical best", "Unbounded Q", r"\mathsf{MAXDEPTH} 2^{96}", r"\mathsf{MAXDEPTH} 2^{64}", r"\mathsf{MAXDEPTH} 2^{40}"]],
    "tab:sig-v7-eval": [["Profile", r"\tau\times K", r"\Topen", r"\wgrind", "Sig. (B)", "Sign / Ver (s)", "RSS S/V (KiB)", "Unstr. (MiB)"]],
    "tab:op3-bounds": [["Profile", "Engine", "Sig. (B)", "Stage 1", "Stage 2", r"\varepsilon_{\mathsf{zk}}", r"\varepsilon_{\mathsf{sound}}", "EUF tot.", "SUF tot."]],
}
BOUND_CONTEXT = {
    "sig.merged.stage1": r"exceed \$",
    "sig.unmerged.stage1": r"and \$",
    "op3.total80": r"below \$2\^\{-",
    "v7.salt.min": r"between \$2\^\{-",
    "v7.salt.max": r"and \$2\^\{-",
    "mr4.weak": r"versus \$2\^\{-",
    "mr4v7.weak": r"below \$2\^\{-",
}
CRITICAL = [
    ("sections/01_model_universal_floor.tex", r"M_{L,\tau}(\Topen) \;\ge\; r_{\mathsf{bad}}\cdot 2^{103}"),
    ("sections/03_dp_grid_lean_cert.tex", r"2^{25} A_T \;\ge\; 2^{\,b+\wgrind}"),
]


def strip_comments(text: str) -> str:
    return re.sub(r"(?<!\\)%.*", "", text)


def normalize_cell(cell: str) -> str:
    c = re.sub(r"\\(?:toprule|midrule|bottomrule)", "", cell)
    c = re.sub(r"~?\\cite(?:\[[^\]]*\])?\{[^{}]*\}", "", c)
    c = re.sub(r"\\(?:sch|code|text|texttt)\{([^{}]*)\}", r"\1", c)
    c = c.replace("$", "").replace("\\,", "").replace("~", " ").replace("\\ ", " ")
    return re.sub(r"\s+", " ", c).strip()


def parse_table(block: str) -> list[list[str]]:
    body = re.search(r"\\begin\{tabular\}.*?\\midrule(.*)\\bottomrule", block, re.S).group(1)
    rows = []
    for line in body.split("\\\\"):
        cells = [normalize_cell(c) for c in line.split("&")]
        if any(cells):
            rows.append(cells)
    return rows


def parse_header(block: str) -> list[list[str]]:
    head = re.search(r"\\toprule(.*?)\\midrule", block, re.S).group(1)
    rows = []
    for line in head.split("\\\\"):
        cells = [normalize_cell(c) for c in line.split("&")]
        if any(cells):
            rows.append(cells)
    return rows


def load_sources() -> dict[str, str]:
    files = [*sorted(SECTION_DIR.glob("*.tex")), *sorted(FIGURE_DIR.glob("tikz_*.tex"))]
    return {p.relative_to(HERE).as_posix(): p.read_text(encoding="utf-8") for p in files}


def diagram_digest(text: str) -> str:
    return "sha256:" + hashlib.sha256(strip_comments(text).encode("utf-8")).hexdigest()


def _scrubbed_keep_nv(text: str) -> str:
    bound = set(tables())

    def drop_bound_body(m: re.Match) -> str:
        label = re.search(r"\\label\{(tab:[^}]*)\}", m.group(0))
        if label is None or label.group(1) not in bound:
            return m.group(0)
        return re.sub(r"\\begin\{tabular\}.*?\\end\{tabular\}", " ", m.group(0), flags=re.S)

    s = strip_comments(text)
    s = TABLE.sub(drop_bound_body, s)
    for pattern in STRIP:
        s = re.sub(pattern, " ", s, flags=re.S)
    return s


def positional_sequence(text: str) -> list[str]:
    tokens: list[str] = []
    for m in SEQUENCE_TOKEN.finditer(_scrubbed_keep_nv(text)):
        if m.group("nv") is not None:
            tokens.append(f"nv:{m.group('nv')}")
        elif m.group("rel") is not None:
            tokens.append("rel:" + re.sub(r"\s+", " ", m.group("rel").lower()))
        else:
            tokens.append("lit:" + m.group("lit").lower())
    return tokens


def frozen_entry(name: str, text: str) -> dict:
    if name.startswith("sections/"):
        return {"sequence": positional_sequence(text)}
    return {"digest": diagram_digest(text)}


def check(sources: dict[str, str], manifest: dict | None) -> tuple[list[str], dict[str, int]]:
    reg, expected_tables = registry(), tables()
    failures: list[str] = []
    stats = dict.fromkeys(("annotations", "keys", "bounds", "cells", "headings", "tables", "literals", "relations", "critical", "diagrams"), 0)
    used_keys: set[str] = set()
    seen_tables: set[str] = set()

    for name, raw in sources.items():
        text = strip_comments(raw)
        for m in NV.finditer(text):
            key, printed = m.group(1), re.sub(r"\s+", "", m.group(2))
            stats["annotations"] += 1
            if key not in reg:
                failures.append(f"{name}: unknown key \\nv{{{key}}}{{{printed}}}")
            elif printed != reg[key]:
                failures.append(f"{name}: \\nv{{{key}}} prints {printed}, recomputed {reg[key]}")
            if key in BOUND_CONTEXT:
                stats["bounds"] += 1
                before = re.sub(r"\s+", " ", text[max(0, m.start() - 160) : m.start()])
                if not re.search(f"(?:{BOUND_CONTEXT[key]})$", before):
                    failures.append(f"{name}: bound \\nv{{{key}}} not preceded by declared relation (...{before[-40:]})")
            used_keys.add(key)

        frozen = None if manifest is None else manifest.get(name)
        if not name.startswith("sections/"):
            stats["diagrams"] += 1
            if manifest is not None and frozen != frozen_entry(name, raw):
                failures.append(f"{name}: diagram differs from {MANIFEST.name}")
            continue

        for block in TABLE.findall(text):
            label = re.search(r"\\label\{(tab:[^}]*)\}", block)
            if label is None or label.group(1) not in expected_tables:
                continue
            label_s = label.group(1)
            seen_tables.add(label_s)
            stats["tables"] += 1
            heads = parse_header(block)
            stats["headings"] += len(heads)
            if heads != HEADERS.get(label_s):
                failures.append(f"{name}: {label_s} headings {heads} != declared {HEADERS.get(label_s)}")
            got, want = parse_table(block), expected_tables[label_s]
            if len(got) != len(want):
                failures.append(f"{name}: {label_s} has {len(got)} rows, expected {len(want)}")
                continue
            for i, (g_row, w_row) in enumerate(zip(got, want, strict=True), 1):
                if len(g_row) != len(w_row):
                    failures.append(f"{name}: {label_s} row {i} has {len(g_row)} cols, expected {len(w_row)}")
                    continue
                for j, (g, w) in enumerate(zip(g_row, w_row, strict=True), 1):
                    stats["cells"] += 1
                    if g != w:
                        failures.append(f"{name}: {label_s} row {i} ({w_row[0]}) col {j} prints '{g}', recomputed '{w}'")

        seq = frozen_entry(name, raw)["sequence"]
        literals = [t[4:] for t in seq if t.startswith("lit:")]
        relations = [t[4:] for t in seq if t.startswith("rel:")]
        failures.extend(
            f"{name}: unannotated number {tok}"
            for tok in literals
            if tok[0].isdigit() and ("." in tok or "{,}" in tok or int(tok) >= 1000)
        )
        stats["literals"] += len(literals)
        stats["relations"] += len(relations)
        for file, snippet in CRITICAL:
            if file == name:
                stats["critical"] += 1
                if text.count(snippet) != 1:
                    failures.append(f"{name}: critical inequality {snippet!r} missing or duplicated")
        if manifest is not None and frozen != {"sequence": seq}:
            failures.append(f"{name}: positional sequence differs from {MANIFEST.name}")

    failures.extend(f"missing table {k}" for k in sorted(set(expected_tables) - seen_tables))
    stats["keys"] = len(used_keys)
    return failures, stats


def _rep(text: str, old: str, new: str) -> str:
    if old not in text:
        raise AssertionError(f"anchor missing: {old!r}")
    return text.replace(old, new, 1)


def _swap(text: str, a: str, b: str) -> str:
    if a not in text or b not in text:
        raise AssertionError(f"swap anchor missing: {a!r}, {b!r}")
    return text.replace(a, "\0").replace(b, a).replace("\0", b)


MUTATIONS = [
    ("abstract floor swapped", "sections/00_abstract_intro.tex", lambda t: _swap(t, "{1{,}948}", "{1{,}881}")),
    ("unannotated decimal inserted", "sections/00_abstract_intro.tex", lambda t: t + "\nSpeedup is $1.50$.\n"),
    ("universal bound value tampered", "sections/01_model_universal_floor.tex", lambda t: _replace_nv(t, "fl.20.21.u", "1{,}988", "1{,}989")),
    ("counting inequality direction flipped", "sections/01_model_universal_floor.tex", lambda t: _rep(t, "\\ge\\; r_{\\mathsf{bad}}", "\\le\\; r_{\\mathsf{bad}}")),
    ("contiguous formula count changed", "sections/02_layout_gap_theorem.tex", lambda t: _rep(t, "$8$-subsets", "$9$-subsets")),
    ("layout table cell perturbed", "sections/02_layout_gap_theorem.tex", lambda t: _rep(t, "2{,}788 (+640)", "2{,}788 (+641)")),
    ("DP inequality direction flipped", "sections/03_dp_grid_lean_cert.tex", lambda t: _rep(t, "\\ge\\; 2^{\\,b+\\wgrind}", "\\le\\; 2^{\\,b+\\wgrind}")),
    ("DP table cell perturbed", "sections/03_dp_grid_lean_cert.tex", lambda t: _rep(t, "& 2{,}056 & \\sch{v7-6x21}", "& 2{,}057 & \\sch{v7-6x21}")),
    ("OP3 error bound direction flipped", "sections/04_engines_rom_security.tex", lambda t: _rep(t, "below $2^{-\\nv{op3.total80}", "above $2^{-\\nv{op3.total80}")),
    ("Witness MAXDEPTH exponent perturbed", "sections/05_streaming_cryptanalysis_eval.tex", lambda t: _rep(t, "& 98.68 & 122.68", "& 99.68 & 122.68")),
    ("Benchmark table header altered", "sections/05_streaming_cryptanalysis_eval.tex", lambda t: _rep(t, "Sign / Ver (s)", "Ver / Sign (s)")),
    ("TikZ layout cut modified", "figures/tikz_layout_cut.tex", lambda t: _rep(t, "\\cov(S)=8", "\\cov(S)=7")),
    ("arbitrary-partition floor tampered", "sections/01_model_universal_floor.tex", lambda t: _replace_nv(t, "fl.arb20.21", "2{,}062", "2{,}063")),
    ("OP3 table cell perturbed", "sections/A_op3_rom_proof.tex", lambda t: _rep(t, "& 133.42 & 128.00", "& 133.43 & 128.00")),
]


def _replace_nv(text: str, key: str, old: str, new: str) -> str:
    return _rep(text, f"\\nv{{{key}}}{{{old}}}", f"\\nv{{{key}}}{{{new}}}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--write-manifest", action="store_true")
    ap.add_argument("--no-self-test", action="store_true")
    args = ap.parse_args()

    sources = load_sources()
    if args.write_manifest:
        frozen = {k: frozen_entry(k, v) for k, v in sources.items()}
        MANIFEST.write_text(json.dumps(frozen, indent=0, separators=(",", ": ")) + "\n", encoding="utf-8", newline="\n")
        print(f"wrote {MANIFEST.name} ({len(frozen)} files frozen)")

    manifest = json.loads(MANIFEST.read_text(encoding="utf-8")) if MANIFEST.exists() else {}
    failures, stats = check(sources, manifest)
    print(f"tier 1: {stats['annotations']} annotations ({stats['keys']} keys), {stats['bounds']} bounds checked")
    print(f"tier 2: {stats['cells']} cells, {stats['headings']} headings across {stats['tables']} bound tables verified")
    print(f"tiers 3-4: {stats['literals']} literals, {stats['relations']} relations, {stats['critical']} critical eqs, {stats['diagrams']} diagrams")
    for msg in failures:
        print(f"  [FAIL] {msg}")
    if failures:
        return 1
    if not args.no_self_test:
        survived = [desc for desc, fn, mut in MUTATIONS if not check({**sources, fn: mut(sources[fn])}, manifest)[0]]
        print(f"mutation self-test: {len(MUTATIONS) - len(survived)}/{len(MUTATIONS)} rejected")
        if survived:
            print(f"[FAIL] accepted mutations: {survived}")
            return 1
    print("[PASS] all numbers, tables, relations, and diagrams verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())
