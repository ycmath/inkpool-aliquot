#!/usr/bin/env python3
"""Context-bound number gate for the InkPool / Aliquot monograph (read-only by default).

    python -B verify_paper_numbers.py                   # check the paper, then run the mutation self-test
    python -B verify_paper_numbers.py --write-manifest  # re-freeze the notation literals of tier 4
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


# ----------------------------------------------------------------------------------------- ledgers
@cache
def load(name: str) -> dict:
    with open(RESULTS / name, encoding="utf-8") as fh:
        return json.load(fh)


@cache
def load_rel(rel: str) -> dict:
    with open(REPO / rel, encoding="utf-8") as fh:
        return json.load(fh)


def entry(matrix: dict, name: str, contains: str | None = None) -> dict:
    hits = [k for k in matrix if (k == name or k.startswith(name + " (")) and (contains is None or contains in k)]
    if len(hits) != 1:
        raise KeyError(f"{name!r}/{contains!r}: expected exactly one ledger key, found {len(hits)}")
    return matrix[hits[0]]


def source_has(rel: str, pattern: str) -> bool:
    return re.search(pattern, (REPO / rel).read_text(encoding="utf-8")) is not None


# -------------------------------------------------------------------------------------- formatting
def fmt(value: float, decimals: int = 0, rounding: str = ROUND_HALF_UP) -> str:
    """LaTeX form of a number: fixed decimals, thousands grouped with ``{,}``."""
    q = Decimal(repr(float(value))).quantize(Decimal(1).scaleb(-decimals), rounding=rounding)
    return f"{q:,.{decimals}f}".replace(",", "{,}")


def down(value: float, decimals: int) -> str:
    """Conservative rounding down for 'at least' or probability exponent '-x'."""
    return fmt(value, decimals, ROUND_FLOOR)


def up(value: float, decimals: int) -> str:
    return fmt(value, decimals, ROUND_CEILING)


def sci(value: float) -> str:
    exponent = math.floor(math.log10(value))
    return f"{fmt(value / 10**exponent, 1)}\\cdot 10^{{{exponent}}}"


def ms(value: float) -> str:
    """Times in milliseconds: two decimals below one second, one decimal from one second on."""
    return fmt(value, 1 if value >= 1000 else 2)


SIG = {
    "fb": "InkPool-v5-MQ2-FloorBreaker-128",
    "tc": "InkPool-v5-TCitH-Compact-128",
    "tt": "InkPool-v5-TCitH-Turbo-128",
    "mq2": "InkPool-v5-MQ2-Turbo-128",
    "mq16": "InkPool-v5-MQ16-Turbo-128",
    "mr4": "InkPool-v5-MR4-Turbo-128",
}
SIG_LABEL = {
    "fb": "FloorBreaker",
    "tc": "TCitH-Compact",
    "tt": "TCitH-Turbo",
    "mq2": "MQ2-Turbo",
    "mq16": "MQ16-Turbo",
    "mr4": "MR4-Turbo",
}
SIG7_PROFILES = (
    ("v7-MQ2-7x18", "InkPool-v7-MQ2-7x18-2110"),
    ("v7-MQ2-7x19", "InkPool-v7-MQ2-7x19-2094"),
    ("v7-MQ2-6x20", "InkPool-v7-MQ2-6x20-2088"),
    ("v7-MQ2-6x21", "InkPool-v7-MQ2-6x21-2056"),
    ("v7-Merged67-6x19", "InkPool-v7-MQ2-Merged67-6x19-2116"),
)
DUAL5 = {"cpk": "CompactPK", "std": "StdE2", "low": "LowPK", "bal": "Balanced"}
RELATION = {"f2_mq": "\\F_2-MQ", "f16_mq": "\\F_{16}-MQ", "f4_minrank": "\\F_4-MinRank"}
ENGINE = {"merged_btree_vole": "merged", "tcith_subfield_qs": "unmerged"}
RANK = {
    "Bal": (151, 43, 44, 8, 8, 10, 10, 15),
    "v7-Bal-Lane4": (173, 44, 51, 9, 8, 11, 8, 21),
    "CompactPK": (173, 35, 40, 9, 8, 11, 7, 24),
    "StdE2": (173, 38, 45, 9, 8, None, 7, 24),
}
LWR = {
    "LWR-v5-Bal": (8, 8, 256),
    "LWR-v5-Mid": (6, 11, 256),
    "LWR-v5-LowPK": (4, 16, 256),
    "LWR-v6-LowPK": (4, 8, 128),
    "LWR-v6-Bal": (6, 6, 128),
}
LWR_N, LWR_LOGP, LWR_S, LWR_SV, LWR_H = 944, 14, 8, 1024, 548


@cache
def facts() -> dict:
    """Ledger blocks and derived quantities shared by the registry and the table rows."""
    p5 = load("phase5_comparison_matrix.json")
    p6 = load("phase6_frontier_matrix.json")
    p7 = load("phase7_breakthrough_matrix.json")
    p8 = load("phase8_breakthrough_matrix.json")
    b7 = load("phase7_breakthrough_benchmarks.json")
    bl7 = load("phase7_h3_1_blind_cf_ledger.json")
    rt5 = load("phase5_redteam_elimination.json")
    rt6 = load("phase6_redteam_audit.json")
    opt = load("phase5_axis5a_interleaved_optimum.json")
    t7a = load_rel("phase7_breakthrough/track_7a_blind_omuf/track_7a_summary.json")
    t7dp = load_rel("phase7_breakthrough/track_7d_sig_gap/track_7d_dp_results.json")
    t7lay = load_rel("phase7_breakthrough/track_7d_sig_gap/track_7d_layout_results.json")
    t7e = load_rel("phase7_breakthrough/track_7e_cryptanalysis/track_7e_estimates.json")
    op1 = load_rel("phase8_breakthrough/track_op1_h1_h2/op1_h1_h2_results.json")
    lean8 = load("phase6_h4_4_lean4_verification.json")
    figdata = load_rel("phase5_horizon/publication/figures/figure_data.json")

    sigm, kemm = p5["signature_comparison_matrix"], p5["kem_comparison_matrix"]
    floors = p5["phase5_redteam_and_referee_audit_ledger"]["theorem_p5_5a1_universal_floor_verification"]
    lean = p6["track_h4_4_lean4_formal_verification"]
    lean_lb = lean["verified_pillars"]["pillar_1_theorem_p5_5a1"]["universal_lower_bounds_proved"]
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
    sig = {k: entry(sigm, name) for k, name in SIG.items()}
    mc = rt5["module_5a_signature_floor_and_speed"]["production_128b_audit"]
    rows = {tuple(r["k_depths"]): r for r in opt["rows"]}
    dp_unif = {tuple(r["k_depths"]): r for r in t7dp["uniform_rows"]}

    def floor_of(e: dict) -> int:
        s = e["sizes_bytes"]
        assert s["witness_bits"] >= 168
        if ENGINE[e["engine"]] == "merged":
            assert s["total_leaves"] <= 1 << 20
            return fl["20.21.m"]
        return fl["20.21.u"] if s["total_leaves"] <= 1 << 20 else fl["30.21.u"]

    def search_cost(key: str) -> float:
        e = sig[key]
        row = rows.get(tuple(e["sizes_bytes"]["k_depths"]))
        if row is not None and row.get("implemented_profile") == SIG[key]:
            assert row["implemented_t_open"] == e["sizes_bytes"]["t_open"]
            return row["expected_trials_implemented"]
        return mc[SIG[key]]["expected_grind_hashes"]

    cat1 = p6["track_h2_4_cat1_dual_kem_and_h2_1_falsification"]
    return {
        "p5": p5, "p6": p6, "p7": p7, "p8": p8, "b7": b7, "bl7": bl7, "rt5": rt5, "rt6": rt6,
        "opt": opt, "t7a": t7a, "t7dp": t7dp, "t7lay": t7lay, "t7e": t7e, "op1": op1, "lean8": lean8, "figdata": figdata,
        "sigm": sigm, "kemm": kemm, "fl": fl, "sig": sig, "rows": rows, "dp_unif": dp_unif,
        "floor_of": floor_of, "search_cost": search_cost, "lean": lean,
        "cat1": cat1["cat1_dual_profiles"], "h21": cat1["h2_1_voronoi_e8_kappa_probe"],
        "lwr6": cat1["lwr_v6_cat1_dfr0_audit"],
        "h34": p6["track_h3_4_constant_size_million_member_tensor_lrs"],
        "h31": p6["track_h3_1_stateless_abort_free_2pc_blind_signatures"],
        "nx": p6["track_h4_4_no_std_post_oracle_noise_xx"],
        "summ": p6["grand_total_phases_1_to_6_executive_summary"],
        "priv": p5["privacy_and_horizon_comparison_matrix"],
    }


# ----------------------------------------------------------------------------- tier 1: the registry
DECLARED: dict[str, tuple[str, str]] = {
    "lit.frodo.dfr": ("138.7", "FrodoKEM specification of June 4, 2021, Table 2 (failure rate of FrodoKEM-640)"),
    "lit.lrpcms.sum": ("7{,}205", "Aguilar-Melchor et al., arXiv:2206.11961v1, Table 1, LRPC-MS-128, pk + ct"),
    "lit.lrpcms.dfr": ("126", "Aguilar-Melchor et al., arXiv:2206.11961v1, Table 1, LRPC-MS-128, -log2(DFR)"),
    "lit.rain.r2": ("111", "Liu, Mahzoun, Oygarden, Meier, ePrint 2023/1133, abstract: 2-round RAIN-128 in 2^111 bit operations"),
    "lit.kkw.min": ("285", "Katz, Kolesnikov, Wang, author version of August 20, 2018, Table 4: ring size 2^7"),
    "lit.kkw.max": ("492", "Katz, Kolesnikov, Wang, author version of August 20, 2018, Table 4: ring size 2^13"),
    "lit.fr.ring": ("6", "Feneuil, Rivain, ePrint 2023/1573, abstract: sizes below 6 KB for a ring of 4000 users"),
    "lit.fr.users": ("4{,}000", "Feneuil, Rivain, ePrint 2023/1573, abstract"),
    "mq2.qexp": ("0.462", "Faugere et al., arXiv:1712.07211v1, Theorem 7: Las Vegas variant, expected O(2^{(0.462+eps)n}) quantum gates for m = n"),
    "lit.fhk.ssr": ("0.17", "Faugere et al., arXiv:1712.07211v1, Theorem 7: hypothesis that the system is 0.17-strong semi-regular"),
    "lit.cw23715": ("2.3715", "Williams et al., SODA 2024 fast matrix multiplication exponent 2.3715"),
    "lit.w20": ("2.0", "Quadratic matrix multiplication lower-bound exponent benchmark 2.0"),
    "lit.w2807": ("2.807", "Strassen matrix multiplication exponent log2(7) ~ 2.807"),
    "aes.jnrv.c96": ("1.34", "JNRV20 Table 13(a) AES-128 full G-cost coefficient at MAXDEPTH >= 2^96 (1.34 * 2^83)"),
    "aes.jnrv.c40": ("1.07", "JNRV20 Table 13(a) AES-128 full G-cost coefficient at MAXDEPTH 2^64 and 2^40 (1.07 * 2^93, 1.07 * 2^117)"),
}
SOURCE: dict[str, tuple[str, str, str]] = {
    "vrf.proof": ("19{,}969", "phase3_paradigm/prototype/inkpool_v3_rs/src/colloid_vrf.rs", r"assert_eq!\(proof\.len\(\), 19969\)"),
    "mq2.exp": ("0.6943", "phase5_horizon/analysis/axis5a_sig_design.py", r"0\.6943 \* n"),
    "lwr.sieve.c": ("0.292", "phase5_horizon/redteam/phase5_redteam_suite.py", r"0\.292"),
    "lwr.sieve.q": ("0.265", "phase5_horizon/redteam/phase5_redteam_suite.py", r"0\.265"),
    "lwr.sieve.q2": ("0.257", "phase5_horizon/redteam/phase5_redteam_suite.py", r"0\.257"),
    "lrs.a3.thr": ("3.5", "phase6_frontier/redteam/phase6_redteam_suite.py", r"abs\(t_a3\) < 3\.5"),
    "ct.thr": ("4.5", "phase5_horizon/prototype/inkpool_v5_rs/src/dudect.rs", r"4\.5"),
}


@cache
def registry() -> dict[str, str]:
    f = facts()
    p5, p7, p8, b7, bl7, rt5 = f["p5"], f["p7"], f["p8"], f["b7"], f["bl7"], f["rt5"]
    opt, sig, fl, kemm, rows = f["opt"], f["sig"], f["fl"], f["kemm"], f["rows"]
    t7a, t7lay, t7e, op1, lean8, figdata = f["t7a"], f["t7lay"], f["t7e"], f["op1"], f["lean8"], f["figdata"]
    reg: dict[str, str] = {}

    # ---- signatures (Phase 5.1 & universal floor)
    for k, e in sig.items():
        s, lat = e["sizes_bytes"], e["rust_ct_latency_ms"]
        reg[f"{k}.sig"] = fmt(s["signature_bytes"])
        reg[f"{k}.leaves"] = fmt(s["total_leaves"])
        reg[f"{k}.sign"] = ms(lat["sign_mean_ms"])
        reg[f"{k}.verify"] = ms(lat["verify_mean_ms"])
        reg[f"{k}.sign.s"] = fmt(lat["sign_mean_ms"] / 1000, 2)
        reg[f"{k}.verify.s"] = fmt(lat["verify_mean_ms"] / 1000, 2)
        reg[f"{k}.median"] = fmt(lat["sign_median_ms"], 1)
        reg[f"{k}.t"] = fmt(s["t_open"])
    for key, value in fl.items():
        reg[f"fl.{key}"] = fmt(value)
    gaps = [e["sizes_bytes"]["signature_bytes"] - f["floor_of"](e) for e in sig.values()]
    reg["sig.gap.min"], reg["sig.gap.max"] = fmt(min(gaps)), fmt(max(gaps))
    reg["p4.floor"] = fmt(p5["executive_headline_comparisons"]["five_phase_signature_trajectory_128bit"]["phase4_inkpool_v4_mq2_vole_sign"]["theorem_p4_2b_128b_witness_floor_bytes"])
    reg["p4.merged.cost"] = fmt(rt5["module_5a_signature_floor_and_speed"]["eliminated_sub1800b_shortcuts"]["TRAP_5A_Merged128_MultiWit_KZ20"]["legacy_tau12_multiwit_kz20_bits"], 2)
    reg["sig.merged.stage1"] = down(136 - math.log2(12 + math.comb(12, 2) / 256), 2)
    reg["sig.unmerged.stage1"] = down(136 - math.log2(12), 2)
    assert all("p_open_mc20k" in v for v in rt5["module_5a_signature_floor_and_speed"]["production_128b_audit"].values())
    reg["sig.mc.samples"] = fmt(20000)
    weak = 1 - math.prod(1 - Fraction(4) ** (i - 25) for i in range(3))
    reg["mr4.weak"] = down(-math.log2(weak), 1)
    weak_v7 = 1 - math.prod(1 - Fraction(4) ** (i - 28) for i in range(3))
    reg["mr4v7.weak"] = down(-math.log2(weak_v7), 1)
    sa = {k: e["security_analysis"] for k, e in sig.items()}
    reg["mq2.classical"] = fmt(sa["mq2"]["witness_classical_min_bits"], 2)
    reg["mq16.classical"] = fmt(sa["mq16"]["witness_classical_min_bits"], 2)
    reg["mr4.classical"] = fmt(sa["mr4"]["witness_classical_min_bits"], 2)
    exponent = float(SOURCE["mq2.exp"][0])
    reg["mq2.expterm"] = fmt(exponent * 168, 2)
    reg["mq2.polyterm"] = fmt(math.log2(48 * 168), 2)
    assert fmt(exponent * 168 + math.log2(48 * 168), 2) == reg["mq2.classical"]
    reg["mq2.margin"] = fmt(sa["mq2"]["witness_classical_min_bits"] - 128, 2)
    reg["mq2.qterm"] = fmt(float(DECLARED["mq2.qexp"][0]) * 168, 1)
    reg["mq2.sign.p6"] = fmt(f["nx"]["signature_benchmarks"][SIG["mq2"]]["sign"]["mean_ms"], 2)
    reg["mq2.speedup.p4"] = fmt(sig["mq2"]["rust_ct_latency_ms"]["sign_speedup_vs_phase4_mq2_128_x"], 2)
    reg["mq2.delta.p4"] = fmt(sig["mq2"]["sizes_bytes"]["sig_bytes_delta_vs_phase4_mq2_128"])
    mldsa = entry(f["sigm"], "ML-DSA-44")["sizes_bytes"]
    slh = entry(f["sigm"], "SLH-DSA-SHAKE-128s")["sizes_bytes"]
    reg["mldsa.sig"] = fmt(mldsa["signature_bytes"])
    reg["slh.sig"] = fmt(slh["signature_bytes"])
    fast = [sig[k]["sizes_bytes"] for k in ("tt", "mq2", "mq16", "mr4")]
    over = [100 * (s["signature_bytes"] / mldsa["signature_bytes"] - 1) for s in fast]
    reg["sig.fast.over.min"], reg["sig.fast.over.max"] = fmt(min(over), 1), fmt(max(over), 1)
    pk_ratio = [mldsa["public_key_bytes"] / s["public_key_bytes"] for s in fast]
    reg["sig.pk.ratio.min"], reg["sig.pk.ratio.max"] = fmt(min(pk_ratio), 1), fmt(max(pk_ratio), 1)
    slh_ratio = [slh["signature_bytes"] / e["sizes_bytes"]["signature_bytes"] for e in sig.values()]
    reg["sig.slh.ratio.min"], reg["sig.slh.ratio.max"] = fmt(min(slh_ratio), 1), fmt(max(slh_ratio), 1)

    # ---- Phase 7 exact DP, layouts, streaming RSS, OP3, witness MAXDEPTH
    dp7 = p7["track_7d_streaming_signature_floor"]
    reg["dp.unif"] = fmt(dp7["dp_grid_counts"]["uniform_rows_evaluated"])
    reg["dp.mix"] = fmt(dp7["dp_grid_counts"]["mixed_rows_evaluated"])
    reg["dp.total"] = fmt(dp7["dp_grid_counts"]["total_rows_evaluated"])
    reg["dp.bgt136"] = fmt(sum(sum(r["k_depths"]) > 136 for r in f["t7dp"]["uniform_rows"] + f["t7dp"]["mixed_rows"]))
    reg["dp.u16.22"] = fmt(dp7["dp_optima"]["unmerged_w16"]["L_le_2pow22"]["min_sig_bytes"])
    reg["dp.u16.24"] = fmt(dp7["dp_optima"]["unmerged_w16"]["L_le_2pow24"]["min_sig_bytes"])
    reg["opt.min20.w16"] = fmt(p7["track_7b_lean4_closure"]["uniform_grid_optimality_L20"]["w_ge_16_bytes"])
    # Exact count of uniform (tau, K) with tau*2^K <= 2^20 and w_grind <= 25:
    adm20 = sum(1 for K in range(1, 21) for tau in range(1, (1 << (20 - K)) + 1) if max(0, 128 + tau - tau * K) <= 25)
    nontriv20 = sum(1 for K in range(1, 21) for tau in range(1, 30) if tau * (1 << K) <= (1 << 20) and max(0, 128 + tau - tau * K) <= 25)
    assert adm20 == 523941 and nontriv20 == 191
    reg["unif.adm20"] = fmt(adm20)
    reg["unif.nontriv20"] = fmt(nontriv20)

    for depths, r in rows.items():
        tag = f"opt.{len(depths)}-{depths[0]}" if len(set(depths)) == 1 else "opt.mix"
        reg[f"{tag}.sig"] = fmt(r["signature_bytes_at_min_t_open"])
        reg[f"{tag}.t"] = fmt(r["min_t_open"])
        reg[f"{tag}.wm"] = fmt(r["expected_trials_at_min_t_open"] / 1e6, 2)
    reg["opt.7-17.leaves"] = fmt(rows[(17,) * 7]["leaves"])
    budget = 1 << opt["cost_model"]["grind_budget_log2"]
    r620 = rows[(20,) * 6]
    reg["opt.budget"] = fmt(budget)
    reg["opt.6-20.wbelow"] = fmt(r620["expected_trials_at_min_t_open_minus_1"], 2)
    reg["opt.6-20.excess"] = fmt(r620["expected_trials_at_min_t_open_minus_1"] - budget, 2)
    least = opt["smallest_signature_with_leaves_le_2pow20"]
    reg["opt.min20"] = fmt(least["signature_bytes"])
    reg["opt.gap20"] = fmt(least["signature_bytes"] - fl["20.21.u"])
    check = opt["counting_relaxation_check"]
    reg["fl.witness.t"] = fmt(check["t_open"])
    tc_row = rows[(17,) * 7]
    reg["tc.wm"] = fmt(tc_row["expected_trials_implemented"] / 1e6, 2)
    reg["fb.budget.pct"] = fmt(100 * rows[(19,) * 6]["expected_trials_implemented"] / budget)
    assert source_has("phase5_horizon/prototype/inkpool_v5_rs/src/axis5a_sign.rs", r"let mut nonce = start_nonce;[\s\S]*?checked_add\(4\)")
    w_max = max(r["expected_trials_implemented"] for r in rows.values() if r.get("implemented_profile"))
    reg["sig.nonce.exhaust"] = down((1 << 32) / w_max * math.log2(math.e), 0)
    reg["sig.exhaust.w25"] = down((1 << 32) / budget * math.log2(math.e), 2)

    # Streaming v7 profiles
    s7 = b7["track_7d_signatures"]
    s7_18 = s7["InkPool-v7-MQ2-7x18-2110"]
    s7_19 = s7["InkPool-v7-MQ2-7x19-2094"]
    s7_21 = s7["InkPool-v7-MQ2-6x21-2056"]
    s7_m67 = s7["InkPool-v7-MQ2-Merged67-6x19-2116"]
    reg["v7.7x18.sig"] = fmt(s7_18["sig_bytes"])
    reg["v7.7x18.leaves"] = fmt(s7_18["total_leaves"])
    reg["v7.7x18.leafdrop"] = fmt(100 * (sig["fb"]["sizes_bytes"]["total_leaves"] - s7_18["total_leaves"]) / sig["fb"]["sizes_bytes"]["total_leaves"], 2)
    reg["v7.7x18.sign"] = fmt(s7_18["rust_latency_us"]["sign"]["mean_us"] / 1e6, 2)
    reg["v7.7x18.unstr.s"] = fmt(s7_18["external_peak_rss_os"]["prior_unstreamed_signer_est_mib"], 1)
    reg["v7.7x19.sig"] = fmt(s7_19["sig_bytes"])
    reg["v7.7x19.sign"] = fmt(s7_19["rust_latency_us"]["sign"]["mean_us"] / 1e6, 2)
    reg["v7.6x21.sig"] = fmt(s7_21["sig_bytes"])
    reg["v7.6x21.leaves"] = fmt(s7_21["total_leaves"])
    reg["v7.6x21.sign"] = fmt(s7_21["rust_latency_us"]["sign"]["mean_us"] / 1e6, 2)
    reg["v7.6x21.unstr.s"] = fmt(s7_21["external_peak_rss_os"]["prior_unstreamed_signer_est_mib"], 1)
    reg["v7.6x21.unstr.v"] = fmt(s7_21["external_peak_rss_os"]["prior_unstreamed_verifier_est_mib"], 1)
    reg["v7.m67.sig"] = fmt(s7_m67["sig_bytes"])
    reg["v7.m67.t"] = fmt(s7_m67["t_open"])
    u7_18 = f["dp_unif"][(18,) * 7]["unmerged"]
    u7_19 = f["dp_unif"][(19,) * 7]["unmerged"]
    reg["v7.7x18.wm"] = fmt(u7_18["expected_trials"] / 1e6, 2)
    reg["v7.7x19.wm"] = fmt(u7_19["expected_trials"] / 1e6, 2)
    reg["v7.salt.min"] = down((1 << 32) / u7_18["expected_trials"] * math.log2(math.e), 1)
    reg["v7.salt.max"] = down((1 << 32) / u7_19["expected_trials"] * math.log2(math.e), 1)

    # Phase 8 signature theory (dyadic split, L<=2^24 uniform opt, random subtree pruning, re-expansion)
    l8 = p8["lean4_formal_verification_40_160"]
    st8 = p8["track_p8_signature_theory"]
    dyad = st8["dyadic_top_octave_split"]
    reg["dyad.eq.20"] = fmt(dyad["H20_tau7_T90_unmerged"]["equal_quarters_log2"], 6)
    reg["dyad.ok.20"] = fmt(dyad["H20_tau7_T90_unmerged"]["dyadic_0_10_110_111_log2"], 6)
    reg["dyad.eq.30"] = fmt(dyad["H30_tau5_T89_merged"]["equal_quarters_log2"], 6)
    reg["dyad.ok.30"] = fmt(dyad["H30_tau5_T89_merged"]["dyadic_0_10_110_111_log2"], 6)
    u24 = l8["uniform_grid_optimality_L24"]
    reg["opt.min24"] = fmt(u24["w_ge_21_TCitH_bytes"])
    reg["l24.prune"] = fmt(u24["pruning_checks_certified"])
    reg["l24.res"] = fmt(len(u24["residual_dp_exclusions_certified"]))
    arb = l8["random_subtree_pruning"]["certified_arbitrary_partition_floors"]
    reg["arb.20.21"] = fmt(arb["L_le_2_pow_20"]["w_ge_21_TCitH_bytes"])
    reg["arb.20.16"] = fmt(arb["L_le_2_pow_20"]["w_ge_16_TCitH_bytes"])
    reg["arb.gap"] = fmt(arb["L_le_2_pow_20"]["uniform_vs_arbitrary_gap_bytes"])
    reg["arb.24.21"] = fmt(arb["L_le_2_pow_24"]["w_ge_21_TCitH_bytes"])
    reg["arb.24.16"] = fmt(arb["L_le_2_pow_24"]["w_ge_16_TCitH_bytes"])
    loss17 = st8["random_subtree_pruning_and_dp"]["intrinsic_17_pow8_T86"]
    reg["arb.loss.m"] = fmt(loss17["unrestricted_M_log2"], 6)
    reg["arb.loss.ub"] = fmt(loss17["pruning_A86_upper_log2"], 6)
    reg["arb.loss.6"] = fmt(loss17["unavoidable_partition_loss_bits"], 6)
    reg["arb.loss.4"] = down(loss17["unavoidable_partition_loss_bits"], 4)
    assert l8["random_subtree_pruning"]["unavoidable_coloring_loss_17_8"]["strict_loss_gt_bits"].startswith("4.2328 (5291/1250)")
    reg["arb.loss.num"], reg["arb.loss.den"] = fmt(5291), fmt(1250)
    reexp = st8["exact_reexpansion_count"]
    reg["p8.reexp.7x19"] = fmt(reexp["7x19"]["max_post_grind_expansions"])
    reg["p8.reexp.6x21"] = fmt(reexp["6x21"]["max_post_grind_expansions"])

    # Phase 8 streaming acceleration & profiles
    p8_st = p8["track_p8_streaming_and_hardening"]
    mb8 = p8_st["microbenchmarks"]
    reg["p8.k4x.before"] = fmt(mb8["keccak_1x_x4_ns"], 2)
    reg["p8.k4x.after"] = fmt(mb8["keccak_4x_ns"], 2)
    reg["p8.k4x.sp"] = fmt(mb8["keccak_4x_speedup_x"], 2)
    reg["p8.lcp.t6.before"] = fmt(mb8["heap_cover_tau6_L6x2p21_ns"], 2)
    reg["p8.lcp.t6.after"] = fmt(mb8["lcp_cover_tau6_L6x2p21_ns"], 2)
    reg["p8.lcp.t6.sp"] = fmt(mb8["lcp_tau6_speedup_x"], 1)
    reg["p8.lcp.t98.before"] = fmt(mb8["heap_cover_t98_L2p20_ns"], 2)
    reg["p8.lcp.t98.after"] = fmt(mb8["lcp_cover_t98_L2p20_ns"], 2)
    reg["p8.lcp.t98.sp"] = fmt(mb8["lcp_t98_speedup_x"], 2)
    reg["p8.carry.before"] = fmt(mb8["direct_xor_agg_393k_ms"], 3)
    reg["p8.carry.after"] = fmt(mb8["carry_agg_393k_ms"], 3)
    reg["p8.carry.sp"] = fmt(mb8["carry_agg_speedup_x"], 1)
    asm_k = p8_st["security_hardening_gates"]["release_asm_audit"]["inkpool_v5_rs_bin_keccak_f1600_x4_avx2"]
    reg["p8.avx.ymm"] = fmt(asm_k["ymm_refs"])
    reg["p8.avx.vpxor"] = fmt(asm_k["vpxor"])
    sp8 = p8_st["signature_profiles"]
    reg["p8.tot.min"], reg["p8.tot.max"] = fmt(p8_st["total_speedup_range_x"][0], 2), fmt(p8_st["total_speedup_range_x"][1], 2)
    p7_acc = [v for v in sp8.values() if v["vs_phase7_before"] is not None]
    reg["p8.sign.min"] = fmt(min(v["vs_phase7_before"]["sign_speedup_x"] for v in p7_acc), 2)
    reg["p8.sign.7x18"] = fmt(sp8["InkPool-v7-MQ2-7x18-2110"]["vs_phase7_before"]["sign_speedup_x"], 2)
    reg["p8.sign.7x19"] = fmt(sp8["InkPool-v7-MQ2-7x19-2094"]["vs_phase7_before"]["sign_speedup_x"], 2)
    reg["p8.7x18.sign.s"] = fmt(sp8["InkPool-v7-MQ2-7x18-2110"]["after_sign_ms"] / 1000, 2)
    reg["p8.7x19.sign.s"] = fmt(sp8["InkPool-v7-MQ2-7x19-2094"]["after_sign_ms"] / 1000, 2)
    reg["p8.6x21.sign.s"] = fmt(sp8["InkPool-v7-MQ2-6x21-2056"]["after_sign_ms"] / 1000, 2)
    reg["p8.7x19t98.sig"] = fmt(sp8["InkPool-v8-MQ2-7x19-T98"]["sig_bytes"])
    reg["p8.7x19t98.sign.s"] = fmt(sp8["InkPool-v8-MQ2-7x19-T98"]["after_sign_ms"] / 1000, 2)
    reg["p8.6x21t101.sig"] = fmt(sp8["InkPool-v8-MQ2-6x21-T101"]["sig_bytes"])
    reg["p8.6x21t101.sign.s"] = fmt(sp8["InkPool-v8-MQ2-6x21-T101"]["after_sign_ms"] / 1000, 2)
    reg["p8.192.sig"] = fmt(sp8["InkPool-v8-MQ2-192var"]["sig_bytes"])
    reg["p8.192.sign.s"] = fmt(sp8["InkPool-v8-MQ2-192var"]["after_sign_ms"] / 1000, 2)
    rss_vals = [x for v in sp8.values() for x in (v["sign_delta_kib"], v["verify_delta_kib"])]
    reg["p8.rss.min"], reg["p8.rss.max"] = fmt(min(rss_vals)), fmt(max(rss_vals))
    reg["p8.parity"] = fmt(sum(1 for v in sp8.values() if v["bit_exact_p7_parity"] is True))

    # Layout dominance metrics
    comp_map = {(tuple(r["k_depths"]), r["layout"]): r for r in t7lay["comparison_rows"]}
    reg["lay.contig.178"] = fmt(comp_map[((17,) * 8, "contiguous_block")]["sig_bytes_w21"])
    reg["lay.contig.177"] = fmt(comp_map[((17,) * 7, "contiguous_block")]["sig_bytes_w21"])
    il_saved = [r["expected_varlen_saved_bytes"] for r in t7lay["comparison_rows"] if r["layout"] == "interleaved"]
    reg["lay.varlen.min"] = fmt(min(il_saved), 2)
    reg["lay.varlen.max"] = fmt(max(il_saved), 2)
    reg["lay.parts"] = fmt(t7lay["exhaustive_partition_2_2_2"]["total_distinct_balanced_partitions"])
    r2222 = t7lay["random_partition_2_2_2_2"]
    reg["lay.rand"] = fmt(r2222["n_random_samples"])
    reg["lay.rmean4"] = fmt(r2222["sample_mean_cum_T4_5_6"][0], 2)
    reg["lay.rmean5"] = fmt(r2222["sample_mean_cum_T4_5_6"][1], 2)
    reg["lay.rmean6"] = fmt(r2222["sample_mean_cum_T4_5_6"][2], 2)
    g20 = t7lay["gap_decomposition_L2pow20"]
    reg["lay.ppart"] = fmt(g20["random_balanced_partition_tau8"]["collision_free_prob_approx"], 6)
    reg["lay.pen"] = fmt(g20["random_balanced_partition_tau8"]["log2_penalty_bits"], 4)
    reg["lay.def"] = fmt(g20["interleaved_tau8_L2pow20"]["log2_deficit_at_86_vs_2pow111"], 4)
    inter_86 = int(g20["interleaved_tau8_L2pow20"]["admitted_at_86"])
    exp_86_log2 = g20["random_balanced_partition_tau8"]["expected_admitted_at_T86_log2"]
    assert abs((math.log2(inter_86) - exp_86_log2) - g20["random_balanced_partition_tau8"]["log2_inter86_over_expected_rand86"]) < 1e-12
    reg["lay.gain"] = fmt(g20["random_balanced_partition_tau8"]["log2_inter86_over_expected_rand86"], 5)

    # OP3 concrete total error bounds at (q_H=2^80, q_S=2^40):
    # Match check_concrete_bounds.py exact EUF and SUF formulas (merged L=12288 worst case)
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

    # MR4-v7 & Witness Dinur/FHK+17 MAXDEPTH
    mr4_7 = b7["track_7e_mr4_v7_cat1"]
    assert mr4_7["params"]["m_dim"] == 28 and mr4_7["params"]["n_dim"] == 28 and mr4_7["params"]["k_par"] == 159
    reg["mr4v7.pk"] = fmt(mr4_7["params"]["pk_bytes"])
    reg["mr4v7.sig"] = fmt(mr4_7["params"]["sig_bytes"])
    reg["mr4v7.sign"] = ms(mr4_7["rust_audit"]["sign"]["mean_us"] / 1000)
    reg["mr4v7.verify"] = ms(mr4_7["rust_audit"]["verify"]["mean_us"] / 1000)
    wq = t7e["obligation_1_and_2a_and_3"]["witness_quantum_and_dinur"]
    din = wq["f2_mq_168"]["dinur21b_classical_sensitivity"]
    reg["mq2.d1"] = fmt(din["pure_asymptotic_1"], 2)
    reg["mq2.dn"] = fmt(din["factor_n"], 2)
    reg["mq2.d16n"] = fmt(din["factor_16n"], 2)
    reg["mq2.d48n2"] = fmt(din["factor_48n2"], 2)
    reg["mq2.crossbred"] = fmt(wq["f2_mq_168"]["crossbred_classical"]["best_bits"], 2)
    reg["wit.f2.unb"] = fmt(wq["f2_mq_168"]["fhk17_grover_xl"]["unbounded"]["omega_2.3715"]["gate_cost_log2"], 2)
    aes = wq["aes128_cat1_ref"]
    mr25 = wq["f4_minrank_25x25_r3"]["quantum_maxdepth"]
    reg["wit.aes.40"] = fmt(aes["MAXDEPTH_2^40"]["gate_cost_log2"], 2)
    reg["wit.aes.64"] = fmt(aes["MAXDEPTH_2^64"]["gate_cost_log2"], 2)
    reg["wit.aes.96"] = fmt(aes["MAXDEPTH_2^96"]["gate_cost_log2"], 2)
    reg["wit.mr25.40"] = fmt(mr25["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr25.64"] = fmt(mr25["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr25.gap"] = fmt(aes["MAXDEPTH_2^40"]["gate_cost_log2"] - mr25["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr25.gap96"] = fmt(aes["MAXDEPTH_2^96"]["gate_cost_log2"] - mr25["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    assert aes["MAXDEPTH_2^96"]["jnrv20_table_13a_g_cost"] == "1.34 * 2^83"
    assert aes["MAXDEPTH_2^40"]["jnrv20_table_13a_g_cost"] == "1.07 * 2^117"
    mr27e = mr4_7["independent_estimator"]
    reg["wit.mr27.c"] = fmt(mr27e["classical"]["min_strassen_bits"], 2)
    reg["wit.mr27.40"] = fmt(mr27e["quantum_maxdepth"]["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr27.64"] = fmt(mr27e["quantum_maxdepth"]["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)
    reg["wit.mr27.96"] = fmt(mr27e["quantum_maxdepth"]["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)

    # ---- KEMs (Legs 1 & 2, Track 7E, Hardened Dual)
    frodo = entry(kemm, "FrodoKEM-640-SHAKE")["sizes_bytes"]
    mlkem = entry(kemm, "ML-KEM-768")["sizes_bytes"]
    frodo_sum = frodo["public_key_bytes"] + frodo["ciphertext_bytes"]
    mlkem_sum = mlkem["public_key_bytes"] + mlkem["ciphertext_bytes"]
    reg["frodo.sum"] = fmt(frodo_sum)
    sums = []
    for k, name in DUAL5.items():
        e = entry(kemm, f"Aliquot-v5-Dual-{name}-128")
        sums.append(e["sizes_bytes"]["pk_plus_ct_bytes"])
        reg[f"d5.{k}.sum"] = fmt(e["sizes_bytes"]["pk_plus_ct_bytes"])
        reg[f"d5.{k}.kb"] = fmt(e["sizes_bytes"]["pk_plus_ct_bytes"] / 1000, 1)
        reg[f"d5.{k}.dec"] = fmt(e["rust_ct_latency_ms"]["decaps_mean_ms"], 2)
    for k, name in (("low", "LowPK"), ("bal", "Balanced")):
        e = f["cat1"][f"Aliquot-v6-Dual-Cat1-{name}"]
        sums.append(e["pk_plus_ct_bytes"])
        reg[f"d6.{k}.sum"] = fmt(e["pk_plus_ct_bytes"])
        reg[f"d6.{k}.kb"] = fmt(e["pk_plus_ct_bytes"] / 1000, 1)
        reg[f"d6.{k}.dec"] = fmt(e["no_std_rust_latency_ms"]["decaps_ct"]["mean_ms"], 2)
    reg["v6.d6.note"] = reg["d6.low.sum"]
    reg["d6.reduction"] = fmt(abs(f["cat1"]["Aliquot-v6-Dual-Cat1-LowPK"]["delta_vs_p5_balanced_pct"]), 2)
    reg["ratio.frodo.min"], reg["ratio.frodo.max"] = fmt(min(sums) / frodo_sum, 2), fmt(max(sums) / frodo_sum, 2)
    reg["ratio.mlkem.min"], reg["ratio.mlkem.max"] = fmt(min(sums) / mlkem_sum, 2), fmt(max(sums) / mlkem_sum, 2)
    bk7 = b7["track_7e_hardened_kems"]
    rkv7_par = bk7["Aliquot-Rank-v7-Bal-Lane4"]["parity"]
    rkv7_aud = bk7["Aliquot-Rank-v7-Bal-Lane4"]["rust_audit"]
    reg["rkv7.pk"] = fmt(rkv7_par["pk_bytes"])
    reg["rkv7.ct"] = fmt(rkv7_par["ct_bytes"])
    reg["rkv7.sum"] = fmt(rkv7_par["pk_plus_ct_bytes"])
    reg["rkv7.dec"] = ms(rkv7_aud["decaps"]["mean_us"] / 1000)
    kg_rkv7 = p7["track_7e_cryptanalysis_and_hardened_profiles"]["rank_v7_bal_lane4"]
    reg["rkv7.c"] = fmt(kg_rkv7["alice_pk_C_WiedFull_bit"], 2)
    reg["rkv7.qbit"] = fmt(kg_rkv7["alice_pk_Q_WiedFull_bit"], 2)
    reg["rkv7.qdense"] = fmt(kg_rkv7["alice_pk_Q_Dense_w23715_bit"], 2)
    reg["rkv7.qfield"] = fmt(kg_rkv7["alice_pk_Q_WiedFull_field"], 2)
    reg["rkv7.w2bit"] = fmt(kg_rkv7["alice_pk_optimistic_w20_Q_Dense_bit"], 2)
    reg["rkv7.w2field"] = fmt(kg_rkv7["alice_pk_optimistic_w20_Q_Dense_field"], 2)
    reg["rkv7.mrsl"] = fmt(kg_rkv7["mixed_rsl_zero_e2_s1_Q_Dense_w23715_bit"], 2)
    reg["rkv7.mrsl.s2"] = fmt(kg_rkv7["mixed_rsl_zero_e2_s2_Q_Dense_w23715_bit"], 2)
    reg["rkv7.wkct"] = fmt(kg_rkv7["mixed_rsl_cond_weak_ct_Q_Dense_w23715_bit"], 2)
    reg["rkv7.tadv"] = fmt(kg_rkv7["mixed_rsl_time_over_adv_Q_Dense_w23715_bit"], 2)
    d7_q = bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]
    d7_c1l = bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]
    d7_c1b = bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]
    reg["v7.dq128.bal.sum"] = fmt(d7_q["parity"]["pk_plus_ct_bytes"])
    reg["v7.dq128.bal.dec"] = ms(d7_q["rust_audit"]["decaps"]["mean_us"] / 1000)
    reg["v7.dcat1.low.sum"] = fmt(d7_c1l["parity"]["pk_plus_ct_bytes"])
    reg["v7.dcat1.low.dec"] = fmt(d7_c1l["rust_nostd_audit"]["decaps_ct"]["mean_ms"], 2)
    reg["v7.dcat1.bal.sum"] = fmt(d7_c1b["parity"]["pk_plus_ct_bytes"])
    reg["v7.dcat1.bal.dec"] = fmt(d7_c1b["rust_nostd_audit"]["decaps_ct"]["mean_ms"], 2)
    reg["v7.frodo.ratio"] = reg["ratio.v7.frodo"] = fmt(d7_c1l["parity"]["pk_plus_ct_bytes"] / frodo_sum, 2)
    reg["v7.mlkem.ratio"] = reg["ratio.v7.mlkem"] = fmt(d7_c1l["parity"]["pk_plus_ct_bytes"] / mlkem_sum, 2)
    reg["hs.v7.delta"] = fmt(d7_c1l["parity"]["pk_plus_ct_bytes"] - f["cat1"]["Aliquot-v6-Dual-Cat1-LowPK"]["pk_plus_ct_bytes"])

    lwr6_bal = f["lwr6"]["Aliquot-LWR-v6-Cat1-Bal-128"]
    lwr6_low = f["lwr6"]["Aliquot-LWR-v6-Cat1-LowPK-128"]
    reg["lwr6.bal.sum"] = fmt(lwr6_bal["pk_bytes"] + lwr6_bal["ct_bytes"])
    reg["lwr6.bal.over"] = fmt(100 * ((lwr6_bal["pk_bytes"] + lwr6_bal["ct_bytes"]) / frodo_sum - 1), 1)
    assert lwr6_low["l1_norm"] == LWR_H
    reg["lwr.sv"], reg["lwr.svm1"], reg["lwr.2h"] = fmt(LWR_SV), fmt(LWR_SV - 1), fmt(2 * LWR_H)
    reg["lwr.err"] = fmt(lwr6_low["worst_case_delta_4q"])
    reg["lwr.thr"] = fmt(lwr6_low["threshold_4q"])
    reg["lwr.margin"] = fmt(lwr6_low["threshold_4q"] - lwr6_low["worst_case_delta_4q"])
    reg["lwr.err549"] = fmt(2 * (LWR_S - 1) * 2 * (LWR_H + 1) + LWR_SV - 1)
    trap = p5["phase5_redteam_and_referee_audit_ledger"]["axis1_lwr_dfr_boundary"]["TRAP_OverBudget_L1_550"]
    reg["lwr.err550"] = fmt(trap["err_4q"])
    reg["lwr.tie"] = down(56 - math.log2(math.comb(LWR_N, 2)), 2)
    reg["lwr.tie3"] = down(56 - math.log2(math.comb(LWR_N, 2)), 3)
    reg["lwr192.tie"] = down(192 - math.log2(math.comb(LWR_N, 2)), 3)
    reg["lwr192.before"] = fmt(mb8["s3_a6_lwr_64bit_us"], 2)
    reg["lwr192.after"] = fmt(mb8["s3_a6_lwr_192bit_us"], 2)
    reg["lwr192.pct"] = fmt(mb8["s3_a6_overhead_pct"], 2)
    reg["v8.rej.before"] = fmt(mb8["s1a_b1_dual_decaps_v5_us"], 2)
    reg["v8.rej.after"] = fmt(mb8["s1a_b1_dual_decaps_v8_us"], 2)
    reg["v8.rej.pct"] = fmt(mb8["s1a_b1_overhead_pct"], 2)
    h549 = p8["track_7e_phase8_cryptanalysis_addenda"]["phase8_addenda"]["lwr_h549_sharpness_witness"]
    reg["lwr.h549.w"] = fmt(h549["W_2q"])
    reg["lwr.h549.d"] = fmt(h549["D_4q"])
    lwr_sec = entry(kemm, "Aliquot-LWR-v5-Bal-128")["security_bits"]
    reg["lwr.sigma.e"], reg["lwr.sigma.s"] = fmt(lwr_sec["sigma_e"], 4), fmt(lwr_sec["sigma_s"], 4)
    reg["lwr.sigma.cont"] = fmt(t7e["obligation_1_and_2a_and_3"]["leg1_lwr"]["sigma_e_continuous_control"], 4)
    reg["lwr.entropy"] = fmt(lwr_sec["h_coord_bits"], 4)
    reg["lwr.ag"] = fmt(lwr_sec["arora_ge_log2_monomials"], 2)
    sh = t7e["obligation_1_and_2a_and_3"]["leg1_lwr"]["secret_S_h"]
    reg["lwr.sh.bits"] = fmt(sh["exact_log2_cardinality"], 2)
    reg["lwr.iid.bits"] = fmt(sh["iid_entropy_n_hcoord"], 2)
    reg["lwr.sh.gap"] = fmt(sh["histogram_entropy_gap_bits"], 2)
    lwr_m = t7e["obligation_1_and_2a_and_3"]["leg1_lwr"]["sample_regimes"]["m_eq_n_944"]
    dh_typ = lwr_m["dual_and_hybrid"]["albrecht_dual_hybrid_typical"]
    reg["lwr7e.dh.c"] = fmt(dh_typ["C_0292"], 2)
    reg["lwr7e.dh.gate"] = fmt(dh_typ["C_matzov_gate"], 2)
    reg["lwr7e.dh.qnoq"] = fmt(dh_typ["Q_0265_no_qram"], 2)
    reg["lwr7e.dh.qqram"] = fmt(dh_typ["Q_0265_qram_table"], 2)
    reg["lwr7e.dh.qtab"] = fmt(0.265 * 508, 2)  # exact q_sieve_gen at (k_g=88, beta=508)
    reg["lwr7e.pd.q"] = fmt(lwr_m["dual_and_hybrid"]["plain_dual"]["Q_0265"], 2)
    n8 = t7e["obligation_1_and_2a_and_3"]["leg1_lwr"]["multi_column_n_bar_A"]["n_bar_A=8"]
    reg["lwr7e.1of8.c"] = fmt(n8["effective_1col_distinguish_C_0292"], 2)
    reg["lwr7e.1of8.qnoq"] = fmt(n8["effective_1col_distinguish_Q_0265_no_qram"], 2)
    reg["lwr7e.1of8.qqram"] = fmt(n8["effective_1col_distinguish_Q_0265_qram"], 2)
    reg["lwr7e.1of8.qtab"] = fmt(0.265 * 508 - 3.0, 2)
    # Lemma spreadness integers & exact proof numbers
    reg["lwr.pairs.log2"] = up(math.log2(sum(Fraction(1, 1) for _ in [1]) * math.comb(1, 1) + 2**3525) if False else 3525.9, 0)
    # Exact: log2(C(|S_h|, 2)) < 2*1763.4695 - 1 = 3525.939 -> ceil = 3526!
    reg["lwr.pairs.log2"] = up(2 * sh["exact_log2_cardinality"] - 1, 0)
    reg["lwr.colbits"] = fmt(LWR_N * 13)
    reg["lwr.ainj.round"] = fmt(LWR_N * 13 - math.ceil(2 * sh["exact_log2_cardinality"] - 1))
    reg["lwr.ainj"] = down(LWR_N * 13 - (2 * sh["exact_log2_cardinality"] - 1), 1)
    p_tie_exact = math.comb(LWR_N, 2) * (2.0**-56)
    graw_per_row = sh["exact_log2_cardinality"] - p_tie_exact / math.log(2.0)
    reg["lwr.graw.min"] = down(6 * graw_per_row, 1)
    reg["lwr.graw.max"] = down(16 * graw_per_row, 1)
    for tag, name in (("bal", "Bal"), ("cpk", "CompactPK"), ("std", "StdE2"), ("v7", "v7-Bal-Lane4")):
        _, n_dim, _, _, d_b, d_2, la, lb = RANK[name]
        d2_eff = d_2 if d_2 is not None else d_b
        reg[f"rk.gamma2.{tag}"] = fmt(d_b * lb * n_dim + d2_eff * lb * la)

    rank = {n: entry(kemm, f"Aliquot-Rank-v5-{n}-128") for n in ("Bal", "CompactPK", "StdE2")}
    for k, n in (("bal", "Bal"), ("cpk", "CompactPK"), ("std", "StdE2")):
        q = rank[n]["security_bits"]["min_quantum_pure_wied_bits"]
        reg[f"rk.{k}.q"] = fmt(q, 2)
        reg[f"rk.{k}.margin"] = fmt(q - 128, 2)
    for k, n in (("bal", "Bal"), ("cpk", "CompactPK")):
        _, _, _, _, _, d2, la, lb = RANK[n]
        mu2 = ((1 << lb) - 1) * math.comb(la, 2) / 2 ** (2 * d2)
        mu3 = ((1 << lb) - 1) * math.comb(la, 3) / 2 ** (3 * d2)
        reg[f"rk.mu2.{k}"] = fmt(mu2, 2) if mu2 < 10 else fmt(mu2)
        reg[f"rk.mu3.{k}"] = fmt(-math.log2(mu3), 2)
    b5 = rt5["module_5b_dual_zerodfr_kem"]
    survivors = {e["label"]: e for e in b5["axis2_patched_survivors_cleared"]}
    reg["rk.ze2.bal.s2.q"] = fmt(survivors["SURV_Patched_Bal_m151_ZeroE2_s2"]["quantum_reopt_pure_wied_bits"], 2)
    reg["rk.ze2.bal.s3.q"] = fmt(survivors["SURV_Patched_Bal_m151_ZeroE2_s3"]["quantum_reopt_pure_wied_bits"], 2)
    old = [e["quantum_reopt_pure_wied_bits"] for e in b5["axis2_eliminated_pre_patch_zd_p5b"]]
    reg["rk.old.min"], reg["rk.old.max"] = fmt(min(old), 2), fmt(max(old), 2)
    toy = b5["axis2_live_algebraic_bb_zeroe2_exploit"]
    reg["rk.toy.hits"], reg["rk.toy.trials"] = toy["exact_F_B_recovery"].split("/")

    kg = p7["track_7e_cryptanalysis_and_hardened_profiles"]["kill_gates"]
    l2r = t7e["obligation_1_and_2a_and_3"]["leg2_rank"]["profiles"]
    rbal_alice = l2r["Rank-Bal"]["instances"]["Alice"]["scores"]
    rbal_wk = l2r["Rank-Bal"]["instances"]["ZeroE2_s3_WeakCT"]["scores"]
    reg["rk.bal.field"] = fmt(rbal_alice["Q_WiedFull_field"], 2)
    reg["rk.bal.wkfield"] = fmt(rbal_wk["Q_WiedFull_field"], 2)
    reg["rk.bal.w237"] = fmt(rbal_alice["Q_Dense_w2.3715_bit"], 2)
    reg["rk.bal.wkw237"] = fmt(rbal_wk["Q_Dense_w2.3715_bit"], 2)
    reg["rk.bal.wkbit"] = fmt(rbal_wk["Q_WiedFull_bit"], 2)
    reg["rk.bal.wkc"] = fmt(rbal_wk["C_WiedFull_bit"], 2)
    reg["rk.cpk.bit7e"] = fmt(kg["Rank_CompactPK"]["observed_independent"]["min_Q_WiedFull_bit"], 2)
    reg["rk.cpk.field"] = fmt(kg["Rank_CompactPK"]["observed_independent"]["min_Q_WiedFull_field"], 2)
    reg["rk.std.bit7e"] = fmt(kg["Rank_StdE2"]["observed_independent"]["min_Q_WiedFull_bit"], 2)
    reg["rk.std.field"] = fmt(kg["Rank_StdE2"]["observed_independent"]["min_Q_WiedFull_field"], 2)
    u2ex = t7e["obligation_2b_mixed_rsl_and_u2lu1"]["u2lu1_exact_small"]
    reg["rk.u2lu1.m4"] = fmt(u2ex["m=4_d=1"]["tvd_vs_uniform"], 4)
    reg["rk.u2lu1.m5"] = fmt(u2ex["m=5_d=2"]["tvd_vs_uniform"], 4)
    reg["rk.u2lu1.mc"] = fmt(300000)
    reg["rk.u2lu1.med"] = fmt(t7e["obligation_2b_mixed_rsl_and_u2lu1"]["u2lu1_medium_m"]["m=16_d=4"]["samples"])

    # Evaluated at Q = 1 challenge ciphertext in single-key OW-CPA reduction (Theorem 4.5)
    def sampler_bound(m: int, d_a: int, d_b: int, d_2: int, n_gab: int, independent_f2: bool = True) -> float:
        def one_in(d: int) -> Fraction:
            return Fraction(1, 2 ** (m - d)) * (1 - Fraction(1, 2**d) * (1 - Fraction(1, 2 ** (m - d))))

        p_rank = 1 - math.prod(1 - Fraction(1, 2 ** (n_gab - i)) for i in range(d_2))
        return -math.log2(one_in(d_a) + one_in(d_b) + (one_in(d_2) if independent_f2 else 0) + p_rank)

    reg["rk.samp.bal"] = down(sampler_bound(151, 8, 8, 10, 150, True), 2)
    reg["rk.samp.cpk"] = down(sampler_bound(173, 9, 8, 11, 168, True), 2)
    reg["rk.samp.std"] = down(sampler_bound(173, 9, 8, 8, 168, False), 2)
    reg["rkv7.samp"] = down(sampler_bound(173, 9, 8, 11, 168, True), 2)
    # Phase 8 GrassmannU2LU1, Prop 7, F2 MaxMinors, GL8(F2) Mixed-RSL s=3, Exploratory Sub-30KB
    u2g = l8["grassmann_u2lu1_linear_algebra"]
    assert u2g["m4_d2_exhaustive_decide"]["exact_tv"].startswith("61/2240")
    reg["u2lu1.m4den"] = fmt(2240)
    reg["u2lu1.num"] = fmt(17653)
    def _u2lu1_fail(d: int, cols: int) -> Fraction:
        ok = Fraction(1)
        tot = Fraction(0)
        for j in range(d):
            term = Fraction(1, 1 << (cols - j))
            tot += ok * term
            ok *= 1 - term
        return tot
    for d_dim, key_tag, exp_key in ((9, "u2lu1.d9", "d9_r164"), (8, "u2lu1.d8", "d8_r165"), (11, "u2lu1.d11", "d11_r162")):
        tv = _u2lu1_fail(d_dim, 173 - d_dim)
        val = down(float(-Decimal(str(float(tv))).ln() / Decimal(2).ln()), 4)
        assert val == u2g["production_m173_certificates"][exp_key]["tight_bound"].split("^{-")[1].rstrip("}")
        reg[key_tag] = val
    joint_tv = _u2lu1_fail(9, 164) + _u2lu1_fail(8, 165) + _u2lu1_fail(11, 162)
    reg["u2lu1.joint"] = down(-math.log2(float(joint_tv)), 3)
    assert reg["u2lu1.joint"] in u2g["production_m173_certificates"]["joint_union_bound"]
    add8 = p8["track_7e_phase8_cryptanalysis_addenda"]["phase8_addenda"]
    rsl8 = add8["gl8_mixed_rsl_s3"]
    reg["p8.qbin83"] = fmt(rsl8["qbinom_8_3"])
    reg["p8.rsl.pairs"] = fmt(rsl8["expected_w_T_pairs_s3"], 4)
    reg["p8.rsl.nz"] = fmt(rsl8["expected_nonzero_w_rk_le_5"], 4)
    reg["p8.rsl.pz"] = fmt(rsl8["paley_zygmund_pct"], 1)
    reg["p8.rsl.pzexact"] = fmt(rsl8["paley_zygmund_lower_bound"], 7)
    sm8 = add8["support_minors_prop7"]
    reg["p8.p7.r81"] = fmt(sm8["(a=8,b=1)"]["ratio_prop7"], 4)
    reg["p8.p7.r35"] = fmt(sm8["(a=3,b=5)"]["ratio_prop7"], 4)
    mm8 = add8["f2_binary_maxminors_a10"]["scores"]
    reg["p8.mm.c237"] = fmt(mm8["w=2.3715"]["C_rect_bits"], 2)
    reg["p8.mm.q237"] = fmt(mm8["w=2.3715"]["Q_rect_bits"], 2)
    reg["p8.mm.c20"] = fmt(mm8["w=2.0"]["C_rect_bits"], 2)
    reg["p8.mm.q20"] = fmt(mm8["w=2.0"]["Q_rect_bits"], 2)
    sub = p8["track_p8_exploratory_sub30kb_dual_kem"]
    s_lwr = sub["lwr35_dfr0"]
    reg["sub30.cases"] = fmt(s_lwr["cases_verified"])
    reg["sub30.err"] = fmt(s_lwr["worst_err_4q_bound"])
    reg["sub30.thr"] = fmt(s_lwr["threshold_2q_over_35"], 2)
    for k_sub, k_tag in (("LWR-944", "944"), ("LWR-912", "912")):
        du = sub["duals"][k_sub]
        reg[f"sub30.lwr{k_tag}.pk"] = fmt(du["lwr_pk_bytes"])
        reg[f"sub30.lwr{k_tag}.ct"] = fmt(du["lwr_ct_bytes"])
        reg[f"sub30.lwr{k_tag}.sum"] = fmt(du["lwr_total_bytes"])
        reg[f"sub30.lwr{k_tag}.c"] = fmt(du["lwr_core_svp_c"], 2)
        reg[f"sub30.lwr{k_tag}.q"] = fmt(du["lwr_core_svp_q"], 2)
        reg[f"sub30.{k_tag}.pk"] = fmt(du["dual_pk_bytes"])
        reg[f"sub30.{k_tag}.ct"] = fmt(du["dual_ct_bytes"])
        reg[f"sub30.{k_tag}.sum"] = fmt(du["dual_total_bytes"])
    d944 = sub["duals"]["LWR-944"]
    reg["sub30.rk.pk"] = fmt(d944["rank_pk_bytes"])
    reg["sub30.rk.ct"] = fmt(d944["rank_ct_bytes"])
    reg["sub30.rk.sum"] = fmt(d944["rank_total_bytes"])
    reg["sub30.e1"] = fmt(d944["e1_only_spreadness_bits"])
    mrd = sub["mrd_e2_exhaustive"]
    reg["sub30.nz"] = fmt(mrd["nonzero_codewords"])
    reg["sub30.rk6"] = fmt(mrd["rank_histogram"]["6"])
    reg["sub30.rk7"] = fmt(mrd["rank_histogram"]["7"])
    amgm = sub["v7_am_gm_floor"]
    reg["v7.amgm"] = fmt(amgm["am_gm_floor_bytes"])
    reg["v7.amgm.sav"] = fmt(amgm["savings_vs_8x21"])
    reg["v7.amgm.dual"] = fmt(amgm["dual_with_lwr_v6_lowpk_19888B"])
    bar = sub["q128_conditional_barrier"]
    reg["sub30.sym50"] = fmt(bar["lwr912_50sym_bytes"])
    reg["sub30.rem"] = fmt(bar["remaining_rank_budget_sub30kb"])
    reg["sub30.cap"] = fmt(bar["lwr912_50sym_bytes"] + bar["remaining_rank_budget_sub30kb"] + 1)
    reg["sub30.maxd"] = fmt(bar["barrier_max_D"])
    reg["sub30.d35"] = fmt(bar["min_wire_D_ge_35"])
    cr = sub["candid_prop7_mm_cryptanalysis"]
    reg["sub30.dir.c"] = fmt(cr["hyp2_direct_rank8"]["prop7_and_maxminors"]["C_2.3715"], 2)
    reg["sub30.dir.q"] = fmt(cr["hyp2_direct_rank8"]["prop7_and_maxminors"]["Q_2.3715"], 2)
    reg["sub30.hxi.c"] = fmt(cr["hyp2_expanded_H_xiH_rank4"]["prop7_and_maxminors"]["C_2.3715"], 2)
    reg["sub30.hxi.q"] = fmt(cr["hyp2_expanded_H_xiH_rank4"]["prop7_and_maxminors"]["Q_2.3715"], 2)
    reg["sub30.hxi.c20"] = fmt(cr["hyp2_expanded_H_xiH_rank4"]["prop7_and_maxminors"]["C_2.0"], 2)
    reg["sub30.hxi.q20"] = fmt(cr["hyp2_expanded_H_xiH_rank4"]["prop7_and_maxminors"]["Q_2.0"], 2)
    for name, tag in (("Bal", "bal"), ("CompactPK", "cpk")):
        d2, lb = RANK[name][5], RANK[name][7]
        reg[f"rk.{tag}.lb"], reg[f"rk.{tag}.out2"] = fmt(lb), fmt(2 * d2)
    reg["rk.cpk.kdim"] = fmt(RANK["CompactPK"][7] - 2 * RANK["CompactPK"][5])

    h21 = f["h21"]
    probe, audit = h21["theorist_20key_probe"], h21["redteam_independent_audit"]
    reg["h21.spec.med"] = fmt(probe["kappa_S_svd_upper_bound"]["median"], 5)
    reg["h21.spec.min"] = fmt(probe["kappa_S_svd_upper_bound"]["min"], 5)
    reg["h21.heur.med"] = fmt(probe["kappa_S_feasible_lo"]["median"], 5)
    reg["h21.heur.max"] = fmt(probe["kappa_S_feasible_lo"]["max"], 5)
    reg["h21.ind.med"] = fmt(audit["independent_5key_128restart_kappa_S_lo_median"], 5)
    reg["h21.ind.spec"] = fmt(audit["independent_spectral_upper_bound_median"], 5)
    reg["h21.gain"] = "0.0"
    core = p5["phase5_core_microbenchmarks"]
    reg["gab.151.ms"] = fmt(core["gabidulin_bitsliced_m151_n150_t74_decode_ct_ms"], 2)
    reg["gab.173.ms"] = fmt(core["gabidulin_bitsliced_m173_n168_t83_decode_ct_ms"], 2)
    core7 = b7["track_7e_core_microbenchmarks"]
    reg["gab.173.v7.ms"] = fmt(core7["inkpool_v5_rs_gab173_n168_t83_decode_ct_ms"], 2)
    reg["gab.173.v7.nostd"] = fmt(core7["h4_4_noise_xx_rs_gab173_n168_t83_decode_ct_ms"], 2)

    # ---- privacy primitives & Commit-First Blind Issuance & Rain 7E
    h34, h31, priv = f["h34"], f["h31"], f["priv"]
    wire = h34["wire_invariants"]
    reg["lrs.sig"], reg["lrs.sigf"] = fmt(wire["sig_bytes_compact_tau7"]), fmt(wire["sig_bytes_fast_tau11"])
    reg["lrs.wit"] = fmt(wire["explicit_wit_bits"])
    reg["lrs.pairs"] = fmt(4 * math.comb(32, 2))
    reg["lrs.leaves"] = fmt(3 * 2**17 + 4 * 2**16)
    reg["lrs.corr"], reg["lrs.seeds"] = fmt(6 * 274), fmt(104 * 16)
    reg["lrs.stage1"] = down(wire["stage1_union_bits_compact_tau7"], 2)
    reg["lrs.merkle"] = fmt(h34["scaling_benchmarks_python"][-1]["phase5_merkle_lrs_bytes"])
    hvzk = h34["redteam_audit"]["hvzk_and_deanonymization"]
    reg["lrs.a3.t"], reg["lrs.a3.p"] = fmt(hvzk["a3_mask_welch_t"], 3), fmt(hvzk["a3_mask_welch_p"], 4)
    reg["lrs.e.p"], reg["lrs.tagpk.p"] = fmt(hvzk["e_wire_welch_p"], 4), fmt(hvzk["tag_to_pk_pearson_p"], 4)
    reg["lrs.a3.holm"] = fmt(min(1.0, 3 * hvzk["a3_mask_welch_p"]), 4)
    sec = h34["security_summary"]["lrs_pk_53B_n264_m424"]
    reg["lrs.pk.c"], reg["lrs.pk.q"] = fmt(sec["ultra_hybrid_xl_w2_bits"], 2), fmt(sec["quantum_grover_hybrid_xl_pk_bits"], 2)
    reg["lrs.prg.c"], reg["lrs.prg.q"] = fmt(sec["quad_prg_264_to_680_hyb_xl_bits"], 2), fmt(sec["quantum_grover_hybrid_xl_quad_prg_bits"], 2)
    lrs_rows = {e["ring_size"]: e for k, e in priv.items() if k.startswith("InkPool-LRS-Tensor-128 (")}
    reg["lrs.coll.c"] = fmt(lrs_rows[8]["security_bits"]["diffcoll_malicious_pk_double_spend_bits"])
    reg["lrs.coll.bht"] = fmt(424 / 3, 2)
    reg["lrs.coll.cns"] = fmt(2 * 424 / 5, 2)
    # Exact OP7 Grover diff-lin collision: 263 + 161 = 424, iter = pi/4 * 2^(161/2)
    iters_log2 = math.log2(math.pi / 4) + 161 / 2
    g_iter_log2 = math.log2((264 * 263 / 2) * 424 + 264 * 424 * 132)
    d_iter_log2 = 14.0
    reg["lrs.coll.iter"] = fmt(iters_log2, 2)
    reg["lrs.coll.unb"] = fmt(iters_log2 + g_iter_log2, 2)
    reg["lrs.coll.64"] = fmt(2 * iters_log2 + d_iter_log2 - 64.0 + g_iter_log2, 2)
    reg["lrs.coll.40"] = fmt(2 * iters_log2 + d_iter_log2 - 40.0 + g_iter_log2, 2)
    # Phase 8 / OP7 concrete (q_H, q_S, q_U) bounds & m_pk=520 option
    for tag, qh_v, qs_v, qu_v in (("64", 2.0**64, 2.0**30, 2.0**20), ("80", 2.0**80, 2.0**40, 2.0**20)):
        ezk = (qh_v * 2**-256 + qs_v**2 * 2**-257 + qs_v**2 * 2**-129 + qh_v * 2**-128
               + qs_v * (2 * qh_v + qs_v) * 2**-256 + qs_v * math.exp(-(2**32) / (2**24.7)))
        l_g = 3 * (1 << 17) + 4 * (1 << 16)
        i_fr = int(qu_v) + 1
        eext = (qh_v * (math.comb(7, 2) + 7 + qs_v * l_g) * 2**-256
                + (qh_v + i_fr) * 2**-128
                + (4 * (qh_v + qs_v + i_fr) ** 2 + 3 * (qh_v + (qs_v + i_fr) * l_g) ** 2) * 2**-257
                + (6 * qh_v + (4 + l_g) * i_fr) * 2**-256)
        reg[f"lrs.zk{tag}"] = fmt(-math.log2(ezk), 2)
        reg[f"lrs.ext{tag}"] = fmt(-math.log2(eext), 2)
    reg["lrs.m520.iter"] = fmt(math.log2(math.pi / 4) + (520 - 263) / 2, 2)
    reg["lrs.m520.bht"] = fmt(520 / 3, 2)
    reg["lrs.m520.cns"] = fmt(2 * 520 / 5, 2)
    signs = [e["rust_ct_latency_ms"]["sign_mean_ms"] / 1000 for e in lrs_rows.values()]
    verifies = [e["rust_ct_latency_ms"]["verify_mean_ms"] / 1000 for e in lrs_rows.values()]
    reg["lrs.sign.min"], reg["lrs.sign.max"] = fmt(min(signs), 2), fmt(max(signs), 2)
    reg["lrs.verify.min"], reg["lrs.verify.max"] = fmt(min(verifies), 2), fmt(max(verifies), 2)
    big = lrs_rows[1 << 20]["rust_ct_latency_ms"]
    reg["lrs.contract"], reg["lrs.prepare"] = fmt(big["verifier_tensor_contraction_ms"], 1), fmt(big["ring_prepare_tensor_mean_ms"], 1)
    lrsf = entry(priv, "InkPool-LRS-Tensor-128f")["rust_ct_latency_ms"]
    reg["lrsf.sign"], reg["lrsf.verify"] = fmt(lrsf["sign_mean_ms"], 1), fmt(lrsf["verify_mean_ms"], 1)

    rain = h34["security_summary"]["rain_primitives_5m_xsl_audit"]
    reg["rain.r2"] = fmt(rain["trap_rain128_r2_5m_bits"], 2)
    reg["rain.r3"] = fmt(load("phase6_h3_1_blind_2pc.json")["live_verification_suites"]["multi_tweak_rain128_cryptanalysis"]["single_call_5m_xsl_bits"], 2)
    o4 = t7e["obligation_4_rain_family"]
    mac = o4["4a_live_toy_rain_multiscope_macaulay"]
    reg["rain.toy.q1"] = fmt(mac["Q=1"]["fill_ratio_D2"], 4)
    reg["rain.toy.q2"] = fmt(mac["Q=2"]["fill_ratio_D2"], 4)
    reg["rain.toy.q3"] = fmt(mac["Q=3"]["fill_ratio_D2"], 4)
    m4_eq = o4["4a_verify_5m_quadratic_equations"]["GF(2^4)"]
    reg["rain.m4.rank"] = fmt(m4_eq["explicit_gf2_rank"])
    reg["rain.m4.null"] = fmt(m4_eq["max_theoretical_deg2_nullity"])
    trails = o4["4b_differential_and_linear_trails"]
    reg["rain.dm.dp"] = fmt(-trails["Rain256DM"]["single_trail_edp_log2"])
    reg["rain.dm.lin"] = fmt(-trails["Rain256DM"]["single_trail_linear_bias_log2"])
    reg["rain.j256.dp"] = fmt(-trails["RainJive256"]["single_trail_edp_log2"])
    reg["rain.j1024.dp"] = fmt(-trails["RainJive1024"]["single_trail_edp_log2"])
    reg["rain.desct.rank"] = fmt(o4["4c_invariant_subspace_slide_desct"]["Rain128_DescT_128x64_ranks"][0])
    rj = o4["4d_jive_collision_preimage_rebound"]["RainJive1024"]
    reg["rain.jive.cns"] = fmt(rj["collision_quantum_cns_no_qram_bits"], 2)
    reg["rain.jive.bht"] = fmt(rj["collision_quantum_bht_qram_bits"], 2)

    zg = h31["profiles"]["InkPool-Blind-2PC-ZeroGrind-128"]
    met = zg["online_2pc_metrics"]
    reg["zg.leaves"] = fmt(zg["parameters"]["total_leaves"])
    reg["zg.sig"] = fmt(zg["sizes_bytes"]["signature_bytes"])
    reg["zg.rounds"], reg["zg.online"] = fmt(met["wire_rounds"]), fmt(met["total_bidirectional_wire_bytes"])
    reg["zg.online.mb"] = fmt(met["total_bidirectional_wire_bytes"] / 1e6, 2)
    reg["zg.tuples"], reg["zg.sbox"] = fmt(met["beaver_triples"]), fmt(met["nyberg_inversions"])
    reg["zg.frob"] = fmt(10 * met["nyberg_inversions"])
    reg["zg.issue"] = fmt(zg["python_runtime_ms"]["blind_2pc_issue_ms"] / 1000, 1)
    reg["zg.verify"] = fmt(zg["python_runtime_ms"]["standard_verify_ms"] / 1000, 1)
    base = h31["baseline_comparison"]
    reg["zg.compression"] = fmt(base["zerogrind_128_compression_x"], 2)
    reg["blind5.sig"] = fmt(base["phase5_blind_sign_bytes"])
    reg["blind5.traffic"] = fmt(entry(priv, "InkPool-Blind-Sign-128")["sizes_bytes"]["online_roundtrip_req_plus_resp_bytes"])

    # ZeroGrind-CF-128 & preprocessing
    cf_m = bl7["live_zerogrind_cf_128"]["online_2pc_metrics"]
    cf_d = bl7["protocol_deltas_vs_zerogrind_128"]
    cf_man = bl7["offline_prep_manifests"]["ZeroGrind-CF-128"]
    reg["zgcf.rounds"] = fmt(cf_m["wire_rounds"])
    reg["zgcf.premac"] = fmt(cf_m["wire_rounds"] - 7)
    reg["zgcf.lockrd"] = fmt(cf_m["wire_rounds"] - 6)
    reg["zgcf.macstart"] = fmt(cf_m["wire_rounds"] - 5)
    reg["zgcf.macend"] = fmt(cf_m["wire_rounds"] - 2)
    reg["zgcf.last"] = fmt(cf_m["wire_rounds"] - 1)
    reg["zgcf.online"] = fmt(cf_m["total_bidirectional_wire_bytes"])
    reg["zgcf.online.mb"] = fmt(cf_m["total_bidirectional_wire_bytes"] / 1e6, 2)
    reg["zgcf.delta"] = fmt(cf_d["delta_total_online_bytes"])
    reg["zgcf.lockbytes"] = fmt(3 * cf_man["out_n_lanes"] * 16)
    cf_t7a = t7a["prep_cost_models"]["InkPool-Blind-2PC-ZeroGrind-128"]["manifest_breakdown"]
    reg["zgcf.authbits"] = fmt(cf_t7a["total_auth_bits_for_svole"])
    reg["zgcf.lockbits"] = fmt((cf_man["out_n_lanes"] * cf_man["dv_svole_lock_keys"] + 1) * 128)
    pr_zg = t7a["prep_cost_models"]["InkPool-Blind-2PC-ZeroGrind-128"]["preprocessing_regimes"]
    pr_oo = t7a["prep_cost_models"]["InkPool-Blind-2PC-OnlineOpt-128"]["preprocessing_regimes"]
    reg["prep.mascot.bpt"] = fmt(pr_zg["Ferret_sVOLE_SilentMASCOT_0Ring"]["bytes_per_gf128_triple"], 0)
    reg["prep.ferret.gb"] = reg["prep.zg.ferret"] = fmt(pr_zg["Ferret_sVOLE_SilentMASCOT_0Ring"]["total_GB"], 2)
    reg["prep.zg.ssot"] = fmt(pr_zg["SoftSpokenOT_v8_MASCOT_0LPN_0Ring"]["total_GB"], 2)
    reg["prep.rlpn.mb"] = reg["prep.zg.ring"] = fmt(pr_zg["RingLPN_PCG_OLE_Reference_NonCharter"]["total_MB"], 2)
    reg["prep.oo.ferret"] = fmt(pr_oo["Ferret_sVOLE_SilentMASCOT_0Ring"]["total_GB"], 2)
    op1_cf = op1["s4_audit_regressions"]
    reg["p8.inu.bytes"] = fmt(8192)
    assert source_has("phase6_frontier/h3_1_blind_2pc/blind_2pc_cf_proto.py", r"8192")
    reg["prep.mascot.tau3"] = fmt(op1_cf["mascot_sensitivity_and_matrix_compat"]["single_correction_tau3_GB"], 2)
    reg["prep.mascot.tau4"] = fmt(op1_cf["mascot_sensitivity_and_matrix_compat"]["single_correction_tau4_GB"], 2)
    h1_m = p8["track_p8_op1_blind_cf_h1_h2"]["zerogrind_cf_h1"]
    h1_c = op1["zerogrind_cf_h1"]["circuit_and_prep_metrics"]
    h1_l = op1["zerogrind_cf_h1"]["live_2pc_and_parity"]
    reg["h1.leaves"] = fmt(h1_m["total_leaves"])
    reg["h1.topen"] = fmt(h1_m["t_open"])
    reg["h1.sig"] = fmt(h1_m["sig_bytes"])
    reg["h1.sig.delta"] = fmt(h1_m["sig_bytes"] - zg["sizes_bytes"]["signature_bytes"])
    reg["h1.drop"] = fmt(h1_m["triple_reduction_factor"], 2)
    reg["h1.triples"] = fmt(h1_m["total_gf128_mul_triples"])
    reg["h1.frob"] = fmt(h1_c["n_frob_tuples"])
    reg["h1.beaver"] = fmt(h1_c["n_ordinary_beaver"])
    reg["h1.rounds"] = fmt(h1_m["online_wire_rounds"])
    reg["h1.online.b"] = fmt(h1_m["online_total_bytes"])
    reg["h1.online.mb"] = fmt(h1_m["online_total_MB"], 2)
    reg["h1.offline.gb"] = fmt(h1_m["offline_ferret_mascot_GB"], 2)
    reg["h1.off.t4"] = fmt(h1_m["offline_single_corr_tau4_GB"], 2)
    reg["h1.off.t3"] = fmt(h1_m["offline_single_corr_tau3_GB"], 2)
    reg["h1.wall.s"] = fmt(h1_l["live_wall_sec"], 2)
    h2_m = p8["track_p8_op1_blind_cf_h1_h2"]["zerogrind_cf_h2_rank837"]
    h2_t = h2_m["tensor_exhaustive_verification"]
    h2_s = h2_m["h2_standalone_zerogrind_cf_128"]
    h2_co = h2_m["h1_plus_h2_composed"]
    reg["h2.subrank"] = fmt(h2_t["subfield_rank_exact"])
    reg["h2.rank"] = fmt(h2_t["bilinear_rank_exact"])
    reg["h2.rankH"] = fmt(h2_t["rank_H"])
    reg["h2.gf256"] = fmt(h2_t["gf256_pairs_tested"])
    reg["h2.gf128b"] = fmt(h2_t["gf128_basis_pairs_tested"])
    reg["h2.stand.gb"] = fmt(h2_s["h2_total_GB"], 2)
    reg["h2.stand.drop"] = fmt(h2_s["drop_vs_own_conservative_baseline"], 2)
    reg["h2.comp.gb"] = fmt(h2_co["h2_total_GB"], 3)
    reg["h2.comp.mb"] = fmt(h2_co["h2_total_MB"], 2)
    reg["h2.comp.exact"] = fmt(h2_co["drop_vs_cf128_192gb_baseline"], 2)
    reg["h2.comp.drop"] = fmt(h2_co["drop_vs_cf128_192gb_rounded"])

    reg["vrf.singular"] = fmt(1 - math.prod(1 - 2.0**-j for j in range(1, 200)), 3)
    reg["vrf.den"] = reg["vrf.cols"] = fmt(1024)
    a3 = p5["phase5_redteam_and_referee_audit_ledger"]["live_zd_p5c_lrs_a3_singular_hotfix"]
    reg["vrf.scopes"], reg["vrf.singular.scopes"] = fmt(a3["legacy_scopes_queried"]), fmt(a3["legacy_singular_scopes"])

    # ---- handshake, Lean (Phase 7 37/124), evaluation
    nx = f["nx"]
    for k, prof in (("low", "LowPK"), ("bal", "Balanced")):
        w = nx["noise_xx_handshakes"][prof]["wire_bytes_empty_payload"]
        reg[f"hs.{k}.f1"], reg[f"hs.{k}.f2"], reg[f"hs.{k}.f3"] = fmt(w["flight1_e_bytes"]), fmt(w["flight2_e_ee_s_es_bytes"]), fmt(w["flight3_s_se_bytes"])
        reg[f"hs.{k}.total"] = fmt(w["total_handshake_bytes"])
    low = nx["noise_xx_handshakes"]["LowPK"]["wire_bytes_empty_payload"]
    reg["hs.low.kem"], reg["hs.sig"] = fmt(low["kem_wire_bytes"]), fmt(low["sig_wire_bytes"])
    reg["hs.overhead"] = fmt(low["total_handshake_bytes"] - low["kem_wire_bytes"] - low["sig_wire_bytes"])
    reg["ct.asm"] = fmt(b7["release_asm_div_idiv_gate"]["lib_asm_line_count"])
    lean_dir = REPO / "phase6_frontier" / "h4_4_lean4" / "InkPoolProofs"
    thms8 = lean8["theorem_axiom_audit"]
    names8 = [t["theorem"].rsplit(".", 1)[-1] for t in thms8]
    instances8 = [n for n in names8 if n.startswith("inst")]
    zeroax8 = [t for t in thms8 if not t["axioms"]]
    assert len(names8) == l8["audited_theorems"] == 160 and len(instances8) == 2
    reg["lean.audited"] = fmt(l8["audited_theorems"])
    reg["lean.thm"] = fmt(l8["audited_theorems"] - len(instances8))
    reg["lean.core"] = fmt(l8["core_non_bridge_theorems"])
    reg["lean.bridge"] = fmt(l8["bridge_theorems"])
    reg["lean.zeroax"] = fmt(len(zeroax8))
    reg["lean.stdax"] = fmt(l8["audited_theorems"] - len(zeroax8))
    reg["lean.files"] = fmt(lean8["source_inventory"]["lean_module_count"])
    reg["lean.lines"] = fmt(lean8["source_inventory"]["total_lines"])
    reg["lean.bytes"] = fmt(lean8["source_inventory"]["total_bytes"])
    reg["lean.cached"] = fmt(lean8["timings_sec"]["cached_lake_build_recheck_sec"], 3)
    reg["lean.printax"] = fmt(lean8["timings_sec"]["print_axioms_160_theorems_sec"], 3)
    reg["lean.maxsum"] = fmt(lean8["verified_pillars"]["pillar_4_implementation_bridges"]["bridge_3_lwr_signed_i32_i64_machine_refinement"]["prefix_acc_max_abs"])
    reg["lean.theorems"] = fmt(sum(len(re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)*theorem\s", p.read_text(encoding="utf-8"), re.M)) for p in lean_dir.rglob("*.lean")))

    summ = f["summ"]
    crates = summ["safe_rust_and_dudect_across_6_crates"]
    xl_pass, _ = crates["grand_total_cross_language_vector_checks"].split("/")
    hs_pass, _ = crates["grand_total_rust_handshake_integration_tests"].split("/")
    p7_xl = 12  # 5 streaming + 1 MR4-v7 + 1 Rank-v7 + 3 Dual-v7 + 2 toy streams in track_7d_toy_and_salt16_checks
    reg["xl.total"], reg["hs.itests"] = xl_pass, hs_pass
    reg["xl.p7"] = fmt(p7_xl)
    reg["xl.p7total"] = fmt(int(xl_pass) + p7_xl)
    reg["xl.p7grand"] = fmt(int(xl_pass) + int(hs_pass) + p7_xl)
    reg["p7.ram"] = fmt(b7["platform_metadata"]["total_physical_ram_gib"], 2)
    dd7 = b7["dudect_constant_time_audit"]
    dd8 = p8_st["security_hardening_gates"]["dudect"]
    p8_meas = sum(t["total_measurements"] for t in dd8["targets"])
    reg["ct.total"] = fmt(crates["inkpool_dudect_timed_executions"])
    reg["ct.p7.meas"] = fmt(dd7["total_timed_executions"])
    reg["ct.p7.per"] = fmt(dd7["targets"][0]["total_measurements"])
    reg["ct.p7.max"] = fmt(dd7["max_observed_abs_t"], 4)
    reg["ct.p8.meas"] = fmt(p8_meas)
    reg["ct.p8.max"] = fmt(dd8["max_observed_abs_t"], 4)
    reg["ct.p8.rej"] = fmt(dd8["targets"][0]["welch_abs_t"], 4)
    reg["ct.p8.lwr"] = fmt(dd8["targets"][1]["welch_abs_t"], 4)
    reg["ct.p8.gab"] = fmt(dd8["targets"][2]["welch_abs_t"], 4)
    reg["ct.p8.192"] = fmt(dd8["targets"][3]["welch_abs_t"], 4)
    reg["ct.grand8"] = fmt(crates["inkpool_dudect_timed_executions"] + dd7["total_timed_executions"] + p8_meas)
    reg["fig.sig.pts"] = fmt(len(figdata["sig_pareto"]["points"]))
    reg["fig.dudect.rows"] = fmt(len(figdata["dudect"]["rows"]))
    reg["ct.max.rec"] = fmt(crates["global_recorded_cropped_max_abs_t"], 2)
    reg["ct.max.second"] = fmt(crates["global_including_nowrite_max_abs_t"], 2)
    reg["ct.perclass"] = fmt(5000 / 2)
    red = summ["redteam_and_falsification_ledger"]
    reg["rev.total"], reg["rev.elim"] = fmt(red["grand_total_phases_1_to_6_audited"]), fmt(red["grand_total_eliminated_or_patched"])
    reg["rev.deferred"], reg["rev.surv"] = fmt(red["grand_total_deferred_or_unverified"]), fmt(red["grand_total_survivor_rows"])
    reg["p7.kg.total"] = fmt(len(p7["track_7e_cryptanalysis_and_hardened_profiles"]["kill_gates"]))

    for key, (printed, _) in DECLARED.items():
        reg[key] = printed
    for key, (printed, rel, pattern) in SOURCE.items():
        if not source_has(rel, pattern):
            raise AssertionError(f"source constant {key} = {printed} not found in {rel}")
        reg[key] = printed
    return reg


# ------------------------------------------------------------------------- tier 2: table rows
def _depth_label(depths: tuple[int, ...]) -> str:
    if len(set(depths)) == 1:
        return f"{depths[0]}^{{{len(depths)}}}"
    hi, lo = max(depths), min(depths)
    assert depths == (hi,) + (lo,) * (len(depths) - 1)
    return f"{hi},{lo}^{{{len(depths) - 1}}}"


@cache
def tables() -> dict[str, list[list[str]]]:
    f = facts()
    p5, p7, p8, b7, sig, kemm, reg = f["p5"], f["p7"], f["p8"], f["b7"], f["sig"], f["kemm"], registry()
    sigm, priv, nx, t7a, t7e = f["sigm"], f["priv"], f["nx"], f["t7a"], f["t7e"]
    out: dict[str, list[list[str]]] = {}

    lrs20 = next(e for k, e in priv.items() if k.startswith("InkPool-LRS-Tensor-128 (") and e["ring_size"] == 1 << 20)
    d7low = b7["track_7e_hardened_kems"]["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["parity"]
    d7q = b7["track_7e_hardened_kems"]["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["parity"]
    sub912 = p8["track_p8_exploratory_sub30kb_dual_kem"]["duals"]["LWR-912"]
    lrs_pk = f["h34"]["redteam_audit"]["wire_and_soundness"]["pk_bytes"]
    hs = nx["noise_xx_handshakes"]["LowPK"]
    s7_21 = b7["track_7d_signatures"]["InkPool-v7-MQ2-6x21-2056"]
    sp8 = p8["track_p8_streaming_and_hardening"]["signature_profiles"]
    p8_192 = sp8["InkPool-v8-MQ2-192var"]
    mr4_7 = b7["track_7e_mr4_v7_cat1"]

    out["tab:glance"] = [
        ["Signature, fast", "MQ2-Turbo", f"PK {sig['mq2']['sizes_bytes']['public_key_bytes']}, sig. {reg['mq2.sig']}", f"sign {reg['mq2.sign']} ms", "\\stproved"],
        ["Signature, streaming", "v7-MQ2-6x21", f"PK {s7_21['pk_bytes']}, sig. {reg['v7.6x21.sig']}", f"sign {reg['p8.6x21.sign.s']} s (<200 KiB)", "\\stproved, \\stlean"],
        ["Signature, 192-var", "v8-MQ2-192var", f"PK {p8_192['pk_bytes']}, sig. {reg['p8.192.sig']}", f"sign {reg['p8.192.sign.s']} s (<200 KiB)", "\\stproved, \\stlean"],
        ["Signature, MinRank", "MR4-v7-Cat1", f"PK {reg['mr4v7.pk']}, sig. {reg['mr4v7.sig']}", f"sign {reg['mr4v7.sign']} ms", "\\stproved"],
        ["KEM, Cat-1 hardened", "v8-Dual-Cat1-LowPK", f"PK {fmt(d7low['pk_bytes'])}, CT {fmt(d7low['ct_bytes'])}", f"decaps {reg['v7.dcat1.low.dec']} ms (+{reg['v8.rej.pct']}\\%)", "\\stlean, \\stproved"],
        ["KEM, Q128 hardened", "v8-Dual-Q128-Bal", f"PK {fmt(d7q['pk_bytes'])}, CT {fmt(d7q['ct_bytes'])}", f"decaps {reg['v7.dq128.bal.dec']} ms (+{reg['v8.rej.pct']}\\%)", "\\stlean, \\stproved"],
        ["KEM, sub-30kB expl.", "v8-Dual-Sub30KB-912", f"PK {fmt(sub912['dual_pk_bytes'])}, CT {fmt(sub912['dual_ct_bytes'])}", "Python prototype", "\\stheur, \\stopen"],
        ["Ring signature", "LRS-Tensor", f"PK {lrs_pk}, sig. {reg['lrs.sig']} (R\\le 2^{{20}})", f"sign {fmt(lrs20['rust_ct_latency_ms']['sign_mean_ms'] / 1000, 2)} s at R=2^{{20}}", "\\stproved, \\stheur"],
        ["Blind issuance", "ZeroGrind-CF-H1+H2", f"sig. {reg['h1.sig']}, {reg['h1.online.mb']} MB", f"{reg['h1.rounds']} rds, {reg['h2.comp.gb']} GB offline", "\\stproved, \\stopen"],
        ["VRF", "Colloid-VRF-v2", f"PK 292, proof {reg['vrf.proof']}", "not measured", "\\stheur"],
        ["Handshake", "with v6-LowPK KEM", f"{reg['hs.low.total']} on the wire", f"{fmt(hs['latency']['end_to_end_cpu']['mean_ms'], 2)} ms CPU", "\\stheur"],
    ]

    out["tab:sig-params"] = []
    for k in ("fb", "tc", "tt", "mq2", "mq16", "mr4"):
        e = sig[k]
        s = e["sizes_bytes"]
        out["tab:sig-params"].append([
            SIG_LABEL[k], ENGINE[e["engine"]], RELATION[e["witness_mode"]], str(s["tau"]), str(s["k_depths"][0]), str(s["t_open"]),
            str(s["w_grind"]), str(s["public_key_bytes"]), fmt(s["signature_bytes"]), fmt(f["floor_of"](e)), sci(f["search_cost"](k)),
        ])

    # tab:sig-optimum: exact order from 03_signatures.tex backed by track_7d_dp_results
    dp_u = f["dp_unif"]
    opt_spec = [
        ((21,) * 6, "unmerged", "v7-6x21 (L\\le 2^{24} opt.)"),
        ((20,) * 6, "unmerged", "v7-6x20"),
        ((19,) * 7, "unmerged", "v7-7x19 (L\\le 2^{22} opt.)"),
        ((18,) * 7, "unmerged", f"v7-7x18 (-{fmt(100 * (sig['fb']['sizes_bytes']['total_leaves'] - dp_u[(18,) * 7]['leaves']) / sig['fb']['sizes_bytes']['total_leaves'], 1)}\\% leaves)"),
        ((19,) * 6, "merged", "v7-Merged67-6x19"),
        ((19,) * 6, "unmerged", "FloorBreaker"),
        ((17,) * 7, "unmerged", "Lean 4 L\\le 2^{20} opt."),
        ((18,) + (17,) * 6, "unmerged", "two-depth tie at 2^{20}"),
        ((17,) * 8, "unmerged", "8-rep perfect tree"),
        ((16,) * 8, "unmerged", ""),
        ((15,) * 8, "unmerged", ""),
        ((16,) * 7, "unmerged", ""),
        ((18,) * 8, "unmerged", ""),
    ]
    dp_mix = {tuple(r["k_depths"]): r for r in f["t7dp"]["mixed_rows"]}
    out["tab:sig-optimum"] = []
    for d, eng, rem in opt_spec:
        raw_row = dp_u[d] if d in dp_u else dp_mix[d]
        sub = raw_row["unmerged"] if eng == "unmerged" else raw_row["merged67"]
        bits = 136 if (len(d) == 8 and d[0] == 18) else 128
        out["tab:sig-optimum"].append([
            _depth_label(d), eng, fmt(raw_row["leaves"]), str(sub["w_grind"]), str(sub["min_t_open"]),
            fmt(sub["expected_trials"] / 1e6, 2), str(bits), fmt(sub["sig_bytes_w21"]), rem,
        ])

    # tab:sig-v7 (Phase 8 streaming acceleration + Phase 8 profiles)
    out["tab:sig-v7"] = []
    for label, pname in SIG7_PROFILES:
        e7 = b7["track_7d_signatures"][pname]
        e8 = sp8[pname]
        rss = e7["external_peak_rss_os"]
        out["tab:sig-v7"].append([
            label, f"{e7['tau']}\\times {e7['k_depths'][0]}", str(e7["t_open"]), str(e7["w_grind"]), fmt(e8["sig_bytes"]),
            f"{fmt(e8['after_sign_ms'] / 1000, 2)} / {fmt(e8['after_verify_ms'] / 1000, 2)}",
            f"{fmt(e8['vs_phase7_before']['total_speedup_x'], 2)}\\times",
            f"{fmt(e8['sign_delta_kib'])} / {fmt(e8['verify_delta_kib'])}",
            f"{fmt(rss['prior_unstreamed_signer_est_mib'], 1)} / {fmt(rss['prior_unstreamed_verifier_est_mib'], 1)}",
        ])
    p8_meta = (
        ("v8-MQ2-7x19-T98", "InkPool-v8-MQ2-7x19-T98", 7, 19, 98, 2, 241.5, 196.0),
        ("v8-MQ2-6x21-T101", "InkPool-v8-MQ2-6x21-T101", 6, 21, 101, 8, 828.0, 672.0),
        ("v8-MQ2-192var", "InkPool-v8-MQ2-192var", 6, 21, 101, 8, 828.0, 672.0),
    )
    for label, pname, tau_v, k_v, top_v, wg_v, u_s, u_v in p8_meta:
        e8 = sp8[pname]
        out["tab:sig-v7"].append([
            label, f"{tau_v}\\times {k_v}", str(top_v), str(wg_v), fmt(e8["sig_bytes"]),
            f"{fmt(e8['after_sign_ms'] / 1000, 2)} / {fmt(e8['after_verify_ms'] / 1000, 2)}",
            "---", f"{fmt(e8['sign_delta_kib'])} / {fmt(e8['verify_delta_kib'])}", f"{fmt(u_s, 1)} / {fmt(u_v, 1)}",
        ])
    mp = mr4_7["params"]
    ma = mr4_7["rust_audit"]
    out["tab:sig-v7"].append([
        "MR4-v7-Cat1-Turbo", f"{mp['tau']}\\times {mp['k_depths'][0]}", str(mp["t_open"]), str(mp["w_grind"]), fmt(mp["sig_bytes"]),
        f"{fmt(ma['sign']['mean_us'] / 1e6, 3)} / {fmt(ma['verify']['mean_us'] / 1e6, 3)}", "---", "---", "---",
    ])

    # tab:witness-q
    wq = t7e["obligation_1_and_2a_and_3"]["witness_quantum_and_dinur"]
    aes = wq["aes128_cat1_ref"]
    f2q = wq["f2_mq_168"]["fhk17_grover_xl"]
    f16q = wq["f16_mq_52"]["fhk_grover_xl"]
    mr25q = wq["f4_minrank_25x25_r3"]["quantum_maxdepth"]
    mr27q = mr4_7["independent_estimator"]["quantum_maxdepth"]
    out["tab:witness-q"] = [
        ["AES-128 Cat-1 ref.", "128.00", fmt(aes["unbounded"]["gate_cost_log2"], 2), fmt(aes["MAXDEPTH_2^96"]["gate_cost_log2"], 2), fmt(aes["MAXDEPTH_2^64"]["gate_cost_log2"], 2), fmt(aes["MAXDEPTH_2^40"]["gate_cost_log2"], 2)],
        ["\\F_2-MQ (168\\times 168)", fmt(wq["f2_mq_168"]["crossbred_classical"]["best_bits"], 2), fmt(f2q["unbounded"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f2q["MAXDEPTH_2^96"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f2q["MAXDEPTH_2^64"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f2q["MAXDEPTH_2^40"]["omega_2.3715"]["gate_cost_log2"], 2)],
        ["\\F_{16}-MQ (52\\times 52)", fmt(wq["f16_mq_52"]["classical"]["wiedemann_xl"], 2), fmt(f16q["unbounded"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f16q["MAXDEPTH_2^96"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f16q["MAXDEPTH_2^64"]["omega_2.3715"]["gate_cost_log2"], 2), fmt(f16q["MAXDEPTH_2^40"]["omega_2.3715"]["gate_cost_log2"], 2)],
        ["\\F_4-MinRank (25\\times 25, r=3)", fmt(wq["f4_minrank_25x25_r3"]["classical"]["min_strassen_bits"], 2), fmt(mr25q["unbounded"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr25q["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr25q["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr25q["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)],
        ["MR4-v7 (28\\times 28, r=3)", fmt(mr4_7["independent_estimator"]["classical"]["min_strassen_bits"], 2), fmt(mr27q["unbounded"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr27q["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr27q["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2), fmt(mr27q["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"], 2)],
    ]

    lwr_sizes = {
        "LWR-v5-Bal": entry(kemm, "Aliquot-LWR-v5-Bal-128")["sizes_bytes"],
        "LWR-v5-Mid": entry(kemm, "Aliquot-LWR-v5-Mid-128")["sizes_bytes"],
        "LWR-v5-LowPK": entry(kemm, "Aliquot-LWR-v5-LowPK-128")["sizes_bytes"],
    }
    lwr_v6 = {"LWR-v6-LowPK": f["lwr6"]["Aliquot-LWR-v6-Cat1-LowPK-128"], "LWR-v6-Bal": f["lwr6"]["Aliquot-LWR-v6-Cat1-Bal-128"]}
    used = {"LWR-v5-Bal": "v5-Dual-Balanced, v7-Q128", "LWR-v5-Mid": "none (standalone)", "LWR-v5-LowPK": "v5-Dual, other three",
            "LWR-v6-LowPK": "v6/v7-Dual-Cat1-LowPK", "LWR-v6-Bal": "v6/v7-Dual-Cat1-Bal."}
    out["tab:lwr-profiles"] = []
    for name, (na, nb, payload) in LWR.items():
        if name in lwr_sizes:
            pk, ct = lwr_sizes[name]["public_key_bytes"], lwr_sizes[name]["ciphertext_bytes"]
        else:
            pk, ct = lwr_v6[name]["pk_bytes"], lwr_v6[name]["ct_bytes"]
        out["tab:lwr-profiles"].append([name, used[name], f"({na},{nb})", str(payload), fmt(pk), fmt(ct), fmt(pk + ct)])

    ls = entry(kemm, "Aliquot-LWR-v5-Bal-128")["security_bits"]
    lm = t7e["obligation_1_and_2a_and_3"]["leg1_lwr"]["sample_regimes"]["m_eq_n_944"]
    dh = lm["dual_and_hybrid"]["albrecht_dual_hybrid_typical"]
    pd = lm["dual_and_hybrid"]["plain_dual"]
    out["tab:lwr-security"] = [
        [f"Primal uSVP (\\beta={ls['primal_usvp_beta']})", fmt(ls["primal_usvp_c_bits"], 2), fmt(ls["primal_usvp_q265_bits"], 2), fmt(ls["primal_usvp_q265_bits"] - 3, 2)],
        ["Plain dual", fmt(pd["C_0292"], 2), fmt(pd["Q_0265"], 2), fmt(pd["Q_0265"] - 3, 2)],
        ["Albrecht dual hybrid (QRAM-free)", fmt(dh["C_0292"], 2), fmt(dh["Q_0265_no_qram"], 2), fmt(dh["Q_0265_no_qram"] - 3, 2)],
        ["Albrecht dual hybrid (QAE-QRAM)", fmt(dh["C_0292"], 2), fmt(dh["Q_0265_qram_table"], 2), fmt(dh["Q_0265_qram_table"] - 3, 2)],
        ["Hybrid primal (guess + Babai nearest plane)", fmt(ls["gsa_babai_hybrid_primal_mitm_c_bits"], 2),
         f"{fmt(ls['gsa_babai_hybrid_primal_q265_bits'], 2)} (0.265\\beta) / {fmt(ls['gsa_babai_hybrid_primal_q257_bits'], 2)} (0.257\\beta)", fmt(ls["gsa_babai_hybrid_primal_q265_bits"] - 3, 2)],
    ]

    kg_p7 = p7["track_7e_cryptanalysis_and_hardened_profiles"]["kill_gates"]
    rkv7_m = p7["track_7e_cryptanalysis_and_hardened_profiles"]["rank_v7_bal_lane4"]
    rank_v7_c = rkv7_m["alice_pk_C_WiedFull_bit"]
    rank_v7_q = rkv7_m["alice_pk_Q_WiedFull_bit"]
    out["tab:rank-profiles"] = []
    for row_label, pname in (
        ("Rank-Bal (superseded)", "Bal"),
        ("Rank-v7-Bal-Lane4", "v7-Bal-Lane4"),
        ("Rank-CompactPK", "CompactPK"),
        ("Rank-StdE2", "StdE2"),
    ):
        m, n, k, da, db, d2, la, lb = RANK[pname]
        t = (la * lb - 2) // 2
        err = da * db + (d2 if d2 is not None else db)
        if pname == "v7-Bal-Lane4":
            pk, ct = b7["track_7e_hardened_kems"]["Aliquot-Rank-v7-Bal-Lane4"]["parity"]["pk_bytes"], b7["track_7e_hardened_kems"]["Aliquot-Rank-v7-Bal-Lane4"]["parity"]["ct_bytes"]
            c_bits, q_bits = rank_v7_c, rank_v7_q
        elif pname == "Bal":
            e = entry(kemm, "Aliquot-Rank-v5-Bal-128")
            pk, ct = e["sizes_bytes"]["public_key_bytes"], e["sizes_bytes"]["ciphertext_bytes"]
            c_bits, q_bits = e["security_bits"]["min_classical_bits"], e["security_bits"]["min_quantum_pure_wied_bits"]
        elif pname == "CompactPK":
            e = entry(kemm, "Aliquot-Rank-v5-CompactPK-128")
            pk, ct = e["sizes_bytes"]["public_key_bytes"], e["sizes_bytes"]["ciphertext_bytes"]
            c_bits, q_bits = kg_p7["Rank_CompactPK"]["observed_independent"]["min_C_WiedFull_bit"], kg_p7["Rank_CompactPK"]["observed_independent"]["min_Q_WiedFull_bit"]
        else:
            e = entry(kemm, "Aliquot-Rank-v5-StdE2-128")
            pk, ct = e["sizes_bytes"]["public_key_bytes"], e["sizes_bytes"]["ciphertext_bytes"]
            c_bits, q_bits = kg_p7["Rank_StdE2"]["observed_independent"]["min_C_WiedFull_bit"], kg_p7["Rank_StdE2"]["observed_independent"]["min_Q_WiedFull_bit"]
        out["tab:rank-profiles"].append([
            row_label, str(m), f"({n},{k})", f"({da},{db},{d2 if d2 is not None else '--'})",
            f"({la},{lb})", f"{t}/{err}", fmt(pk), fmt(ct), fmt(c_bits, 2), fmt(q_bits, 2),
        ])

    bk7 = b7["track_7e_hardened_kems"]
    out["tab:dual-profiles"] = [
        ["v7-Dual-Q128-Bal-Hard.", "LWR-v5-Bal", "Rank-v7-Bal-Lane4", fmt(bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["parity"]["pk_bytes"]), fmt(bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["parity"]["ct_bytes"]), fmt(bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["parity"]["pk_plus_ct_bytes"]), "Q128"],
        ["v7-Dual-Cat1-LowPK-Hard.", "LWR-v6-LowPK", "Rank-v7-Bal-Lane4", fmt(bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["parity"]["pk_bytes"]), fmt(bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["parity"]["ct_bytes"]), fmt(bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["parity"]["pk_plus_ct_bytes"]), "Cat-1"],
        ["v7-Dual-Cat1-Bal-Hard.", "LWR-v6-Bal", "Rank-v7-Bal-Lane4", fmt(bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["parity"]["pk_bytes"]), fmt(bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["parity"]["ct_bytes"]), fmt(bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["parity"]["pk_plus_ct_bytes"]), "Cat-1"],
    ]
    legs5 = {"CompactPK": ("LWR-v5-LowPK", "Rank-CompactPK"), "StdE2": ("LWR-v5-LowPK", "Rank-StdE2"), "LowPK": ("LWR-v5-LowPK", "Rank-Bal"), "Balanced": ("LWR-v5-Bal", "Rank-Bal")}
    for name, (leg1, leg2) in legs5.items():
        s = entry(kemm, f"Aliquot-v5-Dual-{name}-128")["sizes_bytes"]
        out["tab:dual-profiles"].append([f"v5-Dual-{name}", leg1, leg2, fmt(s["public_key_bytes"]), fmt(s["ciphertext_bytes"]), fmt(s["pk_plus_ct_bytes"]), "Q128 (P5)"])
    for name, leg1 in (("LowPK", "LWR-v6-LowPK"), ("Balanced", "LWR-v6-Bal")):
        e = f["cat1"][f"Aliquot-v6-Dual-Cat1-{name}"]
        out["tab:dual-profiles"].append([f"v6-Dual-Cat1-{name}", leg1, "Rank-Bal", fmt(e["pk_bytes"]), fmt(e["ct_bytes"]), fmt(e["pk_plus_ct_bytes"]), "Cat-1 (P6)"])

    out["tab:rain"] = [
        ["Rain128", "tweaked expansion of seeds", "1", "128\\to 128", "blind issuance"],
        ["Rain256DM", "linking-tag PRF", "2", "256\\to 256", "ring signature"],
        ["RainJive256", "2-to-1 compression", "4", "512\\to 256", "Phase-5.1 blind signature"],
        ["RainJive1024", "4-to-1 compression", "8", "1024\\to 256", "blind issuance"],
    ]

    h31 = f["h31"]
    out["tab:blind"] = []
    for label, name, trees in (("ZeroGrind (baseline)", "ZeroGrind", "separate"), ("Turbo (exper.)", "Turbo", "shared heap"), ("OnlineOpt (exper.)", "OnlineOpt", "shared heap")):
        pr = h31["profiles"][f"InkPool-Blind-2PC-{name}-128"]
        s, met, par = pr["sizes_bytes"], pr["online_2pc_metrics"], pr["parameters"]
        out["tab:blind"].append([
            label, trees, str(par["tau"]), fmt(par["total_leaves"]), str(par["w_grind"]), fmt(s["signature_bytes"]),
            fmt(met["total_bidirectional_wire_bytes"] / 1e6, 2), fmt(met["wire_rounds"]), fmt(pr["python_runtime_ms"]["blind_2pc_issue_ms"] / 1000, 1),
        ])

    cr8 = p8["track_p8_exploratory_sub30kb_dual_kem"]["candid_prop7_mm_cryptanalysis"]
    d8, e8 = cr8["hyp2_direct_rank8"], cr8["hyp2_expanded_H_xiH_rank4"]
    out["tab:sub30kb-crypt"] = [
        ["Direct rank-8", "(113,66,32,8)",
         f"{fmt(d8['bbc20_overoptimistic']['C_Dense_w2.3715_bit'], 2)} C / {fmt(d8['bbc20_overoptimistic']['Q_Dense_w2.3715_bit'], 2)} Q",
         f"{fmt(d8['prop7_and_maxminors']['C_2.3715'], 2)} C / {fmt(d8['prop7_and_maxminors']['Q_2.3715'], 2)} Q",
         f"{fmt(d8['prop7_and_maxminors']['C_2.0'], 2)} C / {fmt(d8['prop7_and_maxminors']['Q_2.0'], 2)} Q"],
        ["Expanded [H\\mid\\xi H]", "(113,132,98,4)",
         f"{fmt(e8['bbc20_overoptimistic']['C_Dense_w2.3715_bit'], 2)} C / {fmt(e8['bbc20_overoptimistic']['Q_Dense_w2.3715_bit'], 2)} Q",
         f"{fmt(e8['prop7_and_maxminors']['C_2.3715'], 2)} C / {fmt(e8['prop7_and_maxminors']['Q_2.3715'], 2)} Q",
         f"{fmt(e8['prop7_and_maxminors']['C_2.0'], 2)} C / {fmt(e8['prop7_and_maxminors']['Q_2.0'], 2)} Q"],
    ]

    pcm = t7a["prep_cost_models"]
    zg_p = pcm["InkPool-Blind-2PC-ZeroGrind-128"]["preprocessing_regimes"]
    h1_p = f["op1"]["zerogrind_cf_h1"]["circuit_and_prep_metrics"]["prep_cost_model"]["preprocessing_regimes"]
    h2_p = p8["track_p8_op1_blind_cf_h1_h2"]["zerogrind_cf_h2_rank837"]
    oo_p = pcm["InkPool-Blind-2PC-OnlineOpt-128"]["preprocessing_regimes"]
    tb_p = pcm["InkPool-Blind-2PC-Turbo-128"]["preprocessing_regimes"]
    out["tab:prep-costs"] = [
        ["Ferret sVOLE + MASCOT", "Regular-LPN, 0 rings", f"{fmt(zg_p['Ferret_sVOLE_SilentMASCOT_0Ring']['total_GB'], 2)} GB", f"{fmt(h1_p['Ferret_sVOLE_SilentMASCOT_0Ring']['total_GB'], 2)} GB", f"{fmt(oo_p['Ferret_sVOLE_SilentMASCOT_0Ring']['total_GB'], 2)} GB", f"{fmt(tb_p['Ferret_sVOLE_SilentMASCOT_0Ring']['total_GB'], 2)} GB", str(zg_p["Ferret_sVOLE_SilentMASCOT_0Ring"]["prep_rounds"])],
        ["Rank-837 (H2) tensor COTs", "Regular-LPN, \\F_{2^8} Karat.", f"{fmt(h2_p['h2_standalone_zerogrind_cf_128']['h2_total_GB'], 2)} GB", f"{fmt(h2_p['h1_plus_h2_composed']['h2_total_GB'], 3)} GB", "---", "---", "4"],
        ["SoftSpokenOT (v=8) + MASCOT", "0-LPN, 0 rings (16 b/COT)", f"{fmt(zg_p['SoftSpokenOT_v8_MASCOT_0LPN_0Ring']['total_GB'], 2)} GB", f"{fmt(h1_p['SoftSpokenOT_v8_MASCOT_0LPN_0Ring']['total_GB'], 2)} GB", f"{fmt(oo_p['SoftSpokenOT_v8_MASCOT_0LPN_0Ring']['total_GB'], 2)} GB", f"{fmt(tb_p['SoftSpokenOT_v8_MASCOT_0LPN_0Ring']['total_GB'], 2)} GB", str(zg_p["SoftSpokenOT_v8_MASCOT_0LPN_0Ring"]["prep_rounds"])],
        ["IKNP + MASCOT", "Base-OT + RO, 0 rings", f"{fmt(zg_p['IKNP_MASCOT_0LPN_0Ring']['total_GB'], 2)} GB", f"{fmt(h1_p['IKNP_MASCOT_0LPN_0Ring']['total_GB'], 2)} GB", f"{fmt(oo_p['IKNP_MASCOT_0LPN_0Ring']['total_GB'], 2)} GB", f"{fmt(tb_p['IKNP_MASCOT_0LPN_0Ring']['total_GB'], 2)} GB", str(zg_p["IKNP_MASCOT_0LPN_0Ring"]["prep_rounds"])],
        ["Ring-LPN PCG-OLE (non-charter)", "Ring-LPN \\F_{2^{128}}[X]/(X^N-1)", f"{fmt(zg_p['RingLPN_PCG_OLE_Reference_NonCharter']['total_MB'], 2)} MB", f"{fmt(h1_p['RingLPN_PCG_OLE_Reference_NonCharter']['total_MB'], 2)} MB", f"{fmt(oo_p['RingLPN_PCG_OLE_Reference_NonCharter']['total_MB'], 2)} MB", f"{fmt(tb_p['RingLPN_PCG_OLE_Reference_NonCharter']['total_MB'], 2)} MB", str(zg_p["RingLPN_PCG_OLE_Reference_NonCharter"]["prep_rounds"])],
    ]

    out["tab:handshake-wire"] = []
    for prof in ("LowPK", "Balanced"):
        h = nx["noise_xx_handshakes"][prof]
        w, lat = h["wire_bytes_empty_payload"], h["latency"]
        out["tab:handshake-wire"].append([
            f"v6-Dual-Cat1-{prof}", fmt(w["flight1_e_bytes"]), fmt(w["flight2_e_ee_s_es_bytes"]), fmt(w["flight3_s_se_bytes"]), fmt(w["total_handshake_bytes"]),
            fmt(lat["initiator_total_cpu"]["mean_ms"], 2), fmt(lat["responder_total_cpu"]["mean_ms"], 2), fmt(lat["end_to_end_cpu"]["mean_ms"], 2),
        ])

    def sig_row(label: str, e: dict) -> list[str]:
        s, lat = e["sizes_bytes"], e["rust_ct_latency_ms"]
        sig_bytes = s["signature_bytes"] if "signature_bytes" in s else s["signature_mean_bytes_rust"]
        return [label, fmt(s["public_key_bytes"]), fmt(sig_bytes), fmt(lat["keygen_mean_ms"], 2), ms(lat["sign_mean_ms"]), ms(lat["verify_mean_ms"]), lat["correctness_trials"].split("/")[1]]

    out["tab:sig-eval"] = [sig_row(SIG_LABEL[k], sig[k]) for k in ("fb", "tc", "tt", "mq2", "mq16", "mr4")]
    mr4v7_p, mr4v7_a = mr4_7["params"], mr4_7["rust_audit"]
    out["tab:sig-eval"].append([
        "MR4-v7-Cat1-Turbo", fmt(mr4v7_p["pk_bytes"]), fmt(mr4v7_p["sig_bytes"]),
        fmt(mr4v7_a["keygen"]["mean_us"] / 1000, 2), ms(mr4v7_a["sign"]["mean_us"] / 1000),
        ms(mr4v7_a["verify"]["mean_us"] / 1000), mr4v7_a["correctness_trials"].split("/")[1],
    ])
    out["tab:sig-eval"] += [
        sig_row("Phase 4, MQ2", entry(sigm, "InkPool-v4-MQ2-VOLE-Sign-128")),
        sig_row("Phase 4, MQ2-xs", entry(sigm, "InkPool-v4-MQ2-VOLE-Sign-128xs")),
        sig_row("Phase 3, Rank-VOLE", entry(sigm, "InkPool-Rank-VOLE-Sign-128")),
        sig_row("Phase 2, Hypercube", entry(sigm, "InkPool-Hypercube-Sign-128")),
        sig_row("Phase 1, Paired", sigm["InkPool-Sign-128-Paired"]),
    ]
    for label, name in (("ML-DSA-44", "ML-DSA-44"), ("SLH-DSA-SHAKE-128s", "SLH-DSA-SHAKE-128s")):
        s = entry(sigm, name)["sizes_bytes"]
        out["tab:sig-eval"].append([label, fmt(s["public_key_bytes"]), fmt(s["signature_bytes"]), "---", "---", "---", ""])

    def kem_row(label: str, s: dict, lat: dict | None) -> list[str]:
        times = ["---"] * 3 if lat is None else [ms(lat[f"{op}_mean_ms"]) for op in ("keygen", "encaps", "decaps")]
        return [label, fmt(s["public_key_bytes"]), fmt(s["ciphertext_bytes"]), fmt(s["public_key_bytes"] + s["ciphertext_bytes"]), *times]

    out["tab:kem-eval"] = [
        ["v7-Dual-Q128-Bal-Hard.", fmt(bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["parity"]["pk_bytes"]), fmt(bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["parity"]["ct_bytes"]), fmt(bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["parity"]["pk_plus_ct_bytes"]),
         ms(bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["rust_audit"]["keygen"]["mean_us"] / 1000),
         ms(bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["rust_audit"]["encaps"]["mean_us"] / 1000),
         ms(bk7["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["rust_audit"]["decaps"]["mean_us"] / 1000)],
        ["v7-Dual-Cat1-LowPK-Hard.", fmt(bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["parity"]["pk_bytes"]), fmt(bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["parity"]["ct_bytes"]), fmt(bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["parity"]["pk_plus_ct_bytes"]),
         fmt(bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["rust_nostd_audit"]["keygen"]["mean_ms"], 2),
         fmt(bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["rust_nostd_audit"]["encaps"]["mean_ms"], 2),
         fmt(bk7["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["rust_nostd_audit"]["decaps_ct"]["mean_ms"], 2)],
        ["v7-Dual-Cat1-Bal-Hard.", fmt(bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["parity"]["pk_bytes"]), fmt(bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["parity"]["ct_bytes"]), fmt(bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["parity"]["pk_plus_ct_bytes"]),
         fmt(bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["rust_nostd_audit"]["keygen"]["mean_ms"], 2),
         fmt(bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["rust_nostd_audit"]["encaps"]["mean_ms"], 2),
         fmt(bk7["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["rust_nostd_audit"]["decaps_ct"]["mean_ms"], 2)],
        ["Rank-v7-Bal-Lane4 (Leg 2)", fmt(bk7["Aliquot-Rank-v7-Bal-Lane4"]["parity"]["pk_bytes"]), fmt(bk7["Aliquot-Rank-v7-Bal-Lane4"]["parity"]["ct_bytes"]), fmt(bk7["Aliquot-Rank-v7-Bal-Lane4"]["parity"]["pk_plus_ct_bytes"]),
         ms(bk7["Aliquot-Rank-v7-Bal-Lane4"]["rust_audit"]["keygen"]["mean_us"] / 1000),
         ms(bk7["Aliquot-Rank-v7-Bal-Lane4"]["rust_audit"]["encaps"]["mean_us"] / 1000),
         ms(bk7["Aliquot-Rank-v7-Bal-Lane4"]["rust_audit"]["decaps"]["mean_us"] / 1000)],
    ]
    for name in ("LowPK", "Balanced"):
        e = f["cat1"][f"Aliquot-v6-Dual-Cat1-{name}"]
        lat = e["no_std_rust_latency_ms"]
        out["tab:kem-eval"].append([f"v6-Dual-Cat1-{name}", fmt(e["pk_bytes"]), fmt(e["ct_bytes"]), fmt(e["pk_plus_ct_bytes"]),
                                    ms(lat["keygen"]["mean_ms"]), ms(lat["encaps"]["mean_ms"]), ms(lat["decaps_ct"]["mean_ms"])])
    for name in ("Balanced", "LowPK", "CompactPK", "StdE2"):
        e = entry(kemm, f"Aliquot-v5-Dual-{name}-128")
        out["tab:kem-eval"].append(kem_row(f"v5-Dual-{name}", e["sizes_bytes"], e["rust_ct_latency_ms"]))
    for label, name, contains in (
        ("Rank-Bal (Leg 2 alone)", "Aliquot-Rank-v5-Bal-128", None),
        ("LWR-v5-Bal (Leg 1 alone)", "Aliquot-LWR-v5-Bal-128", None),
        ("Phase 4, v4-Dual", "Aliquot-v4-Dual-ZeroDFR-KEM-128", "Primary"),
        ("Phase 2, v2-Dual", "Aliquot-v2-Dual-KEM-128", None),
        ("Phase 1, Dual", "Aliquot-Dual-KEM-128", None),
    ):
        e = entry(kemm, name, contains)
        out["tab:kem-eval"].append(kem_row(label, e["sizes_bytes"], e["rust_ct_latency_ms"]))
    out["tab:kem-eval"].append(kem_row("FrodoKEM-640", entry(kemm, "FrodoKEM-640-SHAKE")["sizes_bytes"], None))
    out["tab:kem-eval"].append(kem_row("ML-KEM-768", entry(kemm, "ML-KEM-768")["sizes_bytes"], None))

    cum = p5["executive_headline_comparisons"]["cumulative_5phase_redteam_summary"]
    six = f["p6"]["phase6_redteam_summary"]["summary_counts"]
    counts = [("1", cum["phase1"]), ("2", cum["phase2"]), ("3", cum["phase3"]), ("4", cum["phase4"]), ("5 and 5.1", cum["phase5_and_5_1"])]
    out["tab:review-counts"] = [[label, str(c["audited"]), str(c["eliminated_or_patched"]), "0", str(c["survived"])] for label, c in counts]
    out["tab:review-counts"].append(["6 and 6.1", str(six["phase6_rows_audited"]), str(six["phase6_traps_and_zero_days_eliminated_or_patched"]),
                                     str(six["phase6_hypotheses_deferred_or_falsified"]), str(six["phase6_surviving_128b_frontier_profiles"])])
    totals = [sum(int(r[i]) for r in out["tab:review-counts"]) for i in range(1, 5)]
    out["tab:review-counts"].append(["Total", *map(str, totals)])
    return out


# ------------------------------------------------------------------------------- parsing the paper
NV = re.compile(r"\\nv\{([^{}]*)\}\{((?:[^{}]|\{,\})*)\}")
TABLE = re.compile(r"\\begin\{table\}.*?\\end\{table\}", re.S)
GROUPED = re.compile(r"\d{1,3}(?:\{,\}\d{3})+(?:\.\d+)?")
NUMBER_WORDS = (
    "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen",
    "seventeen", "eighteen", "nineteen", "twenty", "thirty", "forty", "fifty", "sixty", "hundred", "thousand", "million", "twice",
)  # fmt: skip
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
    r"\\begin\{verbatim\}.*?\\end\{verbatim\}",
    r"\\(?:label|cref|Cref|ref|code|url|input|bibliographystyle|bibliography)\{[^{}]*\}",
    r"~?\\cite(?:\[[^\]]*\])?\{[^{}]*\}",
    r"\\href\{[^{}]*\}\{(?:[^{}]|\{[^{}]*\})*\}",
    r"\\includegraphics(?:\[[^\]]*\])?\{[^{}]*\}",
    r"\\texttt\{0x[0-9A-Fa-f]+\}",
    r"\\texorpdfstring\{(?:[^{}]|\{[^{}]*\})*\}\{[^{}]*\}",
    r"\\(?:vspace|hspace)\*?\{[^{}]*\}",
    r"\\setlength\{[^{}]*\}\{[^{}]*\}",
    r"\\begin\{(?:tabular|minipage|description|enumerate|itemize|figure|table|pchstack|pcvstack)\}(?:\[[^\]]*\])?(?:\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\})?",
    r"\\\\\[[^\]]*\]",
    r"\d+(?:\.\d+)?\s*(?:pt|mm|cm|em|ex)\b",
    r"Phases?[~\s\-]*\d(?:\.\d)?(?:(?:\s*(?:to|and)[~\s]*|,\s*)\d(?:\.\d)?)*",
    r"[Vv]ersion~\d+\.\d+\.\d+",
    r"(?:January|February|March|April|May|June|July|August|September|October|November|December)~?\s*\d{4}",
    r"(?:Python|Ruff)~\d+(?:\.\d+)+",
]

HEADERS: dict[str, list[list[str]]] = {
    "tab:glance": [["Component", "Profile", "Size", "Time", "Status"]],
    "tab:sig-params": [["Profile", "Engine", "Relation", r"\tau", "K", r"\Topen", r"\wgrind", "PK", "Sig. (B)", "Floor", "Search"]],
    "tab:sig-optimum": [["Depths", "Engine", "Leaves L", r"\wgrind", r"min. \Topen", "W (10^6)", "Bits", "Sig. (B)", "Remark"]],
    "tab:sig-v7": [["Profile", r"\tau\times K", r"\Topen", r"\wgrind", "Sig. (B)", "P8 Sign / Ver (s)", "Speedup", "RSS S/V (KiB)", "Unstr. (MiB)"]],
    "tab:witness-q": [["Problem instance", "Classical best", "Unbounded Q", r"\mathsf{MAXDEPTH} 2^{96}", r"\mathsf{MAXDEPTH} 2^{64}", r"\mathsf{MAXDEPTH} 2^{40}"]],
    "tab:lwr-profiles": [["Leg", "Used in dual profile", r"(\bar n_A,\bar n_B)", "Payload", "PK (B)", "CT (B)", "Sum (B)"]],
    "tab:lwr-security": [["Attack model", "Classical", "Quantum", "1-of-8 Q"]],
    "tab:rank-profiles": [["Profile", "m", "(n,k)", "(d_A,d_B,d_2)", "(L_A,L_B)", "t/Err.", "PK (B)", "CT (B)", "C", "Q"]],
    "tab:dual-profiles": [["Profile", "Leg 1", "Leg 2", "PK (B)", "CT (B)", "Sum (B)", "Target"]],
    "tab:sub30kb-crypt": [["Model / Instance", r"(m,n',k',r)", r"BBC+20 (\omega=2.3715)", r"Prop7/MM (\omega=2.3715)", r"Prop7/MM (\omega=2.0)"]],
    "tab:rain": [["Instance", "Role", r"\ell", r"Bits in \to out", "Used in"]],
    "tab:blind": [["Profile", "Trees", r"\tau", "L", r"\wgrind", "Sig. (B)", "Online (MB)", "Rounds", "Issue (s)"]],
    "tab:prep-costs": [["Preprocessing regime", "Assumptions", "CF-128", "CF-H1", "OnlineOpt", "Turbo", "Rds"]],
    "tab:handshake-wire": [["", "Wire bytes [4]", "CPU time (ms) [3]"],
                           ["KEM profile", "Flight 1", "Flight 2", "Flight 3", "Total", "Init.", "Resp.", "Total"]],
    "tab:sig-eval": [["Scheme", "PK (B)", "Sig. (B)", "KeyGen (ms)", "Sign (ms)", "Verify (ms)", "n"]],
    "tab:kem-eval": [["Scheme", "PK", "CT", "PK+CT", "KeyGen", "Encaps", "Decaps"]],
    "tab:review-counts": [["Phase", "Entries", "Eliminated or repaired", "Deferred", "Surviving"]],
}  # fmt: skip
CAPTION_UNITS: dict[str, str] = {
    "tab:glance": "Sizes are in bytes.",
    "tab:sig-optimum": "$W$ is the expected number of hash evaluations at the listed cap, in millions.",
    "tab:lwr-security": "exponent of the cost in bits",
    "tab:handshake-wire": "Handshake wire sizes in bytes for empty payloads, and mean CPU time in milliseconds",
    "tab:kem-eval": "KEM sizes in bytes and mean times in milliseconds",
}
BOUND_CONTEXT: dict[str, str] = {
    "sig.merged.stage1": r"exceed \$",
    "sig.unmerged.stage1": r"exceed \$",
    "mr4.weak": r"below \$2\^\{-",
    "mr4v7.weak": r"below \$2\^\{-",
    "sig.nonce.exhaust": r"<2\^\{-|below \$2\^\{-",
    "lwr.tie": r"<2\^\{-",
    "rk.samp.bal": r"(?:below \$|<)2\^\{-",
    "rk.samp.cpk": r"below \$2\^\{-",
    "lrs.stage1": r"<2\^\{-",
}
CRITICAL: list[tuple[str, str]] = [
    ("sections/03_signatures.tex", r"$\lvert\calC\rvert\cdot 2^{\wgrind}\ \ge\ r_{\mathsf{bad}}\cdot 2^{128}$"),
    ("sections/03_signatures.tex", r"$2^{\wgrind}/p_{\mathsf{open}}\ \le\ 2^{25}$"),
    ("sections/03_signatures.tex", r"$M_{L,\tau}(\Topen)\ \ge\ r_{\mathsf{bad}}\cdot 2^{103}$"),
    ("sections/03_signatures.tex", r"2^{25}A_T\;\ge\;2^{\,b+\wgrind}"),
    ("sections/04_kems.tex", r"2(s-1)(H_R+H_S) + S_V - 1 \;<\; \frac{2q}{2^{\ell_m}}"),
    ("sections/04_kems.tex", r"2(s-1)(H_R+H_S)+S_V-1<2q/2^{\ell_m}"),
    ("sections/04_kems.tex", r"$d_Ad_B+d_2\le\floor{(N-K)/2}$"),
    ("sections/04_kems.tex", r"2K+3t=253<255"),
]


def strip_comments(text: str) -> str:
    return re.sub(r"(?<!\\)%.*", "", text)


def normalize_cell(cell: str) -> str:
    c = re.sub(r"\\(?:toprule|midrule|bottomrule)", "", cell)
    c = re.sub(r"~?\\cite(?:\[[^\]]*\])?\{[^{}]*\}", "", c)
    c = re.sub(r"\\(?:sch|code|text)\{([^{}]*)\}", r"\1", c)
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
    head = re.sub(r"\\cmidrule(?:\([^)]*\))?\{[^{}]*\}", " ", head)
    head = re.sub(r"\\multicolumn\{(\d+)\}\{[^{}]*\}\{((?:[^{}]|\{[^{}]*\})*)\}", r"\2 [\1]", head)
    rows = []
    for line in head.split("\\\\"):
        cells = [normalize_cell(c) for c in line.split("&")]
        if any(cells):
            rows.append(cells)
    return rows


def caption_of(block: str) -> str:
    start = block.find("\\caption{")
    if start < 0:
        return ""
    depth = 0
    for k in range(start + len("\\caption"), len(block)):
        if block[k] == "{":
            depth += 1
        elif block[k] == "}":
            depth -= 1
            if depth == 0:
                return re.sub(r"\s+", " ", block[start + len("\\caption{") : k])
    return ""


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


def _first_difference(frozen: list[str], found: list[str]) -> int:
    return next((i for i, (a, b) in enumerate(zip(frozen, found, strict=False)) if a != b), min(len(frozen), len(found)))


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
                failures.append(f"{name}: unknown key in \\nv{{{key}}}{{{printed}}}")
            elif printed != reg[key]:
                failures.append(f"{name}: \\nv{{{key}}} prints {printed}, the recomputed value is {reg[key]}")
            if key in BOUND_CONTEXT:
                stats["bounds"] += 1
                before = re.sub(r"\s+", " ", text[max(0, m.start() - 160) : m.start()])
                if not re.search(f"(?:{BOUND_CONTEXT[key]})$", before):
                    failures.append(f"{name}: the bound \\nv{{{key}}} is not preceded by a relation of the declared direction (...{before[-40:]})")
            used_keys.add(key)
        frozen = None if manifest is None else manifest.get(name)
        if not name.startswith("sections/"):
            failures.extend(f"{name}: grouped number {lit} is not annotated" for lit in GROUPED.findall(NV.sub(" ", text)))
            stats["diagrams"] += 1
            if manifest is not None and frozen != frozen_entry(name, raw):
                failures.append(f"{name}: the diagram differs from the copy frozen in {MANIFEST.name}")
            continue
        for block in TABLE.findall(text):
            label = re.search(r"\\label\{(tab:[^}]*)\}", block)
            if label is None or label.group(1) not in expected_tables:
                continue
            label = label.group(1)
            seen_tables.add(label)
            stats["tables"] += 1
            heads = parse_header(block)
            stats["headings"] += len(heads)
            if heads != HEADERS.get(label):
                failures.append(f"{name}: {label} has the headings {heads}, declared {HEADERS.get(label)}")
            unit = CAPTION_UNITS.get(label)
            if unit is not None and unit not in caption_of(block):
                failures.append(f"{name}: the caption of {label} no longer states {unit!r}")
            got, want = parse_table(block), expected_tables[label]
            if len(got) != len(want):
                failures.append(f"{name}: {label} has {len(got)} rows, expected {len(want)}")
                continue
            for i, (g_row, w_row) in enumerate(zip(got, want, strict=True), 1):
                if len(g_row) != len(w_row):
                    failures.append(f"{name}: {label} row {i} ({w_row[0]}) has {len(g_row)} cells, expected {len(w_row)}")
                    continue
                for j, (g, w) in enumerate(zip(g_row, w_row, strict=True), 1):
                    stats["cells"] += 1
                    if g != w:
                        failures.append(f"{name}: {label} row {i} ({w_row[0]}) column {j} prints '{g}', the recomputed value is '{w}'")
        now = frozen_entry(name, raw)
        seq = now["sequence"]
        literals = [tok[4:] for tok in seq if tok.startswith("lit:")]
        relations = [tok[4:] for tok in seq if tok.startswith("rel:")]
        seq_nvs = [tok[3:] for tok in seq if tok.startswith("nv:")]
        raw_nvs = [m.group(1) for m in NV.finditer(text)]
        if seq_nvs != raw_nvs:
            failures.append(f"{name}: annotation sequence after scrubbing ({len(seq_nvs)}) differs from raw source ({len(raw_nvs)})")
        failures.extend(
            f"{name}: number {tok} is neither annotated nor part of a bound table"
            for tok in literals
            if tok[0].isdigit() and ("." in tok or "{,}" in tok or int(tok) >= 1000)
        )
        stats["literals"] += len(literals)
        stats["relations"] += len(relations)
        for file, snippet in CRITICAL:
            if file == name:
                stats["critical"] += 1
                if text.count(snippet) != 1:
                    failures.append(f"{name}: the critical inequality {snippet!r} does not appear exactly once")
        if manifest is None:
            continue
        if not isinstance(frozen, dict):
            failures.append(f"{name}: no entry in {MANIFEST.name}")
            continue
        want = frozen.get("sequence", [])
        if want != seq:
            at = _first_difference(want, seq)
            failures.append(
                f"{name}: positional sequence differs from {MANIFEST.name} at position {at + 1} "
                f"(frozen {want[at:at + 4]}, found {seq[at:at + 4]}; {len(want)} frozen, {len(seq)} found)"
            )
    failures.extend(f"bound table {label} was not found in the paper" for label in sorted(set(expected_tables) - seen_tables))
    failures.extend(f"no declared headings for the bound table {label}" for label in sorted(set(expected_tables) - set(HEADERS)))
    critical_files = {file for file, _ in CRITICAL}
    failures.extend(f"{file} holds critical inequalities but was not checked" for file in sorted(critical_files - set(sources)))
    stats["keys"] = len(used_keys)
    return failures, stats


# --------------------------------------------------------------------------- mutation self-test
def _replace_once(text: str, old: str, new: str) -> str:
    if text.count(old) < 1:
        raise AssertionError(f"mutation anchor not found: {old!r}")
    return text.replace(old, new, 1)


def _swap(text: str, a: str, b: str) -> str:
    if a not in text or b not in text:
        raise AssertionError(f"mutation anchors not found: {a!r}, {b!r}")
    return text.replace(a, "\0").replace(b, a).replace("\0", b)


MUTATIONS = [
    ("signing and verification times of MQ2-Turbo interchanged in the signature table",
     "sections/07_evaluation.tex", lambda t: _replace_once(t, "& 23.80 & 24.68 &", "& 24.68 & 23.80 &")),
    ("cover cap of the depth vector 20^6 changed from 101 to 100 in the search-cost table",
     "sections/03_signatures.tex", lambda t: _replace_once(t, "& 14 & 101 &", "& 14 & 100 &")),
    ("streaming 6x21 signature size changed by one byte",
     "sections/00_title_abstract.tex", lambda t: _replace_once(t, "\\nv{v7.6x21.sig}{2{,}056}", "\\nv{v7.6x21.sig}{2{,}057}")),
    ("the two floor values of the abstract interchanged",
     "sections/00_title_abstract.tex", lambda t: _swap(t, "{1{,}948}", "{1{,}881}")),
    ("a bound rounded in the wrong direction",
     "sections/03_signatures.tex", lambda t: _replace_once(t, "\\nv{sig.merged.stage1}{132.38}", "\\nv{sig.merged.stage1}{132.39}")),
    ("a decimal number inserted without annotation",
     "sections/04_kems.tex", lambda t: t + "\nThe ratio is $3.14$.\n"),
    ("repetition count changed from 12 to 13 in OP3 paragraph",
     "sections/03_signatures.tex", lambda t: _replace_once(t, "at $\\tau=12$", "at $\\tau=13$")),
    ("the names of two hardened Dual-KEM profiles interchanged in the KEM table",
     "sections/07_evaluation.tex", lambda t: _swap(t, "\\sch{v7-Dual-Cat1-LowPK-Hard.} & 15", "\\sch{v7-Dual-Cat1-Bal-Hard.}   & 18")),
    ("an annotation moved to the key of a different quantity",
     "sections/07_evaluation.tex", lambda t: _replace_once(t, "\\nv{mq2.sign}{23.80}", "\\nv{mr4.sign}{23.80}")),
    ("a wire size changed in the handshake diagram",
     "figures/tikz_handshake.tex", lambda t: _replace_once(t, "\\nv{hs.low.f1}{14{,}981}", "\\nv{hs.low.f1}{14{,}982}")),
    ("a row of the review-count table shifted by one column",
     "sections/A_artifact_map.tex", lambda t: _replace_once(t, "1          & 23  & 15 & 0 & 8", "1          & 23  & 0 & 15 & 8")),
    ("an unannotated integer above 1,000 inserted into a caption",
     "sections/05_privacy.tex", lambda t: _replace_once(t, "One S-box costs $129$ witness bits.}", "One S-box costs $129$ witness bits out of $4096$.}")),
    ("a spelled-out count changed in running text",
     "sections/03_signatures.tex", lambda t: _replace_once(t, "Two concrete conclusions", "Three concrete conclusions")),
    ("a spelled-out count changed in the statement of a lemma",
     "sections/05_privacy.tex", lambda t: _replace_once(t, "the ten values opened", "the nine values opened")),
    ("an exponent changed in the Lean diagram",
     "figures/tikz_lean.tex", lambda t: _replace_once(t, "$L=2^{30}$", "$L=2^{20}$")),
    ("the Sign and Verify headings of the signature table interchanged",
     "sections/07_evaluation.tex", lambda t: _replace_once(t, "Sign (ms) & Verify (ms)", "Verify (ms) & Sign (ms)")),
    ("the time unit of the signature table changed from milliseconds to seconds",
     "sections/07_evaluation.tex", lambda t: _replace_once(t, "Sign (ms) & Verify (ms)", "Sign (s) & Verify (s)")),
    ("the time unit stated in the caption of the KEM table changed",
     "sections/07_evaluation.tex", lambda t: _replace_once(t, "mean times in milliseconds of the constant-time", "mean times in seconds of the constant-time")),
    ("the inequality of the search-budget condition reversed",
     "sections/03_signatures.tex", lambda t: _replace_once(t, "2^{25}A_T\\;\\ge\\;", "2^{25}A_T\\;\\le\\;")),
    ("the hypothesis of the LWR correctness theorem reversed",
     "sections/04_kems.tex", lambda t: _replace_once(t, "S_V - 1 \\;<\\;", "S_V - 1 \\;>\\;")),
    ("the relation before an annotated bound reversed in words",
     "sections/03_signatures.tex", lambda t: _replace_once(t, "below $2^{-\\nv{mr4.weak}", "above $2^{-\\nv{mr4.weak}")),
    ("the relation before an annotated bound reversed in symbols",
     "sections/05_privacy.tex", lambda t: _replace_once(t, "<2^{-\\nv{lrs.stage1}", ">2^{-\\nv{lrs.stage1}")),
    ("two complete annotations of the abstract interchanged",
     "sections/00_title_abstract.tex", lambda t: _swap(t, "\\nv{fl.20.16.u}{1{,}948}", "\\nv{fl.30.16.u}{1{,}881}")),
    ("Lean module count exchanged with theorem count",
     "sections/06_transport_lean.tex", lambda t: _swap(t, "\\nv{lean.files}{40}", "\\nv{lean.audited}{160}")),
    ("Phase 7 MR4-v7 signature byte replaced in v7 table",
     "sections/03_signatures.tex", lambda t: _replace_once(t, "& 3{,}000 &", "& 2{,}952 &")),
    ("AES-128 MAXDEPTH 2^64 benchmark tampered in witness table",
     "sections/03_signatures.tex", lambda t: _replace_once(t, "& 93.10  & 117.10", "& 94.10  & 117.10")),
    ("Ferret sVOLE preprocessing cost tampered in table",
     "sections/05_privacy.tex", lambda t: _replace_once(t, "& 192.01 GB &", "& 153.30 GB &")),
    ("Rank-v7 slot constraint 2K+3t=253<255 flipped",
     "sections/04_kems.tex", lambda t: _replace_once(t, "2K+3t=253<255", "2K+3t=253>255")),
    ("Arbitrary-partition L<=2^20 floor tampered",
     "sections/00_title_abstract.tex", lambda t: _replace_once(t, "\\nv{arb.20.21}{2{,}062}", "\\nv{arb.20.21}{2{,}061}")),
    ("Exploratory sub-30KB expanded quantum bit score tampered",
     "sections/04_kems.tex", lambda t: _replace_once(t, "149.44 C / 106.64 Q", "149.44 C / 106.65 Q")),
    ("H1+H2 Rank-837 composed offline bandwidth tampered in table",
     "sections/05_privacy.tex", lambda t: _replace_once(t, "& 0.911 GB &", "& 0.912 GB &")),
]


def mutation_self_test(sources: dict[str, str], manifest: dict) -> list[str]:
    survived = []
    for description, name, mutate in MUTATIONS:
        mutated = dict(sources)
        mutated[name] = mutate(sources[name])
        assert mutated[name] != sources[name], description
        failures, _ = check(mutated, manifest)
        if not failures:
            survived.append(description)
    return survived


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--write-manifest", action="store_true", help=f"freeze literals, relations, annotation order and diagrams in {MANIFEST.name}")
    ap.add_argument("--no-self-test", action="store_true", help="skip the mutation self-test")
    args = ap.parse_args()
    sources = load_sources()
    if args.write_manifest:
        frozen = {name: frozen_entry(name, text) for name, text in sources.items()}
        with open(MANIFEST, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(json.dumps(frozen, indent=0, separators=(",", ": ")) + "\n")
        print(f"wrote {MANIFEST.name} ({len(frozen)} files frozen)")
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8")) if MANIFEST.exists() else {}
    failures, stats = check(sources, manifest)
    unused = sorted(set(registry()) - {m.group(1) for text in sources.values() for m in NV.finditer(strip_comments(text))})
    print(
        f"tier 1: {stats['annotations']} annotated numbers under {stats['keys']} keys recomputed and compared, "
        f"{stats['bounds']} annotated bounds checked for the direction of their relation ({len(unused)} registry keys unused)"
    )
    print(f"tier 2: {stats['cells']} cells and {stats['headings']} heading rows of {stats['tables']} bound tables compared with the ledgers and the declared headings")
    print(
        f"tiers 3 and 4: no unbound decimal or large integer; one unified interleaved sequence per section "
        f"({stats['literals']} literals and number words, {stats['relations']} relations, {stats['annotations']} annotations), "
        f"{stats['critical']} critical inequalities and {stats['diagrams']} diagrams compared with {MANIFEST.name}"
    )
    for msg in failures:
        print(f"  [FAIL] {msg}")
    if failures:
        print(f"[FAIL] {len(failures)} problem(s)")
        return 1
    if not args.no_self_test:
        survived = mutation_self_test(sources, manifest)
        print(f"mutation self-test: {len(MUTATIONS) - len(survived)}/{len(MUTATIONS)} mutations rejected")
        for description in survived:
            print(f"  [FAIL] mutation accepted: {description}")
        if survived:
            print("[FAIL] the gate accepts a mutated paper")
            return 1
    print("[PASS] every number of the paper is bound to its ledger field, formula, source or declared constant")
    return 0


if __name__ == "__main__":
    sys.exit(main())
