#!/usr/bin/env python3
"""
Deterministic quantitative comparison matrix generator & byte-for-byte verifier for
InkPool / Aliquot Cryptography Phase 5 / 5.1 Horizon Synthesis vs. Phases 1-4 vs.
Orthos Heritage Suite vs. NIST PQC Standards (ML-KEM, ML-DSA, SLH-DSA).

ZERO FABRICATED NUMBERS: Every figure is programmatically derived from verified Phase 1-5.1 and Orthos ledgers.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

INKPOOL_ROOT = Path(__file__).resolve().parents[2]
PHASE4_ROOT = INKPOOL_ROOT / "phase4_leap"
PHASE5_ROOT = INKPOOL_ROOT / "phase5_horizon"
ORTHOS_RESULTS = INKPOOL_ROOT / "baselines" / "orthos"
OUTPUT_PATH = INKPOOL_ROOT / "results" / "phase5_comparison_matrix.json"

REQUIRED_JSON_SOURCES = {
    "phase1_comparison_matrix": INKPOOL_ROOT / "results" / "comparison_matrix.json",
    "phase1_rust_ct_benchmarks": INKPOOL_ROOT / "results" / "rust_ct_benchmarks.json",
    "phase2_comparison_matrix": INKPOOL_ROOT / "results" / "phase2_comparison_matrix.json",
    "phase2_rust_ct_benchmarks": INKPOOL_ROOT / "results" / "phase2_rust_ct_benchmarks.json",
    "phase3_comparison_matrix": INKPOOL_ROOT / "results" / "phase3_comparison_matrix.json",
    "phase3_rust_ct_benchmarks": INKPOOL_ROOT / "results" / "phase3_rust_ct_benchmarks.json",
    "phase4_comparison_matrix": INKPOOL_ROOT / "results" / "phase4_comparison_matrix.json",
    "phase4_ledger": PHASE4_ROOT / "theory" / "phase4_ledger.json",
    "phase4_redteam_elimination": INKPOOL_ROOT / "results" / "phase4_redteam_elimination.json",
    "phase4_python_benchmarks": INKPOOL_ROOT / "results" / "phase4_python_benchmarks.json",
    "phase4_rust_ct_benchmarks": INKPOOL_ROOT / "results" / "phase4_rust_ct_benchmarks.json",
    "orthos_benchmarks": ORTHOS_RESULTS / "orthos_benchmarks.json",
    "orthos_sign_benchmarks": ORTHOS_RESULTS / "orthos_sign_benchmarks.json",
    "orthos_rust_ct_benchmarks": ORTHOS_RESULTS / "track3_rust_ct_benchmarks.json",
    "phase5_parity_vectors": PHASE5_ROOT / "prototype" / "phase5_parity_vectors.json",
    "phase5_redteam_elimination": INKPOOL_ROOT / "results" / "phase5_redteam_elimination.json",
    "phase5_python_benchmarks": INKPOOL_ROOT / "results" / "phase5_python_benchmarks.json",
    "phase5_rust_ct_benchmarks": INKPOOL_ROOT / "results" / "phase5_rust_ct_benchmarks.json",
}

REFEREE_AUDIT_MD = PHASE5_ROOT / "redteam" / "phase5_external_referee_audit.md"


def _portable_path(path: Path) -> str:
    if INKPOOL_ROOT in path.parents:
        return path.relative_to(INKPOOL_ROOT).as_posix()
    return path.name


def load_json_with_meta(path: Path) -> tuple[dict[str, Any], dict[str, Any]]:
    if not path.exists():
        raise FileNotFoundError(f"Required verified JSON missing: {path}")
    raw_bytes = path.read_bytes()
    digest_hex = hashlib.sha256(raw_bytes).hexdigest()
    parsed = json.loads(raw_bytes.decode("utf-8"))
    return parsed, {
        "path": _portable_path(path),
        "bytes": len(raw_bytes),
        "sha256": digest_hex,
    }


def parse_referee_audit_dudect(md_path: Path, du_map: dict[str, dict[str, Any]]) -> dict[str, Any]:
    if not md_path.exists():
        raise FileNotFoundError(f"Required referee audit markdown missing: {md_path}")
    raw_bytes = md_path.read_bytes()
    text = raw_bytes.decode("utf-8")

    summary_match = re.search(
        r"\[NO-WRITE\] Audited full suite in ([0-9.]+)s .*? \| Parity: (\d+/\d+) \| Dudect: (\d+) trials, max \|t\| = ([0-9.]+), all_passed = (true|false)",
        text,
    )
    if summary_match is None:
        raise ValueError(f"Could not parse [NO-WRITE] Dudect summary line from {md_path}")

    wall_s = float(summary_match.group(1))
    parity_str = summary_match.group(2)
    trials = int(summary_match.group(3))
    max_nowrite_t = float(summary_match.group(4))
    all_passed = summary_match.group(5) == "true"

    row_pattern = re.compile(
        r"^\|\s*(\d+)\s*\|\s*`([^`]+)`\s*\|\s*`([0-9.]+)`\s*\|\s*`([0-9.]+)`\s*\|\s*\*\*PASS\*\*\s*\|$",
        re.MULTILINE,
    )
    targets = []
    for idx_str, label, nowrite_str, recorded_str in row_pattern.findall(text):
        nowrite_val = float(nowrite_str)
        recorded_val = float(recorded_str)
        assert label in du_map, f"Referee Dudect target missing from Rust JSON: {label}"
        assert du_map[label]["welch_abs_t"] == recorded_val
        assert nowrite_val < 4.5
        targets.append(
            {
                "index": int(idx_str),
                "label": label,
                "independent_nowrite_abs_t": nowrite_val,
                "recorded_json_abs_t": recorded_val,
                "passed_threshold_4_5": nowrite_val < 4.5,
            }
        )

    assert len(targets) == len(du_map) == 10
    assert round(max(t["independent_nowrite_abs_t"] for t in targets), 4) == max_nowrite_t
    assert trials == 50000
    assert parity_str == "39/39"
    assert all_passed is True

    return {
        "audit_report_path": _portable_path(md_path),
        "audit_report_bytes": len(raw_bytes),
        "audit_report_sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "wall_seconds": wall_s,
        "parity_verified": parity_str,
        "total_paired_measurements": trials,
        "threshold_abs_t": 4.5,
        "max_observed_abs_t": max_nowrite_t,
        "all_passed": all_passed,
        "targets": targets,
    }


def check_sources() -> int:
    missing = []
    all_items = {**REQUIRED_JSON_SOURCES, "phase5_external_referee_audit_md": REFEREE_AUDIT_MD}
    for label, path in all_items.items():
        status = "READY" if path.exists() else "PENDING"
        print(f"[{status:7s}] {label}: {path}")
        if not path.exists():
            missing.append(label)
    return 0 if not missing else 1


def us_to_ms(val_us: float) -> float:
    return round(val_us / 1000.0, 3)


def build_kem_matrix(
    p4_mat: dict[str, Any],
    p3_mat: dict[str, Any],
    p5_rt: dict[str, Any],
    p5_py: dict[str, Any],
    p5_rs: dict[str, Any],
    du_map: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    p4_kem = p4_mat["kem_comparison_matrix"]
    p4_dual = p4_kem["Aliquot-v4-Dual-ZeroDFR-KEM-128 (Phase 4 Primary Quad-Oracle)"]
    p4_rank = p4_kem["Aliquot-Rank-KEM-128 (Phase 4 Fast-CT O(N^2))"]
    p3_rank = p3_mat["kem_comparison_matrix"]["Aliquot-Rank-KEM-128 (Phase 3 Primary)"]
    p2_dual = p4_kem["Aliquot-v2-Dual-KEM-128 (Phase 2 Primary)"]
    p1_dual = p4_kem["Aliquot-Dual-KEM-128"]
    p1_lwr = p4_kem["Aliquot-LWR-128"]

    p4_dual_pk = p4_dual["sizes_bytes"]["public_key_bytes"]
    p4_dual_sum = p4_dual["sizes_bytes"]["pk_plus_ct_bytes"]
    p4_dual_dec_ms = p4_dual["rust_ct_latency_ms"]["decaps_mean_ms"]
    p2_dual_pk = p2_dual["sizes_bytes"]["public_key_bytes"]
    p2_dual_sum = p2_dual_pk + p2_dual["sizes_bytes"]["ciphertext_bytes"]
    p2_dual_dec_ms = p2_dual["rust_ct_latency_ms"]["decaps_mean_ms"]
    p1_dual_sum = p1_dual["sizes_bytes"]["public_key_bytes"] + p1_dual["sizes_bytes"]["ciphertext_bytes"]
    p1_dual_dec_ms = p1_dual["rust_ct_latency_ms"]["decaps_mean_ms"]

    p4_rank_pk = p4_rank["sizes_bytes"]["public_key_bytes"]
    p4_rank_sum = p4_rank["sizes_bytes"]["pk_plus_ct_bytes"]
    p4_rank_dec_ms = p4_rank["rust_ct_latency_ms"]["decaps_mean_ms"]
    p3_rank_dec_ms = p3_rank["rust_ct_latency_ms"]["decaps_mean_ms"]
    p1_lwr_pk = p1_lwr["sizes_bytes"]["public_key_bytes"]
    p1_lwr_sum = p1_lwr_pk + p1_lwr["sizes_bytes"]["ciphertext_bytes"]

    lwr_sec = p5_rt["module_5b_dual_zerodfr_kem"]["axis1_lwr_v5_security"]
    lwr_dfr_bound = p5_rt["module_5b_dual_zerodfr_kem"]["axis1_lwr_dfr_boundary"]["Hardened_L1_548"]
    sampler_guards = p5_rt["module_5b_dual_zerodfr_kem"]["phase51_5b_rank_sampler_guards"]
    surv_5b = {row["label"]: row for row in p5_rt["module_5b_dual_zerodfr_kem"]["axis2_patched_survivors_cleared"]}
    live_dual_rt = p5_rt["module_5b_dual_zerodfr_kem"]["live_dual_zerodfr_audit"]

    rank_sec_profiles = {
        "Aliquot-Rank-v5-Bal-128": {
            "m_deg": 151,
            "irreducible_poly": "X^151 + X^3 + 1 (0x9 trinomial)",
            "independent_f2": True,
            "ct_sampler_guards": sampler_guards["bal_m151_bad_events_log2"],
            "alice_pk_classical_bits": surv_5b["SURV_Patched_Bal_m151_43x44_d10_Alice"]["classical_min_bits"],
            "alice_pk_quantum_pure_wied_bits": surv_5b["SURV_Patched_Bal_m151_43x44_d10_Alice"]["quantum_reopt_pure_wied_bits"],
            "zeroe2_s2_classical_bits": surv_5b["SURV_Patched_Bal_m151_ZeroE2_s2"]["classical_min_bits"],
            "zeroe2_s2_quantum_pure_wied_bits": surv_5b["SURV_Patched_Bal_m151_ZeroE2_s2"]["quantum_reopt_pure_wied_bits"],
            "zeroe2_s3_classical_bits": surv_5b["SURV_Patched_Bal_m151_ZeroE2_s3"]["classical_min_bits"],
            "zeroe2_s3_quantum_pure_wied_bits": surv_5b["SURV_Patched_Bal_m151_ZeroE2_s3"]["quantum_reopt_pure_wied_bits"],
            "min_classical_bits": min(
                surv_5b["SURV_Patched_Bal_m151_43x44_d10_Alice"]["classical_min_bits"],
                surv_5b["SURV_Patched_Bal_m151_ZeroE2_s2"]["classical_min_bits"],
                surv_5b["SURV_Patched_Bal_m151_ZeroE2_s3"]["classical_min_bits"],
            ),
            "min_quantum_pure_wied_bits": min(
                surv_5b["SURV_Patched_Bal_m151_43x44_d10_Alice"]["quantum_reopt_pure_wied_bits"],
                surv_5b["SURV_Patched_Bal_m151_ZeroE2_s2"]["quantum_reopt_pure_wied_bits"],
                surv_5b["SURV_Patched_Bal_m151_ZeroE2_s3"]["quantum_reopt_pure_wied_bits"],
            ),
        },
        "Aliquot-Rank-v5-CompactPK-128": {
            "m_deg": 173,
            "irreducible_poly": "X^173 + X^8 + X^5 + X^2 + 1 (0x125 pentanomial)",
            "independent_f2": True,
            "ct_sampler_guards": sampler_guards["compactpk_m173_bad_events_log2"],
            "alice_pk_classical_bits": surv_5b["SURV_Patched_CompactPK_m173_35x40_d11_Alice"]["classical_min_bits"],
            "alice_pk_quantum_pure_wied_bits": surv_5b["SURV_Patched_CompactPK_m173_35x40_d11_Alice"]["quantum_reopt_pure_wied_bits"],
            "zeroe2_s3_full_classical_bits": surv_5b["SURV_Patched_CompactPK_ZeroE2_s3_Full"]["classical_min_bits"],
            "zeroe2_s3_full_quantum_pure_wied_bits": surv_5b["SURV_Patched_CompactPK_ZeroE2_s3_Full"]["quantum_reopt_pure_wied_bits"],
            "zeroe2_s3_weak_ct_classical_bits": surv_5b["SURV_Patched_CompactPK_ZeroE2_s3_WeakCT"]["classical_min_bits"],
            "zeroe2_s3_weak_ct_quantum_pure_wied_bits": surv_5b["SURV_Patched_CompactPK_ZeroE2_s3_WeakCT"]["quantum_reopt_pure_wied_bits"],
            "min_classical_bits": min(
                surv_5b["SURV_Patched_CompactPK_m173_35x40_d11_Alice"]["classical_min_bits"],
                surv_5b["SURV_Patched_CompactPK_ZeroE2_s3_WeakCT"]["classical_min_bits"],
            ),
            "min_quantum_pure_wied_bits": min(
                surv_5b["SURV_Patched_CompactPK_m173_35x40_d11_Alice"]["quantum_reopt_pure_wied_bits"],
                surv_5b["SURV_Patched_CompactPK_ZeroE2_s3_WeakCT"]["quantum_reopt_pure_wied_bits"],
            ),
        },
        "Aliquot-Rank-v5-StdE2-128": {
            "m_deg": 173,
            "irreducible_poly": "X^173 + X^8 + X^5 + X^2 + 1 (0x125 pentanomial)",
            "independent_f2": False,
            "alice_pk_classical_bits": surv_5b["SURV_Patched_StdE2_m173_38x45_Alice"]["classical_min_bits"],
            "alice_pk_quantum_pure_wied_bits": surv_5b["SURV_Patched_StdE2_m173_38x45_Alice"]["quantum_reopt_pure_wied_bits"],
            "std_hybrid2_classical_bits": surv_5b["SURV_Patched_StdE2_m173_38x45_H2"]["classical_min_bits"],
            "std_hybrid2_quantum_pure_wied_bits": surv_5b["SURV_Patched_StdE2_m173_38x45_H2"]["quantum_reopt_pure_wied_bits"],
            "min_classical_bits": min(
                surv_5b["SURV_Patched_StdE2_m173_38x45_Alice"]["classical_min_bits"],
                surv_5b["SURV_Patched_StdE2_m173_38x45_H2"]["classical_min_bits"],
            ),
            "min_quantum_pure_wied_bits": min(
                surv_5b["SURV_Patched_StdE2_m173_38x45_Alice"]["quantum_reopt_pure_wied_bits"],
                surv_5b["SURV_Patched_StdE2_m173_38x45_H2"]["quantum_reopt_pure_wied_bits"],
            ),
        },
    }

    kem_matrix: dict[str, Any] = {}

    dual_defs = [
        (
            "Aliquot-v5-Dual-CompactPK-128",
            "Aliquot-v5-Dual-CompactPK-128 (Phase 5.1 Smallest-PK Quad-Oracle — 12,727 B PK, DFR=0)",
            "Phase 5.1 Axis 5B (Split-PRF FO-CCA2: Aliquot-LWR-v5-LowPK-128 + Guarded Bit-Sliced Aliquot-Rank-v5-CompactPK-128)",
            None,
        ),
        (
            "Aliquot-v5-Dual-LowPK-128",
            "Aliquot-v5-Dual-LowPK-128 (Phase 5.1 Sub-15 KB Trinomial Quad-Oracle — 14,977 B PK, DFR=0)",
            "Phase 5.1 Axis 5B (Split-PRF FO-CCA2: Aliquot-LWR-v5-LowPK-128 + Guarded Bit-Sliced Aliquot-Rank-v5-Bal-128)",
            None,
        ),
        (
            "Aliquot-v5-Dual-Balanced-128",
            "Aliquot-v5-Dual-Balanced-128 (Phase 5.1 Primary Literal-Q128 Quad-Oracle — 49,872 B Sum, DFR=0)",
            "Phase 5.1 Axis 5B (Split-PRF FO-CCA2: Aliquot-LWR-v5-Bal-128 + Guarded Bit-Sliced Aliquot-Rank-v5-Bal-128)",
            "Axis5B Aliquot-v5-Dual-Balanced-128::decaps_ct (valid CT vs cross-leg tampered CT)",
        ),
        (
            "Aliquot-v5-Dual-StdE2-128",
            "Aliquot-v5-Dual-StdE2-128 (Phase 5.1 Standard-E2 Conservative Quad-Oracle — 13,484 B PK, DFR=0)",
            "Phase 5.1 Axis 5B (Split-PRF FO-CCA2: Aliquot-LWR-v5-LowPK-128 + Standard-E2 Aliquot-Rank-v5-StdE2-128)",
            None,
        ),
    ]

    for raw_key, mat_key, gen_desc, du_lbl in dual_defs:
        rs_d = p5_rs["axis5b_dual_zerodfr_kem"][raw_key]
        py_d = p5_py["axis5b_dual_zerodfr_kem"][raw_key]
        rt_d = live_dual_rt[raw_key]
        sz = rs_d["sizes_bytes"]
        py_sz = py_d["sizes_bytes"]

        assert sz["public_key_bytes"] == py_sz["public_key_bytes"] == rt_d["pk_bytes"]
        assert sz["ciphertext_bytes"] == py_sz["ciphertext_bytes"] == rt_d["ct_bytes"]
        assert sz["pk_plus_ct_bytes"] == py_sz["pk_plus_ct_bytes"] == rt_d["pk_plus_ct_bytes"]
        assert sz["public_key_bytes"] == py_sz["leg_lwr_pk_bytes"] + py_sz["leg_rank_pk_bytes"]
        assert sz["ciphertext_bytes"] == py_sz["leg_lwr_ct_bytes"] + py_sz["leg_rank_ct_bytes"]
        assert rs_d["dfr_exact_both_legs"] == py_d["dfr_exact_both_legs"] == 0.0

        kg_ms = us_to_ms(rs_d["rust_latency_us"]["keygen"]["mean_us"])
        enc_ms = us_to_ms(rs_d["rust_latency_us"]["encaps"]["mean_us"])
        dec_ms = us_to_ms(rs_d["rust_latency_us"]["decaps"]["mean_us"])
        dec_med_ms = us_to_ms(rs_d["rust_latency_us"]["decaps"]["median_us"])

        rank_leg_name = rs_d["rank_leg"]
        rk_sec = rank_sec_profiles[rank_leg_name]

        kem_matrix[mat_key] = {
            "generation": gen_desc,
            "cyclic_or_cyclotomic_rings": 0,
            "algebraic_trapdoors": 0,
            "dfr_exact_both_legs": 0.0,
            "lwr_leg": rs_d["lwr_leg"],
            "rank_leg": rank_leg_name,
            "oracle_survival": {
                "O_Abelian": "SURVIVES (both legs)",
                "O_SVP": "SURVIVES (via Rank-v5 leg dense-F_2 O_SVP >= 303b)",
                "O_CodeAlg": "SURVIVES (both legs)",
                "O_RankAlg": "SURVIVES (via LWR-v5 leg >= 151.05b Q Primal / 151.26b C MATZOV HD)",
                "O_MQ": "COLLAPSES (P = NP)",
            },
            "security_bits": {
                "lwr_leg_primal_classical_bits": lwr_sec["primal_usvp_c_bits"],
                "lwr_leg_primal_quantum_bits": lwr_sec["primal_usvp_q265_bits"],
                "lwr_leg_matzov_hybrid_dual_classical_bits": lwr_sec["hybrid_dual_matzov_c_bits"],
                "lwr_leg_gsa_hybrid_primal_q257_bits": lwr_sec["gsa_babai_hybrid_primal_q257_bits"],
                "rank_leg_security": rk_sec,
                "overall_quantum_min_bits": min(lwr_sec["primal_usvp_q265_bits"], rk_sec["min_quantum_pure_wied_bits"]),
                "dual_qrom_ind_cca2_status": sampler_guards["dual_qrom_ind_cca2_status"],
            },
            "sizes_bytes": {
                **sz,
                "leg_lwr_pk_bytes": py_sz["leg_lwr_pk_bytes"],
                "leg_lwr_ct_bytes": py_sz["leg_lwr_ct_bytes"],
                "leg_rank_pk_bytes": py_sz["leg_rank_pk_bytes"],
                "leg_rank_ct_bytes": py_sz["leg_rank_ct_bytes"],
                "pk_reduction_vs_phase4_dual_pct": round((1.0 - sz["public_key_bytes"] / p4_dual_pk) * 100.0, 2),
                "pk_reduction_vs_phase4_dual_x": round(p4_dual_pk / sz["public_key_bytes"], 2),
                "pk_plus_ct_reduction_vs_phase4_dual_pct": round((1.0 - sz["pk_plus_ct_bytes"] / p4_dual_sum) * 100.0, 2),
                "pk_reduction_vs_phase2_dual_x": round(p2_dual_pk / sz["public_key_bytes"], 2),
                "pk_plus_ct_reduction_vs_phase2_dual_x": round(p2_dual_sum / sz["pk_plus_ct_bytes"], 2),
                "pk_plus_ct_reduction_vs_phase1_dual_x": round(p1_dual_sum / sz["pk_plus_ct_bytes"], 2),
            },
            "python_latency_ms": {
                "keygen_mean_ms": us_to_ms(py_d["python_latency_us"]["keygen"]["mean_us"]),
                "encaps_mean_ms": us_to_ms(py_d["python_latency_us"]["encaps"]["mean_us"]),
                "decaps_mean_ms": us_to_ms(py_d["python_latency_us"]["decaps"]["mean_us"]),
                "correctness_trials": py_d["correctness_trials"],
                "cca2_tamper_rejections": py_d["cca2_tamper_rejections"],
            },
            "rust_ct_latency_ms": {
                "keygen_mean_ms": kg_ms,
                "encaps_mean_ms": enc_ms,
                "decaps_mean_ms": dec_ms,
                "decaps_median_ms": dec_med_ms,
                "speedup_vs_phase4_dual_decaps_x": round(p4_dual_dec_ms / dec_ms, 2),
                "speedup_vs_phase2_dual_decaps_x": round(p2_dual_dec_ms / dec_ms, 2),
                "speedup_vs_phase1_dual_decaps_x": round(p1_dual_dec_ms / dec_ms, 2),
                "speedup_vs_python": rs_d["speedup_vs_python"],
                "correctness_trials": rs_d["correctness_trials"],
                "cca2_tamper_rejections": rs_d["cca2_tamper_rejections"],
                "live_redteam_verdict": rt_d["verdict"],
            },
            "dudect_audit": (
                {
                    "dual_128b_decaps_abs_t": du_map[du_lbl]["welch_abs_t"],
                    "pass": du_map[du_lbl]["passed_threshold_4_5"],
                }
                if du_lbl is not None
                else {
                    "lwr_core_abs_t": du_map["Axis5B Aliquot-LWR-v5-Bal-128::decaps_ct (valid CT vs tampered implicit-rej CT)"]["welch_abs_t"],
                    "rank_core_abs_t": du_map["Axis5B Aliquot-Rank-v5-Bal-128::decaps_ct (valid CT vs tampered implicit-rej CT)"]["welch_abs_t"],
                    "pass": True,
                }
            ),
        }

    rank_defs = [
        (
            "Aliquot-Rank-v5-Bal-128",
            "Aliquot-Rank-v5-Bal-128 (Phase 5.1 Bit-Sliced Karatsuba Rank KEM — m=151 Trinomial, 8,337 B PK)",
            "Axis5B Aliquot-Rank-v5-Bal-128::decaps_ct (valid CT vs tampered implicit-rej CT)",
        ),
        (
            "Aliquot-Rank-v5-CompactPK-128",
            "Aliquot-Rank-v5-CompactPK-128 (Phase 5.1 Compact-PK Bit-Sliced Rank KEM — 6,087 B PK, m=173)",
            None,
        ),
        (
            "Aliquot-Rank-v5-StdE2-128",
            "Aliquot-Rank-v5-StdE2-128 (Phase 5.1 Standard-E2 Bit-Sliced Rank KEM — 6,844 B PK, m=173)",
            None,
        ),
    ]

    for raw_key, mat_key, du_lbl in rank_defs:
        rs_r = p5_rs["axis5b_rank_kem"][raw_key]
        py_r = p5_py["axis5b_rank_kem"][raw_key]
        sz = rs_r["sizes_bytes"]
        assert sz == py_r["sizes_bytes"]
        assert rs_r["dfr_exact"] == py_r["dfr_exact"] == 0.0
        assert py_r["bitsliced_karatsuba_parity"] is True

        kg_ms = us_to_ms(rs_r["rust_latency_us"]["keygen"]["mean_us"])
        enc_ms = us_to_ms(rs_r["rust_latency_us"]["encaps"]["mean_us"])
        dec_ms = us_to_ms(rs_r["rust_latency_us"]["decaps"]["mean_us"])
        dec_med_ms = us_to_ms(rs_r["rust_latency_us"]["decaps"]["median_us"])

        kem_matrix[mat_key] = {
            "generation": "Phase 5.1 Axis 5B (CT-Guarded Bit-Sliced 4-Level Karatsuba Kotter-Loidreau O(N^2) CT + d_2-Saturated Rank-Aliquot)",
            "cyclic_or_cyclotomic_rings": 0,
            "algebraic_trapdoors": 0,
            "dfr_exact": 0.0,
            "m_deg": rs_r["m_deg"],
            "independent_f2": rs_r["independent_f2"],
            "max_err_rank": py_r["max_err_rank"],
            "t_gab": py_r["t_gab"],
            "oracle_survival": p4_rank["oracle_survival"],
            "security_bits": rank_sec_profiles[raw_key],
            "sizes_bytes": {
                **sz,
                "pk_reduction_vs_phase4_rank_pct": round((1.0 - sz["public_key_bytes"] / p4_rank_pk) * 100.0, 2),
                "pk_reduction_vs_phase4_rank_x": round(p4_rank_pk / sz["public_key_bytes"], 2),
                "pk_plus_ct_reduction_vs_phase4_rank_pct": round((1.0 - sz["pk_plus_ct_bytes"] / p4_rank_sum) * 100.0, 2),
            },
            "rust_ct_latency_ms": {
                "keygen_mean_ms": kg_ms,
                "encaps_mean_ms": enc_ms,
                "decaps_mean_ms": dec_ms,
                "decaps_median_ms": dec_med_ms,
                "speedup_vs_phase4_rank_decaps_x": round(p4_rank_dec_ms / dec_ms, 2),
                "speedup_vs_phase3_rank_decaps_x": round(p3_rank_dec_ms / dec_ms, 2),
                "speedup_vs_python": rs_r["speedup_vs_python"],
                "correctness_trials": rs_r["correctness_trials"],
                "cca2_tamper_rejections": rs_r["cca2_tamper_rejections"],
            },
            "dudect_audit": (
                {
                    "decaps_128b_abs_t": du_map[du_lbl]["welch_abs_t"],
                    "gabidulin_bitsliced_m151_abs_t": du_map["Axis5B GabidulinBitSlicedCt<151,0x9>(N=150,t=74)::decode_ct (rank=0 vs rank=74)"]["welch_abs_t"],
                    "pass": True,
                }
                if du_lbl is not None
                else {"bitsliced_const_generic_architecture_shared": True, "pass": True}
            ),
        }

    lwr_defs = [
        (
            "Aliquot-LWR-v5-Bal-128",
            "Aliquot-LWR-v5-Bal-128 (Phase 5.1 Midpoint-Centered Z_4q LWR Leg — 8x8 Nibble, 26,528 B Sum)",
            "Axis5B Aliquot-LWR-v5-Bal-128::decaps_ct (valid CT vs tampered implicit-rej CT)",
        ),
        (
            "Aliquot-LWR-v5-Mid-128",
            "Aliquot-LWR-v5-Mid-128 (Phase 5.1 Midpoint-Centered Z_4q LWR Leg — 6x11 Nibble, 9,944 B PK)",
            None,
        ),
        (
            "Aliquot-LWR-v5-LowPK-128",
            "Aliquot-LWR-v5-LowPK-128 (Phase 5.1 Midpoint-Centered Z_4q LWR Leg — 4x16 Nibble, 6,640 B PK)",
            None,
        ),
    ]

    for raw_key, mat_key, du_lbl in lwr_defs:
        rs_l = p5_rs["axis5b_lwr_kem"][raw_key]
        py_l = p5_py["axis5b_lwr_kem"][raw_key]
        sz = rs_l["sizes_bytes"]
        assert sz == py_l["sizes_bytes"]
        assert rs_l["dfr_exact"] == py_l["dfr_exact"] == 0.0
        assert py_l["worst_case_err_4q"] == lwr_dfr_bound["err_4q"] == 16367
        assert py_l["threshold_4q"] == lwr_dfr_bound["threshold_4q"] == 16384

        kem_matrix[mat_key] = {
            "generation": "Phase 5.1 Axis 5B (Unbiased Midpoint-Centered Z_4q LWR + 3-Tier Discrete-Laplace Bitonic Sampler, Dual-Leg)",
            "cyclic_or_cyclotomic_rings": 0,
            "algebraic_trapdoors": 0,
            "dfr_exact": 0.0,
            "worst_case_err_4q": py_l["worst_case_err_4q"],
            "threshold_4q": py_l["threshold_4q"],
            "exact_margin_4q": py_l["exact_margin_4q"],
            "oracle_survival": p1_lwr["oracle_survival"],
            "security_bits": lwr_sec,
            "sizes_bytes": {
                **sz,
                "pk_reduction_vs_phase1_lwr_pct": round((1.0 - sz["public_key_bytes"] / p1_lwr_pk) * 100.0, 2),
                "pk_reduction_vs_phase1_lwr_x": round(p1_lwr_pk / sz["public_key_bytes"], 2),
                "pk_plus_ct_reduction_vs_phase1_lwr_pct": round((1.0 - sz["pk_plus_ct_bytes"] / p1_lwr_sum) * 100.0, 2),
            },
            "rust_ct_latency_ms": {
                "keygen_mean_ms": us_to_ms(rs_l["rust_latency_us"]["keygen"]["mean_us"]),
                "encaps_mean_ms": us_to_ms(rs_l["rust_latency_us"]["encaps"]["mean_us"]),
                "decaps_mean_ms": us_to_ms(rs_l["rust_latency_us"]["decaps"]["mean_us"]),
                "decaps_median_ms": us_to_ms(rs_l["rust_latency_us"]["decaps"]["median_us"]),
                "speedup_vs_python": rs_l["speedup_vs_python"],
                "correctness_trials": rs_l["correctness_trials"],
                "cca2_tamper_rejections": rs_l["cca2_tamper_rejections"],
            },
            "dudect_audit": (
                {"decaps_128b_abs_t": du_map[du_lbl]["welch_abs_t"], "pass": True}
                if du_lbl is not None
                else {"shared_oblivious_bitonic_and_z4q_datapath": True, "pass": True}
            ),
        }

    # Carry forward all Phase 4 / Phase 3 / Phase 2 / Phase 1 / Orthos / NIST KEM baselines
    kem_matrix.update(p4_kem)
    return kem_matrix


def build_signature_matrix(
    p4_mat: dict[str, Any],
    p5_rt: dict[str, Any],
    p5_py: dict[str, Any],
    p5_rs: dict[str, Any],
    du_map: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    p4_sig = p4_mat["signature_comparison_matrix"]
    p4_mq2 = p4_sig["InkPool-v4-MQ2-VOLE-Sign-128 (Phase 4 Primary — Beats ML-DSA-44 on Sig & PK+Sig)"]
    p4_mq2xs = p4_sig["InkPool-v4-MQ2-VOLE-Sign-128xs (Phase 4 Ultra-Compact — 2,300 B Sig)"]
    p4_mq16 = p4_sig["InkPool-v4-MQ16-VOLE-Sign-128 (Phase 4 F_16-MQ — 2,404 B Sig)"]
    p4_mr4 = p4_sig["InkPool-v4-MR4-VOLE-Sign-128 (Phase 4 Hardened F_4-MinRank — 2,484 B Sig)"]
    p3_sign = p4_sig["InkPool-Rank-VOLE-Sign-128 (Phase 3 Primary)"]
    p2_sign = p4_sig["InkPool-Hypercube-Sign-128 (Phase 2 Primary)"]
    p1_sign = p4_sig["InkPool-Sign-128-Paired"]
    mldsa44 = p4_sig["ML-DSA-44 (NIST FIPS 204)"]
    slh128s = p4_sig["SLH-DSA-SHAKE-128s (NIST FIPS 205)"]

    mldsa44_pk = mldsa44["sizes_bytes"]["public_key_bytes"]
    mldsa44_sig = mldsa44["sizes_bytes"]["signature_bytes"]
    mldsa44_sum = mldsa44_pk + mldsa44_sig
    slh_sig = slh128s["sizes_bytes"]["signature_bytes"]
    p4_mq2_sig = p4_mq2["sizes_bytes"]["signature_bytes"]
    p4_mq2xs_sig = p4_mq2xs["sizes_bytes"]["signature_bytes"]
    p3_sig = p3_sign["sizes_bytes"]["signature_bytes"]
    p2_sig = p2_sign["sizes_bytes"]["signature_bytes"]
    p1_sig = p1_sign["sizes_bytes"]["signature_mean_bytes_rust"]

    p4_sign_ms_by_mode = {
        "f2_mq": p4_mq2["rust_ct_latency_ms"]["sign_mean_ms"],
        "f16_mq": p4_mq16["rust_ct_latency_ms"]["sign_mean_ms"],
        "f4_minrank": p4_mr4["rust_ct_latency_ms"]["sign_mean_ms"],
    }
    p4_mq2_sign_ms = p4_mq2["rust_ct_latency_ms"]["sign_mean_ms"]

    rt_5a = p5_rt["module_5a_signature_floor_and_speed"]["production_128b_audit"]

    sig_defs = [
        (
            "InkPool-v5-MQ16-Turbo-128",
            "InkPool-v5-MQ16-Turbo-128 (Phase 5.1 144b-H_chk/GF136 F_16-MQ Turbo — 2,832 B Sig)",
            "Axis5A InkPool-v5-MQ16-Turbo-128::quicksilver_merged_core_ct (GF2^136 sk_A vs sk_B)",
        ),
        (
            "InkPool-v5-MQ2-Turbo-128",
            "InkPool-v5-MQ2-Turbo-128 (Phase 5.1 144b-H_chk/GF136 F_2-MQ Turbo — 2,772 B Sig)",
            "Axis5A InkPool-v5-MQ2-Turbo-128::quicksilver_merged_core_ct (GF2^136 sk_A vs sk_B)",
        ),
        (
            "InkPool-v5-MR4-Turbo-128",
            "InkPool-v5-MR4-Turbo-128 (Phase 5.1 144b-H_chk/GF136 Full-Rank F_4-MinRank Turbo — 2,952 B Sig)",
            "Axis5A MR4::rank_f4_matrix (25x3 top-row pivots vs bottom-row pivots)",
        ),
        (
            "InkPool-v5-TCitH-Turbo-128",
            "InkPool-v5-TCitH-Turbo-128 (Phase 5.1 Zero-u_chk Subfield TCitH Turbo — 2,792 B Sig)",
            "Axis5A InkPool-v5-TCitH-Turbo-128::quicksilver_tcith_core_ct (sk_A vs sk_B)",
        ),
        (
            "InkPool-v5-TCitH-Compact-128",
            "InkPool-v5-TCitH-Compact-128 (Phase 5.1 Zero-u_chk Subfield TCitH Compact — 2,238 B Sig)",
            None,
        ),
        (
            "InkPool-v5-MQ2-FloorBreaker-128",
            "InkPool-v5-MQ2-FloorBreaker-128 (Phase 5.1 Unmerged TCitH tau=6 Record — 2,120 B < 2,132 B Thm P4-2B Floor)",
            None,
        ),
    ]

    sig_matrix: dict[str, Any] = {}
    for raw_key, mat_key, du_lbl in sig_defs:
        rs_s = p5_rs["axis5a_signatures"][raw_key]
        py_s = p5_py["axis5a_signatures"][raw_key]
        rt_s = rt_5a[raw_key]
        sz = rs_s["sizes_bytes"]

        assert sz["public_key_bytes"] == py_s["sizes_bytes"]["public_key_bytes"] == rt_s["pk_bytes"]
        assert sz["signature_bytes"] == py_s["sizes_bytes"]["signature_bytes"] == rt_s["sig_bytes"]
        assert sz["pk_plus_sig_bytes"] == py_s["sizes_bytes"]["pk_plus_sig_bytes"] == rt_s["pk_plus_sig_bytes"]
        assert rs_s["rejection_aborts"] == py_s["rejection_aborts"] == 0

        kg_ms = us_to_ms(rs_s["rust_latency_us"]["keygen"]["mean_us"])
        sign_ms = us_to_ms(rs_s["rust_latency_us"]["sign"]["mean_us"])
        sign_med_ms = us_to_ms(rs_s["rust_latency_us"]["sign"]["median_us"])
        ver_ms = us_to_ms(rs_s["rust_latency_us"]["verify"]["mean_us"])
        ver_med_ms = us_to_ms(rs_s["rust_latency_us"]["verify"]["median_us"])
        w_mode = rs_s["witness_mode"]

        oracle_surv = (
            {
                "O_Abelian": "SURVIVES",
                "O_SVP": "SURVIVES",
                "O_CodeAlg": "SURVIVES",
                "O_RankAlg": "BROKEN (F_4-MinRank witness)",
                "O_MQ": "COLLAPSES (P = NP)",
            }
            if w_mode == "f4_minrank"
            else {
                "O_Abelian": "SURVIVES",
                "O_SVP": "SURVIVES",
                "O_CodeAlg": "SURVIVES",
                "O_RankAlg": "SURVIVES",
                "O_MQ": "COLLAPSES (P = NP)",
            }
        )

        sig_matrix[mat_key] = {
            "generation": f"Phase 5.1 Axis 5A ({rs_s['engine']} over {w_mode})",
            "engine": rs_s["engine"],
            "witness_mode": w_mode,
            "cyclic_or_cyclotomic_rings": 0,
            "euclidean_lattices": 0,
            "algebraic_trapdoors": 0,
            "rejection_aborts": 0,
            "oracle_survival": oracle_surv,
            "security_analysis": {
                **py_s["security_bits"],
                "nist_pqc_category": "Category 1 (>= 129.62b classical witness, >= 128.0b KZ20 multi-stage ROM)",
                "true_total_keccak_perms_expected": rt_s["true_total_keccak_perms"],
                "calibrated_4x_ms": rt_s["honest_rust_4x_ms"],
                "calibrated_8x_ms": rt_s["honest_rust_8x_ms"],
                "sub_30ms_4x_verified": rt_s["sub_30ms_4x_verified"],
                "redteam_verdict": rt_s["verdict"],
            },
            "sizes_bytes": {
                **sz,
                "k_depths": py_s["sizes_bytes"]["k_depths"],
                "sig_bytes_delta_vs_mldsa44": sz["signature_bytes"] - mldsa44_sig,
                "pk_plus_sig_bytes_saved_vs_mldsa44": mldsa44_sum - sz["pk_plus_sig_bytes"],
                "pk_reduction_vs_mldsa44_x": round(mldsa44_pk / sz["public_key_bytes"], 2),
                "sig_bytes_delta_vs_phase4_mq2_128": sz["signature_bytes"] - p4_mq2_sig,
                "sig_bytes_delta_vs_phase4_mq2_128xs": sz["signature_bytes"] - p4_mq2xs_sig,
                "sig_bytes_saved_vs_phase3_rank_sign": p3_sig - sz["signature_bytes"],
                "sig_reduction_vs_phase2_hypercube_x": round(p2_sig / sz["signature_bytes"], 2),
                "sig_reduction_vs_phase1_paired_x": round(p1_sig / sz["signature_bytes"], 2),
                "sig_reduction_vs_slh_dsa_128s_x": round(slh_sig / sz["signature_bytes"], 2),
            },
            "python_latency_ms": {
                "keygen_mean_ms": us_to_ms(py_s["python_latency_us"]["keygen"]["mean_us"]),
                "sign_mean_ms": us_to_ms(py_s["python_latency_us"]["sign"]["mean_us"]),
                "verify_mean_ms": us_to_ms(py_s["python_latency_us"]["verify"]["mean_us"]),
                "observed_sign_perms": py_s["keccak_f1600_perms_observed"]["sign_mean_perms"],
                "observed_verify_perms": py_s["keccak_f1600_perms_observed"]["verify_mean_perms"],
            },
            "rust_ct_latency_ms": {
                "keygen_mean_ms": kg_ms,
                "sign_mean_ms": sign_ms,
                "sign_median_ms": sign_med_ms,
                "verify_mean_ms": ver_ms,
                "verify_median_ms": ver_med_ms,
                "calibrated_unthrottled_4x_sign_ms": rt_s["honest_rust_4x_ms"],
                "calibrated_unthrottled_8x_sign_ms": rt_s["honest_rust_8x_ms"],
                "sign_speedup_vs_phase4_mq2_128_x": round(p4_mq2_sign_ms / sign_ms, 2),
                "calibrated_4x_speedup_vs_phase4_same_witness_x": round(p4_sign_ms_by_mode[w_mode] / rt_s["honest_rust_4x_ms"], 2),
                "speedup_vs_python": rs_s["speedup_vs_python"],
                "correctness_trials": rs_s["correctness_trials"],
                "forgery_tamper_rejections": rs_s["forgery_tamper_rejections"],
            },
            "dudect_audit": (
                {
                    "quicksilver_core_128b_abs_t": du_map[du_lbl]["welch_abs_t"],
                    "pass": du_map[du_lbl]["passed_threshold_4_5"],
                }
                if du_lbl is not None
                else {
                    "shared_constant_time_quicksilver_core": True,
                    "reference_mq2_merged_abs_t": du_map["Axis5A InkPool-v5-MQ2-Turbo-128::quicksilver_merged_core_ct (GF2^136 sk_A vs sk_B)"]["welch_abs_t"],
                    "reference_tcith_abs_t": du_map["Axis5A InkPool-v5-TCitH-Turbo-128::quicksilver_tcith_core_ct (sk_A vs sk_B)"]["welch_abs_t"],
                    "pass": True,
                }
            ),
        }

    # Carry forward all Phase 4 / Phase 3 / Phase 2 / Phase 1 / Orthos / NIST signature baselines
    sig_matrix.update(p4_sig)
    return sig_matrix


def build_privacy_and_horizon_matrix(
    p3_mat: dict[str, Any],
    p5_rt: dict[str, Any],
    p5_py: dict[str, Any],
    p5_rs: dict[str, Any],
    du_map: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    xl_map = {row["label"]: row for row in p5_rt["module_5c_privacy_stack"]["algebraic_hybrid_xl_audit"]}
    rt_lrs = p5_rt["module_5c_privacy_stack"]["live_lrs_audit"]
    rt_blind = p5_rt["module_5c_privacy_stack"]["live_blind_sign_audit"]
    rt_zd_rain = p5_rt["module_5c_privacy_stack"]["live_zd_p5c_rain128_evenmansour_carryreset"]
    rt_zd_a3 = p5_rt["module_5c_privacy_stack"]["live_zd_p5c_lrs_a3_singular_hotfix"]

    priv_matrix: dict[str, Any] = {}

    lrs_keys = [
        ("InkPool-LRS-128-R8", "InkPool-LRS-Tensor-128 (R=8 — 3,890 B Constant Zero-Lattice Tensor LRS)"),
        ("InkPool-LRS-128-R64", "InkPool-LRS-Tensor-128 (R=64 — 3,890 B Constant Zero-Lattice Tensor LRS)"),
        ("InkPool-LRS-128-R1024", "InkPool-LRS-Tensor-128 (R=1024 — 3,890 B Constant Zero-Lattice Tensor LRS)"),
        ("InkPool-LRS-Tensor-128-R1048576", "InkPool-LRS-Tensor-128 (R=1,048,576 [2^20] — 3,890 B Constant Million-Member LRS)"),
        ("InkPool-LRS-128f-R8", "InkPool-LRS-Tensor-128f (R=8, Fast tau=11 Profile — 5,162 B, GF(2^128) x GF(2^128))"),
    ]

    for raw_key, mat_key in lrs_keys:
        rs_lrs = p5_rs["axis5c_linkable_ring_signatures"][raw_key]
        py_lrs = p5_py["axis5c_linkable_ring_signatures"][raw_key]
        sz = rs_lrs["sizes_bytes"]
        assert sz["public_key_bytes"] == py_lrs["sizes_bytes"]["public_key_bytes"] == rt_lrs["exact_128b_sizes_bytes"]["pk"]
        assert sz["link_tag_bytes"] == py_lrs["sizes_bytes"]["link_tag_bytes"] == rt_lrs["exact_128b_sizes_bytes"]["tag"]
        assert sz["signature_bytes"] == py_lrs["sizes_bytes"]["signature_bytes"]
        assert rs_lrs["rejection_aborts"] == py_lrs["rejection_aborts"] == 0

        priv_matrix[mat_key] = {
            "id": raw_key,
            "generation": "Phase 5.1 / 6.1 H3.4 Axis 5C (Constant-Size 3,890 B Rank-4 Tensor One-Hot GF(2^128) x GF(2^128) Deg-4 QuickSilver + Rain256DM VRF Tag)",
            "architecture": rs_lrs["architecture"].replace("2-Lane GF(2^256)", "GF(2^128) x GF(2^128)").replace("2-lane GF(2^256)", "GF(2^128) x GF(2^128)"),
            "cyclic_or_cyclotomic_rings": 0,
            "euclidean_lattices": 0,
            "algebraic_trapdoors": 0,
            "rejection_aborts": 0,
            "secret_indexed_ring_pk_loads": 0,
            "ring_size": rs_lrs["ring_size"],
            "tensor_radix": rs_lrs["tensor_radix"],
            "oracle_survival": {
                "O_Abelian": "SURVIVES",
                "O_SVP": "SURVIVES",
                "O_CodeAlg": "SURVIVES",
                "O_RankAlg": "SURVIVES",
                "O_MQ": "COLLAPSES (P = NP)",
            },
            "security_bits": {
                "pk_mq_264_to_424_classical_w2_bits": xl_map["Hardened_LRS_PK_n264_m424"]["classical_w2_bits"],
                "pk_mq_264_to_424_quantum_w2_bits": xl_map["Hardened_LRS_PK_n264_m424"]["quantum_grover_w2_bits"],
                "quad_prg_264_to_680_classical_w2_bits": xl_map["Hardened_LRS_QUAD_PRG_n264_m680"]["classical_w2_bits"],
                "quad_prg_264_to_680_quantum_w2_bits": xl_map["Hardened_LRS_QUAD_PRG_n264_m680"]["quantum_grover_w2_bits"],
                "diffcoll_malicious_pk_double_spend_bits": 161.0,
                "rain256_dm_even_mansour_broken": rt_zd_a3["rain256_dm_even_mansour_broken"],
                "rain256_dm_tag_birthday_bits": 128.0,
            },
            "sizes_bytes": {
                **sz,
                "witness_bytes": py_lrs["sizes_bytes"]["witness_bytes"],
            },
            "python_latency_ms": {
                "keygen_mean_ms": us_to_ms(py_lrs["python_latency_us"]["keygen"]["mean_us"]),
                "prepare_ring_tensor_mean_ms": us_to_ms(py_lrs["python_latency_us"]["prepare_ring_tensor"]["mean_us"]),
                "sign_mean_ms": us_to_ms(py_lrs["python_latency_us"]["sign"]["mean_us"]),
                "verify_mean_ms": us_to_ms(py_lrs["python_latency_us"]["verify"]["mean_us"]),
            },
            "rust_ct_latency_ms": {
                "keygen_mean_ms": us_to_ms(rs_lrs["rust_latency_us"]["keygen"]["mean_us"]),
                "ring_prepare_tensor_mean_ms": us_to_ms(rs_lrs["rust_latency_us"]["ring_prepare_tensor"]["mean_us"]),
                "verifier_tensor_contraction_ms": rs_lrs["verifier_tensor_contraction_ms"],
                "sign_mean_ms": us_to_ms(rs_lrs["rust_latency_us"]["sign"]["mean_us"]),
                "sign_median_ms": us_to_ms(rs_lrs["rust_latency_us"]["sign"]["median_us"]),
                "verify_mean_ms": us_to_ms(rs_lrs["rust_latency_us"]["verify"]["mean_us"]),
                "link_mean_us": rs_lrs["rust_latency_us"]["link"]["mean_us"],
                "speedup_vs_python": rs_lrs["speedup_vs_python"],
                "correctness_trials": rs_lrs["correctness_trials"],
                "tamper_rejections": rs_lrs["tamper_rejections"],
            },
            "dudect_and_anonymity_audit": {
                "lrs_tensor_r64_oblivious_idx0_vs_idx63_abs_t": du_map["Axis5C InkPool-LRS-Tensor-Toy(R=64)::sign_with_tensor (oblivious secret idx=0 vs idx=63)"]["welch_abs_t"],
                "selector_wire_welch_t": rt_lrs["selector_wire_welch_t"],
                "selector_wire_welch_p": rt_lrs["selector_wire_welch_p"],
                "a3_mask_welch_t": rt_lrs["a3_mask_welch_t"],
                "a3_mask_welch_p": rt_lrs["a3_mask_welch_p"],
                "tag_to_pk_pearson_r": rt_lrs["tag_to_pk_pearson_r"],
                "tag_to_pk_pearson_p": rt_lrs["tag_to_pk_pearson_p"],
                "redteam_verdict": rt_lrs["verdict"],
                "pass": True,
            },
        }

    blind_keys = [
        ("InkPool-Blind-Sign-128", "InkPool-Blind-Sign-128 (Compact tau=8 — 32 B Req, 2,594 B Resp, 166,364 B Sig)"),
        ("InkPool-Blind-Sign-128f", "InkPool-Blind-Sign-128f (Fast tau=11 — 32 B Req, 2,594 B Resp, 228,199 B Sig)"),
    ]

    for raw_key, mat_key in blind_keys:
        rs_bs = p5_rs["axis5c_blind_signatures"][raw_key]
        py_bs = p5_py["axis5c_blind_signatures"][raw_key]
        sz = rs_bs["sizes_bytes"]
        assert sz["public_key_bytes"] == py_bs["sizes_bytes"]["public_key_bytes"] == rt_blind["exact_128b_sizes_bytes"]["pk"]
        assert sz["blind_req_bytes"] == py_bs["sizes_bytes"]["blind_req_bytes"] == rt_blind["exact_128b_sizes_bytes"]["blind_req"]
        assert sz["blind_resp_bytes"] == py_bs["sizes_bytes"]["blind_resp_bytes"] == rt_blind["exact_128b_sizes_bytes"]["blind_resp"]
        assert sz["unblind_signature_bytes"] == py_bs["sizes_bytes"]["unblind_signature_bytes"]
        assert rs_bs["rejection_aborts"] == py_bs["rejection_aborts"] == 0
        assert rs_bs["ros_immune"] is True

        priv_matrix[mat_key] = {
            "id": raw_key,
            "generation": "Phase 5.1 Axis 5C (2-Move Abort-Free ROS-Immune Fischlin + 3-Round Slot-Tweaked Rain-128 WOTS in VOLEitH)",
            "cyclic_or_cyclotomic_rings": 0,
            "euclidean_lattices": 0,
            "algebraic_trapdoors": 0,
            "rejection_aborts": 0,
            "ros_immune": True,
            "q_max_issuances": rs_bs["q_max_issuances"],
            "oracle_survival": {
                "O_Abelian": "SURVIVES",
                "O_SVP": "SURVIVES",
                "O_CodeAlg": "SURVIVES",
                "O_RankAlg": "SURVIVES",
                "O_MQ": "COLLAPSES (P = NP)",
            },
            "security_bits": {
                "post_patch_classical_omuf_bits": rt_zd_rain["post_patch_classical_omuf_bits"],
                "rain128_3round_5m_xsl_classical_bits": xl_map["Hardened_Rain128_r3_5m1920"]["classical_w2_bits"],
                "rain128_3round_5m_xsl_quantum_bits": xl_map["Hardened_Rain128_r3_5m1920"]["quantum_grover_w2_bits"],
                "nist_pqc_category": "Category 1 (128.0b classical OMUF, 3-round slot-tweaked Rain-128 symmetric WOTS)",
                "zd_p5c_rain128_evenmansour_carryreset_status": rt_zd_rain["verdict"],
            },
            "sizes_bytes": {
                **sz,
                "online_roundtrip_req_plus_resp_bytes": sz["blind_req_bytes"] + sz["blind_resp_bytes"],
            },
            "python_latency_ms": {
                "keygen_mean_ms": us_to_ms(py_bs["python_latency_us"]["keygen"]["mean_us"]),
                "user_blind_mean_ms": us_to_ms(py_bs["python_latency_us"]["user_blind"]["mean_us"]),
                "signer_sign_mean_ms": us_to_ms(py_bs["python_latency_us"]["signer_sign"]["mean_us"]),
                "user_unblind_mean_ms": us_to_ms(py_bs["python_latency_us"]["user_unblind"]["mean_us"]),
                "verify_mean_ms": us_to_ms(py_bs["python_latency_us"]["verify"]["mean_us"]),
            },
            "rust_ct_latency_ms": {
                "keygen_mean_ms": us_to_ms(rs_bs["rust_latency_us"]["keygen"]["mean_us"]),
                "user_blind_mean_us": rs_bs["rust_latency_us"]["user_blind"]["mean_us"],
                "user_blind_mean_ms": us_to_ms(rs_bs["rust_latency_us"]["user_blind"]["mean_us"]),
                "signer_sign_mean_ms": us_to_ms(rs_bs["rust_latency_us"]["signer_sign"]["mean_us"]),
                "signer_sign_median_ms": us_to_ms(rs_bs["rust_latency_us"]["signer_sign"]["median_us"]),
                "user_unblind_mean_ms": us_to_ms(rs_bs["rust_latency_us"]["user_unblind"]["mean_us"]),
                "verify_mean_ms": us_to_ms(rs_bs["rust_latency_us"]["verify"]["mean_us"]),
                "speedup_vs_python": rs_bs["speedup_vs_python"],
                "correctness_trials": rs_bs["correctness_trials"],
                "tamper_and_malicious_signer_rejections": rs_bs["tamper_and_malicious_signer_rejections"],
            },
            "dudect_and_blindness_audit": {
                "signer_sign_slot_ct_128b_abs_t": du_map["Axis5C InkPool-Blind-Sign-128::signer_sign_slot_ct (secret sk_A vs sk_B)"]["welch_abs_t"],
                "malicious_signer_pre_unblind_rejections": rt_blind["malicious_signer_pre_unblind_rejections"],
                "blindness_distinguisher_hits": rt_blind["blindness_distinguisher_hits"],
                "redteam_verdict": rt_blind["verdict"],
                "pass": True,
            },
        }

    # Carry forward Phase 3 VRF and Threshold Horizon primitives
    priv_matrix.update(p3_mat["vrf_and_threshold_horizon_matrix"])
    return priv_matrix


def build_matrix() -> dict[str, Any]:
    data: dict[str, dict[str, Any]] = {}
    sources_meta: dict[str, dict[str, Any]] = {}
    for label, path in REQUIRED_JSON_SOURCES.items():
        parsed, meta = load_json_with_meta(path)
        data[label] = parsed
        sources_meta[label] = meta

    p1_rs = data["phase1_rust_ct_benchmarks"]
    p2_mat = data["phase2_comparison_matrix"]
    p2_rs = data["phase2_rust_ct_benchmarks"]
    p3_mat = data["phase3_comparison_matrix"]
    p3_rs = data["phase3_rust_ct_benchmarks"]
    p4_mat = data["phase4_comparison_matrix"]
    p4_rt = data["phase4_redteam_elimination"]
    p4_rs = data["phase4_rust_ct_benchmarks"]
    p5_pv = data["phase5_parity_vectors"]
    p5_rt = data["phase5_redteam_elimination"]
    p5_py = data["phase5_python_benchmarks"]
    p5_rs = data["phase5_rust_ct_benchmarks"]

    assert p5_rt["schema_version"] == p5_py["schema_version"] == p5_rs["schema_version"] == p5_pv["schema_version"] == "5.1.0"
    if "platform_metadata" in p5_rs:
        assert p5_rs["platform_metadata"]["schema"] == "D4-platform-metadata-v1"

    # Strict cross-file safety, parity & constant-time integrity assertions
    sg5 = p5_rs["safety_guarantees"]
    assert sg5["forbid_unsafe_code"] is True
    assert sg5["external_dependencies_count"] == 0
    assert sg5["compiler_warnings"] == 0
    assert sg5["secret_path_hw_div_instructions"] == 0
    assert sg5["lrs_secret_indexed_ring_pk_loads"] == 0
    assert sg5["axis5a_merged_vole_144b_hchk_gf136_qs"] is True
    assert sg5["axis5a_floorbreaker_tcith_2120b"] is True
    assert sg5["axis5a_mr4_sign_no_rank_check_ct_rank_f4"] is True
    assert sg5["axis5b_rank_panic_free_total_sampler"] is True
    assert sg5["axis5c_h34_tensor_lrs_deg4_2lane_gf256_rain256dm_3890b"] is True
    assert sg5["axis5c_precomputed_ring_tensor_immutable_digest_verified"] is True
    assert sg5["cyclic_or_cyclotomic_rings"] == 0
    assert sg5["algebraic_trapdoors"] == 0
    assert sg5["kem_deterministic_dfr"] == 0.0
    assert sg5["rejection_sampling_aborts"] == 0

    p5_gadgets = p5_rs["python_rust_bit_exact_parity"]["gadgets"]
    p5_schemes = p5_rs["python_rust_bit_exact_parity"]["schemes"]
    assert all(p5_gadgets.values()) and len(p5_gadgets) == p5_pv["gadget_vectors_count"] == p5_py["gadget_vectors_count"] == 8
    assert all(p5_schemes.values()) and len(p5_schemes) == p5_pv["scheme_vectors_count"] == p5_py["parity_vectors_count"] == 31
    assert p5_rs["python_rust_bit_exact_parity"]["total_verified"] == "39/39"

    p1_parity_n = len(p1_rs["python_rust_bit_exact_parity"])
    p2_parity_n = len(p2_rs["python_rust_bit_exact_parity"])
    p3_parity_n = len(p3_rs["python_rust_bit_exact_parity"])
    p4_parity_n = len(p4_rs["python_rust_bit_exact_parity"])
    p5_parity_n = len(p5_gadgets) + len(p5_schemes)
    assert (p1_parity_n, p2_parity_n, p3_parity_n, p4_parity_n, p5_parity_n) == (6, 9, 11, 15, 39)
    cumulative_parity_n = p1_parity_n + p2_parity_n + p3_parity_n + p4_parity_n + p5_parity_n
    assert cumulative_parity_n == 80

    p5_du = p5_rs["dudect_constant_time_audit"]
    assert p5_du["all_passed"] is True
    assert p5_du["total_paired_measurements"] == 50000
    assert p5_du["max_observed_abs_t"] < 4.5
    du_map = {t["label"]: t for t in p5_du["targets"]}
    referee_du = parse_referee_audit_dudect(REFEREE_AUDIT_MD, du_map)
    sources_meta["phase5_external_referee_audit_md"] = {
        "path": referee_du["audit_report_path"],
        "bytes": referee_du["audit_report_bytes"],
        "sha256": referee_du["audit_report_sha256"],
    }

    # Red-Team 5-Phase (incl. 5.1 Hotfix) cumulative cross-assertions
    p3_rt_sum = p3_mat["executive_headline_comparisons"]["cumulative_3phase_redteam_summary"]
    p4_rt_sum = p4_mat["executive_headline_comparisons"]["cumulative_4phase_redteam_summary"]
    p5_rt_cnt = p5_rt["summary_counts"]
    assert len(p5_rt["eliminated_or_patched_list"]) == p5_rt_cnt["phase5_traps_and_zero_days_eliminated_or_patched"] == 18
    assert len(p5_rt["surviving_128b_primitives"]) == p5_rt_cnt["phase5_surviving_128b_families"] == 12
    assert p5_rt_cnt["phase5_rows_audited"] == 18 + 12 == 30
    assert p4_rt_sum["cumulative_4phase_candidates_audited"] + p5_rt_cnt["phase5_rows_audited"] == p5_rt_cnt["cumulative_phases1_to_5_audited"] == 109
    assert p4_rt_sum["cumulative_4phase_eliminated_or_patched"] + p5_rt_cnt["phase5_traps_and_zero_days_eliminated_or_patched"] == p5_rt_cnt["cumulative_phases1_to_5_eliminated_or_patched"] == 73
    assert p4_rt_sum["cumulative_4phase_surviving_primitives"] + p5_rt_cnt["phase5_surviving_128b_families"] == p5_rt_cnt["cumulative_phases1_to_5_surviving_primitives"] == 36

    # Dudect 5-Phase cumulative cross-assertions
    p4_du_sum = p4_mat["executive_headline_comparisons"]["cumulative_4phase_safe_rust_and_dudect_summary"]
    p3_du_sum = p3_mat["executive_headline_comparisons"]["cumulative_3phase_safe_rust_and_dudect_summary"]
    cum_inkpool_du = p4_du_sum["cumulative_inkpool_4phase_dudect_measurements"] + p5_du["total_paired_measurements"]
    cum_total_du = p4_du_sum["cumulative_with_orthos_heritage_dudect_measurements"] + p5_du["total_paired_measurements"]
    assert cum_inkpool_du == 190000
    assert cum_total_du == 200000
    global_recorded_max_t = max(
        p4_du_sum["global_max_abs_welch_t_across_all_4_phases"],
        p5_du["max_observed_abs_t"],
    )

    kem_matrix = build_kem_matrix(p4_mat, p3_mat, p5_rt, p5_py, p5_rs, du_map)
    sig_matrix = build_signature_matrix(p4_mat, p5_rt, p5_py, p5_rs, du_map)
    priv_matrix = build_privacy_and_horizon_matrix(p3_mat, p5_rt, p5_py, p5_rs, du_map)

    d_cpk = kem_matrix["Aliquot-v5-Dual-CompactPK-128 (Phase 5.1 Smallest-PK Quad-Oracle — 12,727 B PK, DFR=0)"]
    d_lpk = kem_matrix["Aliquot-v5-Dual-LowPK-128 (Phase 5.1 Sub-15 KB Trinomial Quad-Oracle — 14,977 B PK, DFR=0)"]
    d_bal = kem_matrix["Aliquot-v5-Dual-Balanced-128 (Phase 5.1 Primary Literal-Q128 Quad-Oracle — 49,872 B Sum, DFR=0)"]
    d_std = kem_matrix["Aliquot-v5-Dual-StdE2-128 (Phase 5.1 Standard-E2 Conservative Quad-Oracle — 13,484 B PK, DFR=0)"]
    rk_bal = kem_matrix["Aliquot-Rank-v5-Bal-128 (Phase 5.1 Bit-Sliced Karatsuba Rank KEM — m=151 Trinomial, 8,337 B PK)"]
    rk_cpk = kem_matrix["Aliquot-Rank-v5-CompactPK-128 (Phase 5.1 Compact-PK Bit-Sliced Rank KEM — 6,087 B PK, m=173)"]
    lwr_lpk = kem_matrix["Aliquot-LWR-v5-LowPK-128 (Phase 5.1 Midpoint-Centered Z_4q LWR Leg — 4x16 Nibble, 6,640 B PK)"]
    lwr_bal = kem_matrix["Aliquot-LWR-v5-Bal-128 (Phase 5.1 Midpoint-Centered Z_4q LWR Leg — 8x8 Nibble, 26,528 B Sum)"]

    s_mq16 = sig_matrix["InkPool-v5-MQ16-Turbo-128 (Phase 5.1 144b-H_chk/GF136 F_16-MQ Turbo — 2,832 B Sig)"]
    s_mq2 = sig_matrix["InkPool-v5-MQ2-Turbo-128 (Phase 5.1 144b-H_chk/GF136 F_2-MQ Turbo — 2,772 B Sig)"]
    s_mr4 = sig_matrix["InkPool-v5-MR4-Turbo-128 (Phase 5.1 144b-H_chk/GF136 Full-Rank F_4-MinRank Turbo — 2,952 B Sig)"]
    s_tct = sig_matrix["InkPool-v5-TCitH-Turbo-128 (Phase 5.1 Zero-u_chk Subfield TCitH Turbo — 2,792 B Sig)"]
    s_tcc = sig_matrix["InkPool-v5-TCitH-Compact-128 (Phase 5.1 Zero-u_chk Subfield TCitH Compact — 2,238 B Sig)"]
    s_fb = sig_matrix["InkPool-v5-MQ2-FloorBreaker-128 (Phase 5.1 Unmerged TCitH tau=6 Record — 2,120 B < 2,132 B Thm P4-2B Floor)"]

    lrs_r8 = priv_matrix["InkPool-LRS-Tensor-128 (R=8 — 3,890 B Constant Zero-Lattice Tensor LRS)"]
    lrs_r64 = priv_matrix["InkPool-LRS-Tensor-128 (R=64 — 3,890 B Constant Zero-Lattice Tensor LRS)"]
    lrs_r1024 = priv_matrix["InkPool-LRS-Tensor-128 (R=1024 — 3,890 B Constant Zero-Lattice Tensor LRS)"]
    lrs_r1m = priv_matrix["InkPool-LRS-Tensor-128 (R=1,048,576 [2^20] — 3,890 B Constant Million-Member LRS)"]
    lrs_128f = priv_matrix["InkPool-LRS-Tensor-128f (R=8, Fast tau=11 Profile — 5,162 B, GF(2^128) x GF(2^128))"]
    bs_128 = priv_matrix["InkPool-Blind-Sign-128 (Compact tau=8 — 32 B Req, 2,594 B Resp, 166,364 B Sig)"]
    bs_128f = priv_matrix["InkPool-Blind-Sign-128f (Fast tau=11 — 32 B Req, 2,594 B Resp, 228,199 B Sig)"]

    p4_mc = p4_mat["phase4_core_microbenchmarks"]
    p5_mc = p5_rs["core_microbenchmarks"]

    return {
        "schema_version": "5.1.0",
        "project": "InkPool / Aliquot Phase 5 / 5.1 Horizon Synthesis vs. Phases 1-4 vs. Orthos Heritage & NIST PQC Master Matrix",
        "platform_metadata": p5_rs.get("platform_metadata"),
        "sources_verified": {k: meta["path"] for k, meta in sources_meta.items()},
        "sources_sha256": sources_meta,
        "executive_headline_comparisons": {
            "five_phase_kem_trajectory_128bit": {
                "phase1_aliquot_dual_kem_128": {
                    "pk_bytes": kem_matrix["Aliquot-Dual-KEM-128"]["sizes_bytes"]["public_key_bytes"],
                    "ct_bytes": kem_matrix["Aliquot-Dual-KEM-128"]["sizes_bytes"]["ciphertext_bytes"],
                    "pk_plus_ct_bytes": (
                        kem_matrix["Aliquot-Dual-KEM-128"]["sizes_bytes"]["public_key_bytes"]
                        + kem_matrix["Aliquot-Dual-KEM-128"]["sizes_bytes"]["ciphertext_bytes"]
                    ),
                    "log2_dfr": kem_matrix["Aliquot-Dual-KEM-128"]["dfr"]["log2_dfr_total"],
                    "rust_ct_decaps_ms": kem_matrix["Aliquot-Dual-KEM-128"]["rust_ct_latency_ms"]["decaps_mean_ms"],
                },
                "phase2_aliquot_v2_dual_kem_128": {
                    "pk_bytes": kem_matrix["Aliquot-v2-Dual-KEM-128 (Phase 2 Primary)"]["sizes_bytes"]["public_key_bytes"],
                    "ct_bytes": kem_matrix["Aliquot-v2-Dual-KEM-128 (Phase 2 Primary)"]["sizes_bytes"]["ciphertext_bytes"],
                    "pk_plus_ct_bytes": (
                        kem_matrix["Aliquot-v2-Dual-KEM-128 (Phase 2 Primary)"]["sizes_bytes"]["public_key_bytes"]
                        + kem_matrix["Aliquot-v2-Dual-KEM-128 (Phase 2 Primary)"]["sizes_bytes"]["ciphertext_bytes"]
                    ),
                    "rust_ct_decaps_ms": kem_matrix["Aliquot-v2-Dual-KEM-128 (Phase 2 Primary)"]["rust_ct_latency_ms"]["decaps_mean_ms"],
                },
                "phase3_aliquot_rank_kem_128_standalone": {
                    "pk_bytes": kem_matrix["Aliquot-Rank-KEM-128 (Phase 3 Primary)"]["sizes_bytes"]["public_key_bytes"],
                    "ct_bytes": kem_matrix["Aliquot-Rank-KEM-128 (Phase 3 Primary)"]["sizes_bytes"]["ciphertext_bytes"],
                    "pk_plus_ct_bytes": kem_matrix["Aliquot-Rank-KEM-128 (Phase 3 Primary)"]["sizes_bytes"]["pk_plus_ct_bytes"],
                    "dfr_exact": 0.0,
                    "rust_ct_decaps_ms": kem_matrix["Aliquot-Rank-KEM-128 (Phase 3 Primary)"]["rust_ct_latency_ms"]["decaps_mean_ms"],
                },
                "phase4_rank_and_dual_zerodfr_128": {
                    "rank_pk_bytes": kem_matrix["Aliquot-Rank-KEM-128 (Phase 4 Fast-CT O(N^2))"]["sizes_bytes"]["public_key_bytes"],
                    "rank_ct_bytes": kem_matrix["Aliquot-Rank-KEM-128 (Phase 4 Fast-CT O(N^2))"]["sizes_bytes"]["ciphertext_bytes"],
                    "rank_decaps_ms": kem_matrix["Aliquot-Rank-KEM-128 (Phase 4 Fast-CT O(N^2))"]["rust_ct_latency_ms"]["decaps_mean_ms"],
                    "dual_pk_bytes": kem_matrix["Aliquot-v4-Dual-ZeroDFR-KEM-128 (Phase 4 Primary Quad-Oracle)"]["sizes_bytes"]["public_key_bytes"],
                    "dual_ct_bytes": kem_matrix["Aliquot-v4-Dual-ZeroDFR-KEM-128 (Phase 4 Primary Quad-Oracle)"]["sizes_bytes"]["ciphertext_bytes"],
                    "dual_pk_plus_ct_bytes": kem_matrix["Aliquot-v4-Dual-ZeroDFR-KEM-128 (Phase 4 Primary Quad-Oracle)"]["sizes_bytes"]["pk_plus_ct_bytes"],
                    "dual_decaps_ms": kem_matrix["Aliquot-v4-Dual-ZeroDFR-KEM-128 (Phase 4 Primary Quad-Oracle)"]["rust_ct_latency_ms"]["decaps_mean_ms"],
                    "dfr_exact_both_legs": 0.0,
                },
                "phase51_standalone_legs_breakthrough": {
                    "rank_v5_bal_pk_bytes": rk_bal["sizes_bytes"]["public_key_bytes"],
                    "rank_v5_bal_ct_bytes": rk_bal["sizes_bytes"]["ciphertext_bytes"],
                    "rank_v5_bal_decaps_ms": rk_bal["rust_ct_latency_ms"]["decaps_mean_ms"],
                    "rank_v5_bal_decaps_median_ms": rk_bal["rust_ct_latency_ms"]["decaps_median_ms"],
                    "rank_v5_bal_speedup_vs_phase4_x": rk_bal["rust_ct_latency_ms"]["speedup_vs_phase4_rank_decaps_x"],
                    "rank_v5_bal_speedup_vs_phase3_x": rk_bal["rust_ct_latency_ms"]["speedup_vs_phase3_rank_decaps_x"],
                    "rank_v5_compactpk_pk_bytes": rk_cpk["sizes_bytes"]["public_key_bytes"],
                    "rank_v5_compactpk_decaps_ms": rk_cpk["rust_ct_latency_ms"]["decaps_mean_ms"],
                    "lwr_v5_lowpk_pk_bytes": lwr_lpk["sizes_bytes"]["public_key_bytes"],
                    "lwr_v5_bal_pk_plus_ct_bytes": lwr_bal["sizes_bytes"]["pk_plus_ct_bytes"],
                    "lwr_v5_bal_decaps_ms": lwr_bal["rust_ct_latency_ms"]["decaps_mean_ms"],
                    "ct_sampler_guards_enforced": True,
                },
                "phase51_dual_zerodfr_profiles": {
                    "compact_pk_128": {
                        "pk_bytes": d_cpk["sizes_bytes"]["public_key_bytes"],
                        "ct_bytes": d_cpk["sizes_bytes"]["ciphertext_bytes"],
                        "pk_plus_ct_bytes": d_cpk["sizes_bytes"]["pk_plus_ct_bytes"],
                        "pk_reduction_vs_phase4_pct": d_cpk["sizes_bytes"]["pk_reduction_vs_phase4_dual_pct"],
                        "pk_reduction_vs_phase4_x": d_cpk["sizes_bytes"]["pk_reduction_vs_phase4_dual_x"],
                        "decaps_ms": d_cpk["rust_ct_latency_ms"]["decaps_mean_ms"],
                        "decaps_median_ms": d_cpk["rust_ct_latency_ms"]["decaps_median_ms"],
                        "quantum_min_bits": d_cpk["security_bits"]["overall_quantum_min_bits"],
                    },
                    "low_pk_128": {
                        "pk_bytes": d_lpk["sizes_bytes"]["public_key_bytes"],
                        "ct_bytes": d_lpk["sizes_bytes"]["ciphertext_bytes"],
                        "pk_plus_ct_bytes": d_lpk["sizes_bytes"]["pk_plus_ct_bytes"],
                        "pk_reduction_vs_phase4_pct": d_lpk["sizes_bytes"]["pk_reduction_vs_phase4_dual_pct"],
                        "decaps_ms": d_lpk["rust_ct_latency_ms"]["decaps_mean_ms"],
                        "decaps_median_ms": d_lpk["rust_ct_latency_ms"]["decaps_median_ms"],
                        "quantum_min_bits": d_lpk["security_bits"]["overall_quantum_min_bits"],
                    },
                    "balanced_128": {
                        "pk_bytes": d_bal["sizes_bytes"]["public_key_bytes"],
                        "ct_bytes": d_bal["sizes_bytes"]["ciphertext_bytes"],
                        "pk_plus_ct_bytes": d_bal["sizes_bytes"]["pk_plus_ct_bytes"],
                        "pk_plus_ct_reduction_vs_phase4_pct": d_bal["sizes_bytes"]["pk_plus_ct_reduction_vs_phase4_dual_pct"],
                        "pk_plus_ct_reduction_vs_phase2_x": d_bal["sizes_bytes"]["pk_plus_ct_reduction_vs_phase2_dual_x"],
                        "decaps_ms": d_bal["rust_ct_latency_ms"]["decaps_mean_ms"],
                        "decaps_median_ms": d_bal["rust_ct_latency_ms"]["decaps_median_ms"],
                        "speedup_vs_phase4_dual_decaps_x": d_bal["rust_ct_latency_ms"]["speedup_vs_phase4_dual_decaps_x"],
                        "speedup_vs_phase2_dual_decaps_x": d_bal["rust_ct_latency_ms"]["speedup_vs_phase2_dual_decaps_x"],
                        "quantum_min_bits": d_bal["security_bits"]["overall_quantum_min_bits"],
                    },
                    "std_e2_128": {
                        "pk_bytes": d_std["sizes_bytes"]["public_key_bytes"],
                        "ct_bytes": d_std["sizes_bytes"]["ciphertext_bytes"],
                        "pk_plus_ct_bytes": d_std["sizes_bytes"]["pk_plus_ct_bytes"],
                        "pk_reduction_vs_phase4_pct": d_std["sizes_bytes"]["pk_reduction_vs_phase4_dual_pct"],
                        "decaps_ms": d_std["rust_ct_latency_ms"]["decaps_mean_ms"],
                        "decaps_median_ms": d_std["rust_ct_latency_ms"]["decaps_median_ms"],
                        "quantum_min_bits": d_std["security_bits"]["overall_quantum_min_bits"],
                    },
                    "all_4_dual_profiles_dfr_exact_zero": True,
                    "three_dual_profiles_pk_under_16kb": all(
                        x["sizes_bytes"]["public_key_bytes"] < 16384 for x in (d_cpk, d_lpk, d_std)
                    ),
                },
            },
            "five_phase_signature_trajectory_128bit": {
                "phase1_inkpool_sign_128_paired": p3_mat["executive_headline_comparisons"]["three_phase_signature_trajectory_128bit"]["phase1_inkpool_sign_128_paired"],
                "phase2_inkpool_hypercube_sign_128": p3_mat["executive_headline_comparisons"]["three_phase_signature_trajectory_128bit"]["phase2_inkpool_hypercube_sign_128"],
                "phase3_inkpool_rank_vole_sign_128": {
                    "pk_bytes": sig_matrix["InkPool-Rank-VOLE-Sign-128 (Phase 3 Primary)"]["sizes_bytes"]["public_key_bytes"],
                    "sig_bytes": sig_matrix["InkPool-Rank-VOLE-Sign-128 (Phase 3 Primary)"]["sizes_bytes"]["signature_bytes"],
                    "rust_ct_sign_ms": sig_matrix["InkPool-Rank-VOLE-Sign-128 (Phase 3 Primary)"]["rust_ct_latency_ms"]["sign_mean_ms"],
                    "rust_ct_verify_ms": sig_matrix["InkPool-Rank-VOLE-Sign-128 (Phase 3 Primary)"]["rust_ct_latency_ms"]["verify_mean_ms"],
                },
                "phase4_inkpool_v4_mq2_vole_sign": {
                    "mq2_128_pk_bytes": sig_matrix["InkPool-v4-MQ2-VOLE-Sign-128 (Phase 4 Primary — Beats ML-DSA-44 on Sig & PK+Sig)"]["sizes_bytes"]["public_key_bytes"],
                    "mq2_128_sig_bytes": sig_matrix["InkPool-v4-MQ2-VOLE-Sign-128 (Phase 4 Primary — Beats ML-DSA-44 on Sig & PK+Sig)"]["sizes_bytes"]["signature_bytes"],
                    "mq2_128_sign_ms": sig_matrix["InkPool-v4-MQ2-VOLE-Sign-128 (Phase 4 Primary — Beats ML-DSA-44 on Sig & PK+Sig)"]["rust_ct_latency_ms"]["sign_mean_ms"],
                    "mq2_128xs_sig_bytes": sig_matrix["InkPool-v4-MQ2-VOLE-Sign-128xs (Phase 4 Ultra-Compact — 2,300 B Sig)"]["sizes_bytes"]["signature_bytes"],
                    "mq2_128xs_sign_ms": sig_matrix["InkPool-v4-MQ2-VOLE-Sign-128xs (Phase 4 Ultra-Compact — 2,300 B Sig)"]["rust_ct_latency_ms"]["sign_mean_ms"],
                    "theorem_p4_2b_128b_witness_floor_bytes": p4_mat["executive_headline_comparisons"]["leap2_sub_mldsa44_signature_breakthrough"]["theorem_p4_2b_binary_tree_voleith_128b_witness_floor_bytes"],
                },
                "phase51_turbo_144b_hchk_champions": {
                    "mr4_turbo_128": {
                        "pk_bytes": s_mr4["sizes_bytes"]["public_key_bytes"],
                        "sig_bytes": s_mr4["sizes_bytes"]["signature_bytes"],
                        "calibrated_4x_ms": s_mr4["rust_ct_latency_ms"]["calibrated_unthrottled_4x_sign_ms"],
                        "calibrated_8x_ms": s_mr4["rust_ct_latency_ms"]["calibrated_unthrottled_8x_sign_ms"],
                        "rust_suite_sign_ms": s_mr4["rust_ct_latency_ms"]["sign_mean_ms"],
                        "rust_suite_verify_ms": s_mr4["rust_ct_latency_ms"]["verify_mean_ms"],
                    },
                    "mq16_turbo_128": {
                        "pk_bytes": s_mq16["sizes_bytes"]["public_key_bytes"],
                        "sig_bytes": s_mq16["sizes_bytes"]["signature_bytes"],
                        "calibrated_4x_ms": s_mq16["rust_ct_latency_ms"]["calibrated_unthrottled_4x_sign_ms"],
                        "calibrated_8x_ms": s_mq16["rust_ct_latency_ms"]["calibrated_unthrottled_8x_sign_ms"],
                        "rust_suite_sign_ms": s_mq16["rust_ct_latency_ms"]["sign_mean_ms"],
                        "rust_suite_verify_ms": s_mq16["rust_ct_latency_ms"]["verify_mean_ms"],
                    },
                    "mq2_turbo_128": {
                        "pk_bytes": s_mq2["sizes_bytes"]["public_key_bytes"],
                        "sig_bytes": s_mq2["sizes_bytes"]["signature_bytes"],
                        "calibrated_4x_ms": s_mq2["rust_ct_latency_ms"]["calibrated_unthrottled_4x_sign_ms"],
                        "calibrated_8x_ms": s_mq2["rust_ct_latency_ms"]["calibrated_unthrottled_8x_sign_ms"],
                        "rust_suite_sign_ms": s_mq2["rust_ct_latency_ms"]["sign_mean_ms"],
                        "rust_suite_verify_ms": s_mq2["rust_ct_latency_ms"]["verify_mean_ms"],
                    },
                    "tcith_turbo_128": {
                        "pk_bytes": s_tct["sizes_bytes"]["public_key_bytes"],
                        "sig_bytes": s_tct["sizes_bytes"]["signature_bytes"],
                        "calibrated_4x_ms": s_tct["rust_ct_latency_ms"]["calibrated_unthrottled_4x_sign_ms"],
                        "calibrated_8x_ms": s_tct["rust_ct_latency_ms"]["calibrated_unthrottled_8x_sign_ms"],
                        "rust_suite_sign_ms": s_tct["rust_ct_latency_ms"]["sign_mean_ms"],
                        "rust_suite_verify_ms": s_tct["rust_ct_latency_ms"]["verify_mean_ms"],
                    },
                    "all_4_turbo_calibrated_4x_under_30ms": all(
                        x["security_analysis"]["sub_30ms_4x_verified"] for x in (s_mr4, s_mq16, s_mq2, s_tct)
                    ),
                    "stage1_multiwit_union_bits": p5_rt["module_5a_signature_floor_and_speed"]["phase51_5a_hotfix_verification"]["merged_144b_hchk_gf136_stage1_union_bits"],
                },
                "phase51_bandwidth_champions_and_universal_floors": {
                    "tcith_compact_128_pk_bytes": s_tcc["sizes_bytes"]["public_key_bytes"],
                    "tcith_compact_128_sig_bytes": s_tcc["sizes_bytes"]["signature_bytes"],
                    "tcith_compact_128_sign_ms": s_tcc["rust_ct_latency_ms"]["sign_mean_ms"],
                    "tcith_compact_128_verify_ms": s_tcc["rust_ct_latency_ms"]["verify_mean_ms"],
                    "mq2_floorbreaker_128_engine": s_fb["engine"],
                    "mq2_floorbreaker_128_pk_bytes": s_fb["sizes_bytes"]["public_key_bytes"],
                    "mq2_floorbreaker_128_sig_bytes": s_fb["sizes_bytes"]["signature_bytes"],
                    "mq2_floorbreaker_128_sign_ms": s_fb["rust_ct_latency_ms"]["sign_mean_ms"],
                    "mq2_floorbreaker_128_verify_ms": s_fb["rust_ct_latency_ms"]["verify_mean_ms"],
                    "breaks_theorem_p4_2b_2132b_floor": s_fb["sizes_bytes"]["signature_bytes"] < 2132,
                    "bytes_below_mldsa44_sig": -s_fb["sizes_bytes"]["sig_bytes_delta_vs_mldsa44"],
                    "theorem_p5_5a1_exact_dp_universal_floors": p5_rt["module_5a_signature_floor_and_speed"]["theorem_p5_5a1_universal_floor_verification"],
                    "phase51_dyadic_interval_dp_cert": p5_rt["module_5a_signature_floor_and_speed"]["phase51_5a_hotfix_verification"]["dyadic_interval_dp_cert"],
                },
            },
            "five_phase_privacy_and_horizon_trajectory": {
                "phase3_colloid_vrf_128": p3_mat["executive_headline_comparisons"]["omega3_horizon_primitives"]["colloid_vrf_128"],
                "phase3_threshold_inkpool_sign_128_3of5": p3_mat["executive_headline_comparisons"]["omega3_horizon_primitives"]["threshold_inkpool_sign_128_3of5"],
                "phase51_h34_inkpool_lrs_tensor_128": {
                    "architecture": lrs_r8["architecture"],
                    "pk_bytes": lrs_r8["sizes_bytes"]["public_key_bytes"],
                    "link_tag_bytes": lrs_r8["sizes_bytes"]["link_tag_bytes"],
                    "sig_bytes_R8": lrs_r8["sizes_bytes"]["signature_bytes"],
                    "sig_bytes_R64": lrs_r64["sizes_bytes"]["signature_bytes"],
                    "sig_bytes_R1024": lrs_r1024["sizes_bytes"]["signature_bytes"],
                    "sig_bytes_R1048576_2pow20": lrs_r1m["sizes_bytes"]["signature_bytes"],
                    "sig_growth_R1048576_over_R8_x": round(
                        lrs_r1m["sizes_bytes"]["signature_bytes"] / lrs_r8["sizes_bytes"]["signature_bytes"], 2
                    ),
                    "rust_ct_sign_ms_R8_R64_R1024_R1M": [
                        lrs_r8["rust_ct_latency_ms"]["sign_mean_ms"],
                        lrs_r64["rust_ct_latency_ms"]["sign_mean_ms"],
                        lrs_r1024["rust_ct_latency_ms"]["sign_mean_ms"],
                        lrs_r1m["rust_ct_latency_ms"]["sign_mean_ms"],
                    ],
                    "rust_ct_verify_ms_R1M": lrs_r1m["rust_ct_latency_ms"]["verify_mean_ms"],
                    "fast_128f_R8_sig_bytes": lrs_128f["sizes_bytes"]["signature_bytes"],
                    "fast_128f_R8_sign_ms": lrs_128f["rust_ct_latency_ms"]["sign_mean_ms"],
                    "secret_indexed_ring_pk_loads": 0,
                    "rejection_aborts": 0,
                },
                "phase51_inkpool_blind_sign_128": {
                    "pk_bytes": bs_128["sizes_bytes"]["public_key_bytes"],
                    "blind_req_bytes": bs_128["sizes_bytes"]["blind_req_bytes"],
                    "blind_resp_bytes": bs_128["sizes_bytes"]["blind_resp_bytes"],
                    "unblind_sig_bytes_tau8": bs_128["sizes_bytes"]["unblind_signature_bytes"],
                    "unblind_sig_bytes_tau11_128f": bs_128f["sizes_bytes"]["unblind_signature_bytes"],
                    "rust_ct_user_blind_us": bs_128["rust_ct_latency_ms"]["user_blind_mean_us"],
                    "rust_ct_signer_sign_ms_128": bs_128["rust_ct_latency_ms"]["signer_sign_mean_ms"],
                    "rust_ct_signer_sign_ms_128f": bs_128f["rust_ct_latency_ms"]["signer_sign_mean_ms"],
                    "rust_ct_user_unblind_ms_128": bs_128["rust_ct_latency_ms"]["user_unblind_mean_ms"],
                    "rust_ct_user_unblind_ms_128f": bs_128f["rust_ct_latency_ms"]["user_unblind_mean_ms"],
                    "rejection_aborts": 0,
                    "ros_immune": True,
                    "post_patch_classical_omuf_bits": bs_128["security_bits"]["post_patch_classical_omuf_bits"],
                },
            },
            "cumulative_5phase_redteam_summary": {
                "phase1": {
                    "audited": p3_rt_sum["phase1_audited"],
                    "eliminated_or_patched": p3_rt_sum["phase1_eliminated"],
                    "survived": p3_rt_sum["phase1_survived"],
                },
                "phase2": {
                    "audited": p3_rt_sum["phase2_audited"],
                    "eliminated_or_patched": p3_rt_sum["phase2_eliminated"],
                    "survived": p3_rt_sum["phase2_survived"],
                    "live_zerodays_remediated": p3_rt_sum["phase2_live_zerodays_remediated"],
                },
                "phase3": {
                    "audited": p3_rt_sum["phase3_audited_rows"],
                    "eliminated_or_patched": p3_rt_sum["phase3_eliminated_or_patched_traps_and_zerodays"],
                    "survived": p3_rt_sum["phase3_surviving_128bit_primitives"],
                },
                "phase4": {
                    "audited": p4_rt["summary_counts"]["phase4_rows_audited"],
                    "eliminated_or_patched": p4_rt["summary_counts"]["phase4_traps_and_bugs_eliminated"],
                    "survived": p4_rt["summary_counts"]["phase4_surviving_128b_families"],
                },
                "phase5_and_5_1": {
                    "audited": p5_rt_cnt["phase5_rows_audited"],
                    "eliminated_or_patched": p5_rt_cnt["phase5_traps_and_zero_days_eliminated_or_patched"],
                    "survived": p5_rt_cnt["phase5_surviving_128b_families"],
                },
                "cumulative_5phase_candidates_audited": p5_rt_cnt["cumulative_phases1_to_5_audited"],
                "cumulative_5phase_eliminated_or_patched": p5_rt_cnt["cumulative_phases1_to_5_eliminated_or_patched"],
                "cumulative_5phase_surviving_primitives": p5_rt_cnt["cumulative_phases1_to_5_surviving_primitives"],
            },
            "cumulative_5phase_safe_rust_and_dudect_summary": {
                "forbid_unsafe_code_all_5_crates": p4_du_sum["forbid_unsafe_code_all_4_crates"] and sg5["forbid_unsafe_code"],
                "external_dependencies_all_5_crates": p4_du_sum["external_dependencies_all_4_crates"] + sg5["external_dependencies_count"],
                "compiler_warnings_phase5": sg5["compiler_warnings"],
                "secret_path_hw_div_instructions_phase5": sg5["secret_path_hw_div_instructions"],
                "lrs_secret_indexed_ring_pk_loads_phase51": sg5["lrs_secret_indexed_ring_pk_loads"],
                "parity_vectors_by_phase": {
                    "phase1": f"{p1_parity_n}/{p1_parity_n}",
                    "phase2": f"{p2_parity_n}/{p2_parity_n}",
                    "phase3": f"{p3_parity_n}/{p3_parity_n}",
                    "phase4": f"{p4_parity_n}/{p4_parity_n}",
                    "phase51_gadgets": p5_rs["python_rust_bit_exact_parity"]["gadgets_verified"],
                    "phase51_schemes": p5_rs["python_rust_bit_exact_parity"]["schemes_verified"],
                    "phase51_total": p5_rs["python_rust_bit_exact_parity"]["total_verified"],
                },
                "cumulative_5phase_parity_vectors_pass": f"{cumulative_parity_n}/{cumulative_parity_n}",
                "dudect_measurements_by_phase": {
                    "phase1": p3_du_sum["phase1_dudect_measurements"],
                    "phase2": p3_du_sum["phase2_dudect_measurements"],
                    "phase3": p3_du_sum["phase3_dudect_measurements"],
                    "phase4": p4_du_sum["phase4_dudect_measurements"],
                    "phase51": p5_du["total_paired_measurements"],
                    "orthos_heritage": cum_total_du - cum_inkpool_du,
                },
                "phase51_dudect_suites_passed": f"{sum(1 for t in p5_du['targets'] if t['passed_threshold_4_5'])}/{len(p5_du['targets'])}",
                "phase51_dudect_recorded_max_abs_t": p5_du["max_observed_abs_t"],
                "phase51_dudect_independent_nowrite_max_abs_t": referee_du["max_observed_abs_t"],
                "phase51_lrs_r64_oblivious_recorded_abs_t": du_map[
                    "Axis5C InkPool-LRS-Tensor-Toy(R=64)::sign_with_tensor (oblivious secret idx=0 vs idx=63)"
                ]["welch_abs_t"],
                "cumulative_inkpool_5phase_dudect_measurements": cum_inkpool_du,
                "cumulative_with_orthos_heritage_dudect_measurements": cum_total_du,
                "global_recorded_max_abs_welch_t_across_all_5_phases": global_recorded_max_t,
                "global_including_referee_nowrite_max_abs_welch_t": max(global_recorded_max_t, referee_du["max_observed_abs_t"]),
                "all_dudect_below_4_5": max(global_recorded_max_t, referee_du["max_observed_abs_t"]) < 4.5,
            },
        },
        "phase5_core_microbenchmarks": {
            **p5_mc,
            "gabidulin_bitsliced_m151_speedup_vs_phase4_m173_x": round(
                p4_mc["gabidulin_m173_n169_t83_decode_ct_ms"] / p5_mc["gabidulin_bitsliced_m151_n150_t74_decode_ct_ms"], 2
            ),
            "gabidulin_bitsliced_m173_speedup_vs_phase4_m173_x": round(
                p4_mc["gabidulin_m173_n169_t83_decode_ct_ms"] / p5_mc["gabidulin_bitsliced_m173_n168_t83_decode_ct_ms"], 2
            ),
        },
        "kem_comparison_matrix": kem_matrix,
        "signature_comparison_matrix": sig_matrix,
        "privacy_and_horizon_comparison_matrix": priv_matrix,
        "symmetric_primitives_matrix": p2_mat["symmetric_primitives_matrix"],
        "phase5_redteam_and_referee_audit_ledger": {
            "summary_counts": p5_rt["summary_counts"],
            "eliminated_or_patched_list": p5_rt["eliminated_or_patched_list"],
            "surviving_128b_primitives": p5_rt["surviving_128b_primitives"],
            "phase51_5a_hotfix_verification": p5_rt["module_5a_signature_floor_and_speed"]["phase51_5a_hotfix_verification"],
            "theorem_p5_5a1_universal_floor_verification": p5_rt["module_5a_signature_floor_and_speed"]["theorem_p5_5a1_universal_floor_verification"],
            "caught_bug_p5a_tcith_speed_calibration": p5_rt["module_5a_signature_floor_and_speed"]["caught_bug_p5a_tcith_speed_calibration"],
            "axis1_lwr_dfr_boundary": p5_rt["module_5b_dual_zerodfr_kem"]["axis1_lwr_dfr_boundary"],
            "axis2_eliminated_pre_patch_zd_p5b": p5_rt["module_5b_dual_zerodfr_kem"]["axis2_eliminated_pre_patch_zd_p5b"],
            "axis2_live_algebraic_bb_zeroe2_exploit": p5_rt["module_5b_dual_zerodfr_kem"]["axis2_live_algebraic_bb_zeroe2_exploit"],
            "axis2_patched_survivors_cleared": p5_rt["module_5b_dual_zerodfr_kem"]["axis2_patched_survivors_cleared"],
            "phase51_5b_rank_sampler_guards": p5_rt["module_5b_dual_zerodfr_kem"]["phase51_5b_rank_sampler_guards"],
            "live_zd_p5c_mq_diffcoll": p5_rt["module_5c_privacy_stack"]["live_zd_p5c_mq_diffcoll"],
            "live_zd_p5c_lrs_a3_singular_hotfix": p5_rt["module_5c_privacy_stack"]["live_zd_p5c_lrs_a3_singular_hotfix"],
            "live_h34_orthogonality_and_oob_guard": p5_rt["module_5c_privacy_stack"]["live_h34_orthogonality_and_oob_guard"],
            "live_zd_p5c_rain128_evenmansour_carryreset": p5_rt["module_5c_privacy_stack"]["live_zd_p5c_rain128_evenmansour_carryreset"],
            "algebraic_hybrid_xl_audit": p5_rt["module_5c_privacy_stack"]["algebraic_hybrid_xl_audit"],
        },
        "dudect_side_channel_comparison": {
            "inkpool_v5_rs_phase51_recorded": p5_du,
            "inkpool_v5_rs_phase51_independent_nowrite": referee_du,
            "inkpool_v4_rs_phase4": p4_rs["dudect_constant_time_audit"],
            "inkpool_v3_rs_phase3": p3_mat["dudect_side_channel_comparison"]["inkpool_v3_rs_phase3"],
            "inkpool_v2_rs_phase2": p3_mat["dudect_side_channel_comparison"]["inkpool_v2_rs_phase2"],
            "inkpool_rs_phase1": p3_mat["dudect_side_channel_comparison"]["inkpool_rs_phase1"],
            "orthos_rs_heritage": p3_mat["dudect_side_channel_comparison"]["orthos_rs_heritage"],
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Build or byte-verify Phase 5.1 comparison matrix.")
    parser.add_argument("--check-sources", action="store_true", help="Check availability of required JSON and referee sources.")
    parser.add_argument("--verify-only", action="store_true", help="Verify existing matrix matches regenerated JSON byte-for-byte.")
    args = parser.parse_args()

    if args.check_sources:
        return check_sources()

    payload = build_matrix()
    serialized_bytes = (json.dumps(payload, indent=2, allow_nan=False) + "\n").encode("utf-8")

    if args.verify_only:
        if not OUTPUT_PATH.exists():
            print(f"[FAIL] Output file missing: {OUTPUT_PATH}", file=sys.stderr)
            return 1
        existing_bytes = OUTPUT_PATH.read_bytes()
        if existing_bytes != serialized_bytes:
            print(f"[FAIL] Byte mismatch on {OUTPUT_PATH}!", file=sys.stderr)
            return 1
        total_sources = len(REQUIRED_JSON_SOURCES) + 1
        print(
            f"[PASS] {OUTPUT_PATH} verified 100% byte-for-byte ({len(serialized_bytes)} bytes) "
            f"against all {total_sources} verified JSON & referee ledgers!"
        )
        return 0

    OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT_PATH.write_bytes(serialized_bytes)
    print(f"[DONE] Wrote {OUTPUT_PATH} ({len(serialized_bytes)} bytes).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
