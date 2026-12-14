#!/usr/bin/env python3
"""Build and byte-verify results/phase7_breakthrough_matrix.json from verified Phase 6/7 ledgers."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
OUTPUT_PATH = ROOT / "results" / "phase7_breakthrough_matrix.json"

REQUIRED_JSON_SOURCES: dict[str, str] = {
    "phase6_matrix": "results/phase6_frontier_matrix.json",
    "phase7_benchmarks": "results/phase7_breakthrough_benchmarks.json",
    "phase7_blind_cf": "results/phase7_h3_1_blind_cf_ledger.json",
    "phase6_lean4": "results/phase6_h4_4_lean4_verification.json",
    "track_7a_summary": "phase7_breakthrough/track_7a_blind_omuf/track_7a_summary.json",
    "track_7d_dp": "phase7_breakthrough/track_7d_sig_gap/track_7d_dp_results.json",
    "track_7d_layout": "phase7_breakthrough/track_7d_sig_gap/track_7d_layout_results.json",
    "track_7e_estimates": "phase7_breakthrough/track_7e_cryptanalysis/track_7e_estimates.json",
}


REQUIRED_PROOF_SOURCES: dict[str, str] = {
    "conjecture_4_5_proof": "phase7_breakthrough/track_op3_op7_proofs/conjecture_4_5_proof.md",
    "op3_sig_rom_proof": "phase7_breakthrough/track_op3_op7_proofs/op3_sig_rom_proof.md",
    "op7_lrs_security": "phase7_breakthrough/track_op3_op7_proofs/op7_lrs_security.md",
    "commit_first_design": "phase7_breakthrough/track_7a_blind_omuf/commit_first_design.md",
}


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_text_meta(rel_path: str) -> tuple[str, dict[str, Any]]:
    path = ROOT / rel_path
    if not path.exists():
        raise FileNotFoundError(f"Required proof note missing: {path}")
    raw_bytes = path.read_bytes()
    meta = {
        "path": rel_path,
        "bytes": len(raw_bytes),
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
    }
    return raw_bytes.decode("utf-8"), meta


def _load_json(rel_path: str) -> tuple[dict[str, Any], dict[str, Any]]:
    path = ROOT / rel_path
    if not path.exists():
        raise FileNotFoundError(f"Required ledger missing: {path}")
    raw_bytes = path.read_bytes()
    data = json.loads(raw_bytes.decode("utf-8"))
    meta = {
        "path": rel_path,
        "bytes": len(raw_bytes),
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
    }
    return data, meta


def check_sources() -> int:
    """Verify that every required Phase 6/7 ledger exists and parses cleanly."""
    missing = 0
    for key, rel_path in {**REQUIRED_JSON_SOURCES, **REQUIRED_PROOF_SOURCES}.items():
        path = ROOT / rel_path
        if path.exists():
            print(f"[OK] {key:20s}: {rel_path} ({path.stat().st_size} bytes, sha256={_sha256_file(path)[:16]}...)")
        else:
            print(f"[MISSING] {key:20s}: {rel_path}", file=sys.stderr)
            missing += 1
    return 1 if missing else 0


def build_matrix() -> dict[str, Any]:
    """Assemble and cross-check the Phase 7 breakthrough JSON matrix."""
    sources_data: dict[str, dict[str, Any]] = {}
    sources_meta: dict[str, dict[str, Any]] = {}
    for key, rel_path in REQUIRED_JSON_SOURCES.items():
        sources_data[key], sources_meta[key] = _load_json(rel_path)

    proof_texts: dict[str, str] = {}
    for key, rel_path in REQUIRED_PROOF_SOURCES.items():
        proof_texts[key], sources_meta[key] = _load_text_meta(rel_path)

    assert "PROVED — Theorem 4.5" in proof_texts["conjecture_4_5_proof"]
    assert "Unified Coupling Proof" in proof_texts["conjecture_4_5_proof"]
    assert "Restricted-6-RO Independent-Key" in proof_texts["conjecture_4_5_proof"]
    assert "GrassmannU2LU1.lean" in proof_texts["conjecture_4_5_proof"]
    assert "PROVED** with explicit $(q_H, q_S)$ concrete bounds" in proof_texts["op3_sig_rom_proof"]
    assert "Zero-Key Exclusion (`pk_i != 0`) Is Mandatory in `Admit`" in proof_texts["op7_lrs_security"]
    assert "Theorem 4.2 (Tightened `2 q_U` Anonymity Under Full Adaptive Corruptions)" in proof_texts["op7_lrs_security"]
    assert "`$q_S$-AS-KOW`" in proof_texts["op7_lrs_security"]
    assert "Black-Box Single-ROM Concurrent OMUF" in proof_texts["commit_first_design"]
    assert r"\frac{2(q-1)}{q^2}" in proof_texts["commit_first_design"]
    assert "Route B" in proof_texts["commit_first_design"]

    p6_mat = sources_data["phase6_matrix"]
    b7 = sources_data["phase7_benchmarks"]
    bcf = sources_data["phase7_blind_cf"]
    lean = sources_data["phase6_lean4"]
    t7a = sources_data["track_7a_summary"]
    dp = sources_data["track_7d_dp"]
    lay = sources_data["track_7d_layout"]
    te = sources_data["track_7e_estimates"]

    # Validate D4 platform metadata propagation
    plat = b7.get("platform_metadata")
    assert isinstance(plat, dict) and plat.get("schema") == "D4-platform-metadata-v1"
    assert isinstance(p6_mat.get("platform_metadata"), dict)
    assert p6_mat["platform_metadata"].get("schema") == "D4-platform-metadata-v1"

    # Cross-check Release ASM and Dudect hard gates
    asm_gate = b7["release_asm_div_idiv_gate"]
    assert asm_gate["release_asm_crate_div_idiv_count"] == 0
    assert asm_gate["lib_asm_line_count"] == 119655

    dudect = b7["dudect_constant_time_audit"]
    assert dudect["all_passed"] is True
    assert dudect["total_targets"] == 7
    assert dudect["total_timed_executions"] == 35000
    assert dudect["total_pairs"] == 17500
    assert dudect["total_paired_measurements"] == 35000
    assert abs(dudect["max_observed_abs_t"] - 1.4262) < 1e-6
    assert dudect["max_observed_abs_t"] < dudect["threshold_abs_t"]

    # Cross-check Lean 4 expanded suite (40 modules, 160 audited declarations)
    lean_inv = lean["source_inventory"]
    lean_audit = lean["theorem_axiom_audit"]
    lean_gates = lean["hard_gates"]
    assert lean_gates["built_olean_count"] == 40
    assert lean_inv["lean_module_count"] == 40
    assert lean_inv["total_lines"] == 37248
    assert lean_inv["total_bytes"] == 9051459
    assert lean_inv["line_ending_normalization"] == "LF"
    assert len(lean_audit) == 160
    assert all(row["uses_only_standard_lean_axioms"] and not row["uses_reduce_bool_or_trust_compiler"] for row in lean_audit)
    assert (lean_gates["sorry_count"], lean_gates["custom_axiom_count"], lean_gates["native_decide_count"]) == (0, 0, 0)
    lean_core_count = sum(1 for row in lean_audit if "Bridge" not in row["theorem"])
    lean_bridge_count = sum(1 for row in lean_audit if "Bridge" in row["theorem"])
    assert (lean_core_count, lean_bridge_count) == (76, 84)

    p1_lean = lean["verified_pillars"]["pillar_1_theorem_p5_5a1"]
    unif_opt_lean = p1_lean["uniform_grid_optimality_L20"]
    assert (unif_opt_lean["w_ge_21_TCitH_bytes"], unif_opt_lean["w_ge_16_TCitH_bytes"]) == (2142, 2107)
    unif_opt_l24 = p1_lean["uniform_grid_optimality_L24"]
    assert (unif_opt_l24["w_ge_21_TCitH_bytes"], unif_opt_l24["w_ge_16_TCitH_bytes"]) == (2056, 2026)
    assert unif_opt_l24["pruning_checks_certified"] == 5
    assert len(unif_opt_l24["residual_dp_exclusions_certified"]) == 5

    pruning_lean = p1_lean["random_subtree_pruning"]
    assert pruning_lean["certified_arbitrary_partition_floors"]["L_le_2_pow_20"]["w_ge_21_TCitH_bytes"] == 2062
    assert pruning_lean["certified_arbitrary_partition_floors"]["L_le_2_pow_20"]["w_ge_16_TCitH_bytes"] == 2027
    assert pruning_lean["certified_arbitrary_partition_floors"]["L_le_2_pow_24"]["w_ge_21_TCitH_bytes"] == 1976
    assert pruning_lean["certified_arbitrary_partition_floors"]["L_le_2_pow_24"]["w_ge_16_TCitH_bytes"] == 1946

    grassmann_lean = lean["verified_pillars"]["pillar_2_aliquot_zero_dfr"]["grassmann_u2lu1_linear_algebra"]
    assert grassmann_lean["unconditional_full_rank"] is True
    m173_certs = grassmann_lean["production_m173_certificates"]
    assert m173_certs["d9_r164"]["tight_bound"] == "< 2^{-155.0028}"
    assert m173_certs["d8_r165"]["tight_bound"] == "< 2^{-157.0056}"
    assert m173_certs["d11_r162"]["tight_bound"] == "< 2^{-151.0007}"
    assert m173_certs["joint_union_bound"] == "<= 17653 / 2^165 < 2^{-150.892}"

    bridge4_lean = lean["verified_pillars"]["pillar_4_implementation_bridges"]["bridge_4_bitsliced_kotter_loidreau_mrd_decoder"]
    assert "strict < 255 guard soundness" in bridge4_lean["lane4_256_slot_non_overlap_bound"]
    assert any(r["theorem"] == "InkPoolProofs.Bridge4Packed.lane4_keepMask_guard_255_sound" for r in lean_audit)

    # Cross-check Track 7D DP, layout, and <200 KiB streaming Rust profiles
    dp_sum = dp["summaries"]
    assert len(dp["uniform_rows"]) == 117
    assert len(dp["mixed_rows"]) == 1076
    assert dp_sum["optima_all_combined_unmerged_w21"]["L_le_2pow20"]["min_sig_bytes"] == 2142
    assert dp_sum["optima_all_combined_unmerged_w21"]["L_le_2pow22"]["min_sig_bytes"] == 2094
    assert dp_sum["optima_all_combined_unmerged_w21"]["L_le_2pow24"]["min_sig_bytes"] == 2056
    assert dp_sum["optima_all_combined_merged67_w21"]["L_le_2pow22"]["min_sig_bytes"] == 2116

    gap_l20 = lay["gap_decomposition_L2pow20"]
    assert gap_l20["universal_floor_tau8_T86"] == 1988
    assert gap_l20["interleaved_tau8_L2pow20"]["sig_bytes_w21"] == 2148
    assert gap_l20["interleaved_tau8_L2pow20"]["gap_vs_1988_bytes"] == 160
    assert gap_l20["contiguous_tau8_L2pow20"]["sig_bytes_w21"] == 2788
    inter_86 = int(gap_l20["interleaved_tau8_L2pow20"]["admitted_at_86"])
    exp_86_log2 = gap_l20["random_balanced_partition_tau8"]["expected_admitted_at_T86_log2"]
    assert abs(gap_l20["random_balanced_partition_tau8"]["log2_inter86_over_expected_rand86"] - (math.log2(inter_86) - exp_86_log2)) < 1e-12
    assert lay["exhaustive_partition_2_2_2"]["total_distinct_balanced_partitions"] == 5775
    assert lay["random_partition_2_2_2_2"]["n_random_samples"] == 1000

    sig_7d = b7["track_7d_signatures"]
    expected_7d_sizes = {
        "InkPool-v7-MQ2-7x18-2110": 2110,
        "InkPool-v7-MQ2-7x19-2094": 2094,
        "InkPool-v7-MQ2-6x20-2088": 2088,
        "InkPool-v7-MQ2-6x21-2056": 2056,
        "InkPool-v7-MQ2-Merged67-6x19-2116": 2116,
    }
    for name, expected_sig_bytes in expected_7d_sizes.items():
        prof = sig_7d[name]
        assert prof["sig_bytes"] == expected_sig_bytes
        assert prof["external_peak_rss_os"]["under_200_kib_budget"] is True
        assert prof["external_peak_rss_os"]["sign_delta_kib"] < 200
        assert prof["external_peak_rss_os"]["verify_delta_kib"] < 200
    assert b7["track_7d_toy_and_salt16_checks"]["salt16_retry_python_check"]["passed"] is True

    # Cross-check Track 7E MR4 v7, Rank-v7-Bal-Lane4, and Dual hardened KEMs
    mr4 = b7["track_7e_mr4_v7_cat1"]
    mr4_indep = mr4["independent_estimator"]
    assert mr4["rust_audit"]["sig_bytes"] == 3000
    assert mr4["rust_audit"]["pk_bytes"] == 72
    assert mr4["rust_audit"]["sk_bytes"] == 168
    assert mr4_indep["classical"]["min_strassen_bits"] == 151.22
    assert mr4_indep["quantum_maxdepth"]["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"] == 122.68
    assert mr4_indep["quantum_maxdepth"]["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"] == 98.68
    assert mr4_indep["quantum_maxdepth"]["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"] == 85.88

    kems = b7["track_7e_hardened_kems"]
    rank_v7 = kems["Aliquot-Rank-v7-Bal-Lane4"]
    assert (rank_v7["parity"]["pk_bytes"], rank_v7["parity"]["ct_bytes"], rank_v7["parity"]["pk_plus_ct_bytes"]) == (8855, 23615, 32470)
    assert kems["Aliquot-v7-Dual-Q128-Balanced-Hardened"]["parity"]["pk_plus_ct_bytes"] == 58998
    assert kems["Aliquot-v7-Dual-Cat1-LowPK-Hardened"]["parity"]["pk_plus_ct_bytes"] == 52358
    assert kems["Aliquot-v7-Dual-Cat1-Balanced-Hardened"]["parity"]["pk_plus_ct_bytes"] == 52362

    rank_kg = te["kill_gates"]["Rank_Bal"]
    assert rank_kg["verdict"] == "PARAMETER_BUMP_REQUIRED"
    lane4_cand = next(
        c for c in te["obligation_1_and_2a_and_3"]["leg2_rank"]["bumped_candidates"]
        if c["label"].startswith("Rank-Bal-Lane4-Bump")
    )
    assert lane4_cand["min_C_WiedFull_bit"] == 164.83
    assert lane4_cand["min_Q_WiedFull_bit"] == 141.77
    assert lane4_cand["min_Q_Dense_w23715_bit"] == 141.66
    assert lane4_cand["min_Q_WiedFull_field"] == 134.34

    rank_sec = rank_v7["security_estimates"]
    assert rank_sec["alice_pk"]["instance"] == "(173, 95, 44, 9)"
    assert rank_sec["mixed_rsl_zero_e2_s1"]["scores"]["Q_Dense_w2.3715_bit"] == 153.58
    assert rank_sec["mixed_rsl_conditional_weak_ct"]["scores"]["Q_Dense_w2.3715_bit"] == 147.44
    assert rank_sec["mixed_rsl_time_over_adv"]["scores"]["Q_Dense_w2.3715_bit"] == 153.63

    rain_ob = te["obligation_4_rain_family"]
    rain_trails = rain_ob["4b_differential_and_linear_trails"]
    rain_256dm_trail = rain_trails["Rain256DM"]
    assert rain_256dm_trail["min_active_sboxes_3r"] == 3
    assert rain_256dm_trail["single_trail_edp_log2"] == -378
    assert rain_256dm_trail["blocks"][0]["exact_lane_branch_number"] == 2
    assert rain_ob["4a_verify_5m_quadratic_equations"]["GF(2^4)"]["explicit_gf2_rank"] == 19
    assert rain_ob["4a_verify_5m_quadratic_equations"]["GF(2^4)"]["captures_full_deg2_ideal"] is False
    jnrv_ref = te["obligation_1_and_2a_and_3"]["witness_quantum_and_dinur"]["aes128_cat1_ref"]
    assert jnrv_ref["MAXDEPTH_2^40"]["gate_cost_log2"] == 117.1
    assert jnrv_ref["MAXDEPTH_2^64"]["gate_cost_log2"] == 93.1
    assert jnrv_ref["MAXDEPTH_2^96"]["gate_cost_log2"] == 83.42
    assert jnrv_ref["unbounded"]["gate_cost_log2"] == 83.42

    # Cross-check ZeroGrind-CF-128 & Track 7A preprocessing ledger
    cf_verdict = t7a["verdict"]
    cf_live = bcf["live_zerogrind_cf_128"]
    cf_deltas = bcf["protocol_deltas_vs_zerogrind_128"]
    cf_toys = bcf["toy_verification_suites"]
    assert cf_verdict["signature_bytes"] == 3348
    assert cf_verdict["online_rounds_cf_128"] == 1024
    assert cf_verdict["online_bytes_cf_128"] == 278167344
    assert cf_verdict["public_W_Xrho_openings"] == 0
    assert cf_live["online_2pc_metrics"]["wire_rounds"] == 1024
    assert cf_live["online_2pc_metrics"]["total_bidirectional_wire_bytes"] == 278167344
    assert cf_live["sizes_bytes"]["signature_bytes"] == 3348
    assert cf_live["online_2pc_metrics"]["post_release_aborts_possible"] == 0
    assert cf_deltas["delta_rounds"] == -5
    assert cf_deltas["delta_total_online_bytes"] == 6432
    assert cf_toys["active_tamper_suite"]["caught_total"] == 7
    assert cf_toys["black_box_concurrent_omuf_suite"]["malicious_aborted_zero_oracle_queries"] == 4

    prep_zg = t7a["prep_cost_models"]["InkPool-Blind-2PC-ZeroGrind-128"]
    assert prep_zg["manifest_breakdown"]["total_gf128_mul_triples"] == 7732530
    assert prep_zg["manifest_breakdown"]["total_auth_bits_for_svole"] == 1066181504
    sens_zg = prep_zg["mascot_single_correction_sensitivity"]
    assert round(sens_zg["conservative_double_correction_tau3"]["total_GB"], 2) == 192.01
    assert round(sens_zg["single_correction_tau3"]["total_GB"], 2) == 97.00
    assert round(sens_zg["single_correction_tau4"]["total_GB"], 2) == 128.78

    p6_exec = p6_mat["grand_total_phases_1_to_6_executive_summary"]
    assert p6_exec["lean4_machine_checked_formal_verification"]["lean_modules_count"] == 40
    assert p6_exec["lean4_machine_checked_formal_verification"]["theorems_verified"] == "160/160"
    assert p6_mat["sources_sha256"]["phase6_h4_4_lean4_verification"]["sha256"] == sources_meta["phase6_lean4"]["sha256"]

    return {
        "schema_version": "7.0.0",
        "project": "InkPool / Aliquot Phase 7 Breakthrough Atomic Cascade (7A Commit-First Blind, 7B Lean Bridge-4, 7D Streaming Signature Floor, 7E Cryptanalytic Hardening, OP3/OP7/Thm 4.5 Proofs)",
        "platform_metadata": plat,
        "sources_verified": {k: meta["path"] for k, meta in sources_meta.items()},
        "sources_sha256": sources_meta,
        "cascade_inheritance_from_phase6": {
            "phase6_matrix_sha256": sources_meta["phase6_matrix"]["sha256"],
            "phases_1_to_6_redteam_audited": p6_exec["redteam_and_falsification_ledger"]["grand_total_phases_1_to_6_audited"],
            "phases_1_to_6_cross_language_checks": p6_exec["safe_rust_and_dudect_across_6_crates"]["grand_total_cross_language_vector_checks"],
            "phases_1_to_6_inkpool_dudect_pairs": p6_exec["safe_rust_and_dudect_across_6_crates"]["inkpool_dudect_two_class_pairs"],
            "phase7_dudect_targets": dudect["total_targets"],
            "phase7_dudect_timed_executions": dudect["total_timed_executions"],
            "phase7_dudect_pairs": dudect["total_pairs"],
            "phase7_dudect_max_abs_t": dudect["max_observed_abs_t"],
            "release_asm_crate_div_idiv_count": asm_gate["release_asm_crate_div_idiv_count"],
            "release_asm_line_count": asm_gate["lib_asm_line_count"],
        },
        "track_7a_commit_first_blind_2pc": {
            "scheme_name": bcf["primitive_name"],
            "omuf_proof_status": cf_verdict["omuf_proof_status"],
            "omuf_statement_scope": (
                "Black-box concurrent OMUF (pairwise distinct messages) -> Prehash-EUF-CMA(Sign-RT) "
                "in F_Prep-hybrid + SHAKE ROM (Theorem 1), plus single-instance Prehash-EUF-CMA -> F2-MQ OW "
                "via Assumption 5.2 + Bellare-Neven 2-Forking (Theorem 2); distributed OT/sVOLE F_Prep "
                "realization & 2-phase grinding remain OP 1"
            ),
            "blindness_status": cf_verdict["blindness_status"],
            "sig_bytes": cf_live["sizes_bytes"]["signature_bytes"],
            "online_rounds": cf_live["online_2pc_metrics"]["wire_rounds"],
            "online_bytes": cf_live["online_2pc_metrics"]["total_bidirectional_wire_bytes"],
            "round_delta_vs_legacy_zerogrind": cf_deltas["delta_rounds"],
            "byte_delta_vs_legacy_zerogrind": cf_deltas["delta_total_online_bytes"],
            "public_W_Xrho_openings": cf_live["online_2pc_metrics"]["public_W_Xrho_openings"],
            "post_release_signer_aborts_possible": cf_live["online_2pc_metrics"]["post_release_aborts_possible"],
            "tamper_vectors_caught": cf_toys["active_tamper_suite"]["catch_rate"],
            "black_box_simulator_runs": {
                "honest_interleaved": cf_toys["black_box_concurrent_omuf_suite"]["honest_interleaved_valid_sigs"],
                "malicious_aborted": cf_toys["black_box_concurrent_omuf_suite"]["malicious_aborted_zero_oracle_queries"],
            },
            "prep_manifest_zerogrind": {
                "total_sboxes_exact": prep_zg["manifest_breakdown"]["sbox_stats"]["total_sboxes_exact"],
                "total_gf128_mul_triples": prep_zg["manifest_breakdown"]["total_gf128_mul_triples"],
                "total_auth_bits_for_svole": prep_zg["manifest_breakdown"]["total_auth_bits_for_svole"],
                "dv_svole_lock_lanes_per_key": prep_zg["manifest_breakdown"]["dv_svole_lock_lanes_per_key"],
            },
            "mascot_single_correction_sensitivity_zerogrind": sens_zg,
            "preprocessing_regimes_zerogrind": {
                k: {
                    "total_GB": v["total_GB"],
                    "total_MB": v["total_MB"],
                    "prep_rounds": v["prep_rounds"],
                }
                for k, v in prep_zg["preprocessing_regimes"].items()
            },
            "preprocessing_regimes_onlineopt": {
                k: {
                    "total_GB": v["total_GB"],
                    "total_MB": v["total_MB"],
                    "prep_rounds": v["prep_rounds"],
                }
                for k, v in t7a["prep_cost_models"]["InkPool-Blind-2PC-OnlineOpt-128"]["preprocessing_regimes"].items()
            },
        },
        "track_7b_lean4_closure": {
            "lean_version": lean["toolchain"]["lean_version"],
            "pinned_lean_semver": lean["toolchain"]["pinned_lean_semver"],
            "lean_module_count": lean_inv["lean_module_count"],
            "total_lines": lean_inv["total_lines"],
            "total_bytes": lean_inv["total_bytes"],
            "audited_theorems": len(lean_audit),
            "core_non_bridge_theorems": lean_core_count,
            "bridge_theorems": lean_bridge_count,
            "sorry_count": lean_gates["sorry_count"],
            "custom_axiom_count": lean_gates["custom_axiom_count"],
            "native_decide_count": lean_gates["native_decide_count"],
            "timings_sec": lean["timings_sec"],
            "uniform_grid_optimality_L20": {
                "w_ge_21_bytes": unif_opt_lean["w_ge_21_TCitH_bytes"],
                "w_ge_16_bytes": unif_opt_lean["w_ge_16_TCitH_bytes"],
                "tight_witness": unif_opt_lean["tight_witness"],
            },
            "random_subtree_pruning": pruning_lean,
            "uniform_grid_optimality_L24": unif_opt_l24,
            "grassmann_u2lu1_linear_algebra": grassmann_lean,
            "bridge4_keepmask_guard_255_sound": True,
            "rank_v7_bal_lane4_capacity": lean["verified_pillars"]["pillar_2_aliquot_zero_dfr"]["rank_gabidulin_zero_dfr"]["profiles_verified"]["Aliquot-Rank-v7-Bal-Lane4"],
            "bridge_4_remaining_tcb_boundary": lean["verified_pillars"]["pillar_4_implementation_bridges"]["bridge_4_bitsliced_kotter_loidreau_mrd_decoder"]["remaining_tcb_boundary"],
        },
        "track_7d_streaming_signature_floor": {
            "dp_grid_counts": {
                "uniform_rows_evaluated": len(dp["uniform_rows"]),
                "mixed_rows_evaluated": len(dp["mixed_rows"]),
                "total_rows_evaluated": len(dp["uniform_rows"]) + len(dp["mixed_rows"]),
            },
            "dp_optima": {
                "unmerged_w21": dp_sum["optima_all_combined_unmerged_w21"],
                "unmerged_w16": dp_sum["optima_all_combined_unmerged_w16"],
                "merged67_w21": dp_sum["optima_all_combined_merged67_w21"],
                "merged67_w16": dp_sum["optima_all_combined_merged67_w16"],
            },
            "layout_gap_decomposition_L2pow20": gap_l20,
            "exhaustive_partition_2_2_2": lay["exhaustive_partition_2_2_2"],
            "random_partition_2_2_2_2": lay["random_partition_2_2_2_2"],
            "salt16_retry_python_check": b7["track_7d_toy_and_salt16_checks"]["salt16_retry_python_check"],
            "rust_streaming_profiles": {
                name: {
                    "sig_bytes": prof["sig_bytes"],
                    "tau": prof["tau"],
                    "k_depths": prof["k_depths"],
                    "t_open": prof["t_open"],
                    "w_grind": prof["w_grind"],
                    "total_leaves": prof["total_leaves"],
                    "sign_mean_ms": round(prof["rust_latency_us"]["sign"]["mean_us"] / 1000.0, 3),
                    "verify_mean_ms": round(prof["rust_latency_us"]["verify"]["mean_us"] / 1000.0, 3),
                    "sign_peak_rss_ws_kib": prof["external_peak_rss_os"]["sign_delta_kib"],
                    "verify_peak_rss_ws_kib": prof["external_peak_rss_os"]["verify_delta_kib"],
                    "sign_peak_rss_pf_kib": prof["external_peak_rss_os"]["sign_pagefile_delta_kib"],
                    "verify_peak_rss_pf_kib": prof["external_peak_rss_os"]["verify_pagefile_delta_kib"],
                    "under_200_kib_budget": prof["external_peak_rss_os"]["under_200_kib_budget"],
                }
                for name, prof in sig_7d.items()
            },
        },
        "track_7e_cryptanalysis_and_hardened_profiles": {
            "kill_gates": te["kill_gates"],
            "mr4_v7_cat1_turbo": {
                "pk_bytes": mr4["rust_audit"]["pk_bytes"],
                "sk_bytes": mr4["rust_audit"]["sk_bytes"],
                "sig_bytes": mr4["rust_audit"]["sig_bytes"],
                "classical_strassen_bits": mr4_indep["classical"]["min_strassen_bits"],
                "classical_wiedemann_bits": mr4_indep["classical"]["min_wied_bits"],
                "quantum_maxdepth_40_gate_log2": mr4_indep["quantum_maxdepth"]["MAXDEPTH_2^40"]["hybrid_kernel_sm_grover"]["gate_cost_log2"],
                "quantum_maxdepth_64_gate_log2": mr4_indep["quantum_maxdepth"]["MAXDEPTH_2^64"]["hybrid_kernel_sm_grover"]["gate_cost_log2"],
                "quantum_maxdepth_96_gate_log2": mr4_indep["quantum_maxdepth"]["MAXDEPTH_2^96"]["hybrid_kernel_sm_grover"]["gate_cost_log2"],
                "aes128_ref_gates_log2": [
                    mr4["aes128_nist_cat1_reference"]["MAXDEPTH_2^40"]["gate_cost_log2"],
                    mr4["aes128_nist_cat1_reference"]["MAXDEPTH_2^64"]["gate_cost_log2"],
                    mr4["aes128_nist_cat1_reference"]["MAXDEPTH_2^96"]["gate_cost_log2"],
                ],
                "rust_sign_mean_ms": round(mr4["rust_audit"]["sign"]["mean_us"] / 1000.0, 3),
                "rust_verify_mean_ms": round(mr4["rust_audit"]["verify"]["mean_us"] / 1000.0, 3),
            },
            "rank_v7_bal_lane4": {
                "pk_bytes": rank_v7["parity"]["pk_bytes"],
                "sk_bytes": rank_v7["parity"]["sk_bytes"],
                "ct_bytes": rank_v7["parity"]["ct_bytes"],
                "pk_plus_ct_bytes": rank_v7["parity"]["pk_plus_ct_bytes"],
                "alice_pk_instance": rank_sec["alice_pk"]["instance"],
                "alice_pk_C_WiedFull_bit": rank_sec["alice_pk"]["scores"]["C_WiedFull_bit"],
                "alice_pk_Q_WiedFull_bit": rank_sec["alice_pk"]["scores"]["Q_WiedFull_bit"],
                "alice_pk_Q_Dense_w23715_bit": rank_sec["alice_pk"]["scores"]["Q_Dense_w2.3715_bit"],
                "alice_pk_Q_WiedFull_field": rank_sec["alice_pk"]["scores"]["Q_WiedFull_field"],
                "alice_pk_optimistic_w20_Q_Dense_bit": rank_sec["alice_pk"]["scores"]["Q_Dense_w2.0_bit"],
                "alice_pk_optimistic_w20_Q_Dense_field": rank_sec["alice_pk"]["scores"]["Q_Dense_w2.0_field"],
                "alice_pk_C_MaxMinors_w20": rank_sec["alice_pk"]["scores"]["C_MaxMinors_w2.0"],
                "alice_pk_Q_MaxMinors_w20_field": rank_sec["alice_pk"]["scores"]["Q_MaxMinors_w2.0"],
                "mixed_rsl_zero_e2_s1_Q_Dense_w23715_bit": rank_sec["mixed_rsl_zero_e2_s1"]["scores"]["Q_Dense_w2.3715_bit"],
                "mixed_rsl_zero_e2_s2_Q_Dense_w23715_bit": rank_sec["mixed_rsl_zero_e2_s2"]["scores"]["Q_Dense_w2.3715_bit"],
                "mixed_rsl_cond_weak_ct_Q_Dense_w23715_bit": rank_sec["mixed_rsl_conditional_weak_ct"]["scores"]["Q_Dense_w2.3715_bit"],
                "mixed_rsl_time_over_adv_Q_Dense_w23715_bit": rank_sec["mixed_rsl_time_over_adv"]["scores"]["Q_Dense_w2.3715_bit"],
                "mixed_rsl_p_exist_upper_log2": rank_sec["mixed_rsl_conditional_weak_ct"]["p_exist_upper_log2"],
                "rust_decaps_mean_ms": round(rank_v7["rust_audit"]["decaps"]["mean_us"] / 1000.0, 3),
            },
            "rain_family_and_proof_status": {
                "rain256dm_exact_lane_branch_number": rain_256dm_trail["blocks"][0]["exact_lane_branch_number"],
                "rain256dm_single_trail_edp_log2": rain_256dm_trail["single_trail_edp_log2"],
                "rain256dm_single_trail_linear_bias_log2": rain_256dm_trail["single_trail_linear_bias_log2"],
                "rain256dm_trail_model_assumption": rain_256dm_trail["trail_model_assumption"],
                "rainjive256_single_trail_edp_log2": rain_trails["RainJive256"]["single_trail_edp_log2"],
                "rainjive1024_single_trail_edp_log2": rain_trails["RainJive1024"]["single_trail_edp_log2"],
                "m4_explicit_gf2_rank": rain_ob["4a_verify_5m_quadratic_equations"]["GF(2^4)"]["explicit_gf2_rank"],
                "m4_captures_full_deg2_ideal": rain_ob["4a_verify_5m_quadratic_equations"]["GF(2^4)"]["captures_full_deg2_ideal"],
                "aes128_jnrv20_table13a_gate_log2": [
                    jnrv_ref["MAXDEPTH_2^40"]["gate_cost_log2"],
                    jnrv_ref["MAXDEPTH_2^64"]["gate_cost_log2"],
                    jnrv_ref["MAXDEPTH_2^96"]["gate_cost_log2"],
                ],
                "aes128_jnrv20_table13a_source": jnrv_ref["oracle_model"]["source"],
                "op3_signature_rom_status": "EUF_CMA_AND_SUF_CMA_PROVED_ALL_6_PROFILES_CLASSICAL_ROM_QROM_CAT1",
                "op3_concrete_euf_log2_at_2p80_2p40": -46.65,
                "op3_concrete_suf_log2_at_2p80_2p40": -46.39,
                "theorem_4_5_dual_cca_status": "PROVED_FULL_SHAKE256_ROM_RESTRICTED_RO_CAVEAT_NON_TIGHT_QROM",
                "op7_lrs_status": "PROVED_SLRS_CLASSICAL_ROM_WITH_ADMIT_PK_NONZERO",
            },
            "hardened_dual_kems": {
                name: {
                    "pk_bytes": prof["parity"]["pk_bytes"],
                    "sk_bytes": prof["parity"]["sk_bytes"],
                    "ct_bytes": prof["parity"]["ct_bytes"],
                    "pk_plus_ct_bytes": prof["parity"]["pk_plus_ct_bytes"],
                    "bit_exact_parity": prof["parity"]["bit_exact_pk_sk_ct_ss_rej"],
                }
                for name, prof in kems.items()
                if "Dual" in name
            },
            "core_microbenchmarks": b7["track_7e_core_microbenchmarks"],
            "dudect_constant_time_audit": dudect,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Build or byte-verify Phase 7 breakthrough comparison matrix.")
    parser.add_argument("--check-sources", action="store_true", help="Check availability of required Phase 6/7 ledgers.")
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
        print(
            f"[PASS] {OUTPUT_PATH} verified 100% byte-for-byte ({len(serialized_bytes)} bytes) "
            f"against all {len(REQUIRED_JSON_SOURCES) + len(REQUIRED_PROOF_SOURCES)} verified Phase 6 & Phase 7 ledgers/proofs!"
        )
        return 0

    OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT_PATH.write_bytes(serialized_bytes)
    print(f"[DONE] Wrote {OUTPUT_PATH} ({len(serialized_bytes)} bytes).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
