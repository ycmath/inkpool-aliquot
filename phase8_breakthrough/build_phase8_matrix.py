#!/usr/bin/env python3
"""Build and byte-verify results/phase8_breakthrough_matrix.json from verified Phase 6/7/8 ledgers."""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import sys
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent.parent
OUTPUT_PATH = ROOT / "results" / "phase8_breakthrough_matrix.json"

REQUIRED_JSON_SOURCES: dict[str, str] = {
    "phase7_matrix": "results/phase7_breakthrough_matrix.json",
    "phase6_lean4": "results/phase6_h4_4_lean4_verification.json",
    "rust_p8_bench": "phase8_breakthrough/track_sig_streaming/rust_p8_bench.json",
    "op1_h1_h2": "phase8_breakthrough/track_op1_h1_h2/op1_h1_h2_results.json",
    "sub30kb_kem": "phase8_breakthrough/track_kem_sub30kb/sub30kb_kem_results.json",
    "sig_p8_theory": "phase8_breakthrough/track_sig_theory/sig_p8_theory_results.json",
    "track_7e_estimates": "phase7_breakthrough/track_7e_cryptanalysis/track_7e_estimates.json",
}

REQUIRED_PROOF_AND_SCRIPT_SOURCES: dict[str, str] = {
    "conjecture_4_5_proof": "phase7_breakthrough/track_op3_op7_proofs/conjecture_4_5_proof.md",
    "op7_lrs_security": "phase7_breakthrough/track_op3_op7_proofs/op7_lrs_security.md",
    "commit_first_design": "phase7_breakthrough/track_7a_blind_omuf/commit_first_design.md",
    "independent_estimators_py": "phase7_breakthrough/track_7e_cryptanalysis/independent_estimators.py",
}


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_text_meta(rel_path: str) -> tuple[str, dict[str, Any]]:
    path = ROOT / rel_path
    if not path.exists():
        raise FileNotFoundError(f"Required source missing: {path}")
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
        raise FileNotFoundError(f"Required verified JSON missing: {path}")
    raw_bytes = path.read_bytes()
    data = json.loads(raw_bytes.decode("utf-8"))
    meta = {
        "path": rel_path,
        "bytes": len(raw_bytes),
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
    }
    return data, meta


def _compute_phase8_addenda_from_estimators(rel_path: str) -> dict[str, Any]:
    """Load independent_estimators.py without writing bytecode and compute its phase8_addenda block."""
    est_path = ROOT / rel_path
    mod_name = "phase7_independent_estimators"
    spec = importlib.util.spec_from_file_location(mod_name, est_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load estimator module from {est_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return {
        "support_minors_prop7": {
            "(a=8,b=1)": mod.syzygy_corrected_sm_counts(173, 95, 44, 9, 8, 1),
            "(a=3,b=5)": mod.syzygy_corrected_sm_counts(173, 95, 44, 9, 3, 5),
        },
        "f2_binary_maxminors_a10": mod.f2_binary_maxminors_rect(173, 95, 44, 9, 10, (2.3715, 2.0)),
        "gl8_mixed_rsl_s3": mod.gl8_mixed_rsl_s3_analysis(),
        "lwr_h549_sharpness_witness": mod.verify_lwr_h549_sharpness_witness(),
        "alice_8col_rank_loss": mod.alice_multicol_rank_loss_prob(9, 95, 8),
    }


def check_sources() -> int:
    """Verify that every required Phase 6/7/8 ledger, proof note, and estimator script exists."""
    missing = 0
    for key, rel_path in {**REQUIRED_JSON_SOURCES, **REQUIRED_PROOF_AND_SCRIPT_SOURCES}.items():
        path = ROOT / rel_path
        if path.exists():
            print(f"[OK] {key:25s}: {rel_path} ({path.stat().st_size} bytes, sha256={_sha256_file(path)[:16]}...)")
        else:
            print(f"[MISSING] {key:25s}: {rel_path}", file=sys.stderr)
            missing += 1
    return 1 if missing else 0


def build_matrix() -> dict[str, Any]:
    """Assemble, cross-check, and SHA-256-bind the Phase 8 breakthrough synthesis matrix."""
    sources_data: dict[str, dict[str, Any]] = {}
    sources_meta: dict[str, dict[str, Any]] = {}
    for key, rel_path in REQUIRED_JSON_SOURCES.items():
        sources_data[key], sources_meta[key] = _load_json(rel_path)

    text_sources: dict[str, str] = {}
    for key, rel_path in REQUIRED_PROOF_AND_SCRIPT_SOURCES.items():
        text_sources[key], sources_meta[key] = _load_text_meta(rel_path)

    p7_mat = sources_data["phase7_matrix"]
    lean = sources_data["phase6_lean4"]
    rb8 = sources_data["rust_p8_bench"]
    op1 = sources_data["op1_h1_h2"]
    kem8 = sources_data["sub30kb_kem"]
    sig8_th = sources_data["sig_p8_theory"]
    te = sources_data["track_7e_estimates"]

    # 1. Cross-ledger SHA-256 bindings with Phase 7 matrix & proof/estimator anchors
    assert p7_mat["schema_version"] == "7.0.0"
    p7_shas = p7_mat["sources_sha256"]
    assert p7_shas["phase6_lean4"]["sha256"] == sources_meta["phase6_lean4"]["sha256"]
    assert p7_shas["track_7e_estimates"]["sha256"] == sources_meta["track_7e_estimates"]["sha256"]
    assert p7_shas["conjecture_4_5_proof"]["sha256"] == sources_meta["conjecture_4_5_proof"]["sha256"]
    assert p7_shas["op7_lrs_security"]["sha256"] == sources_meta["op7_lrs_security"]["sha256"]
    assert p7_shas["commit_first_design"]["sha256"] == sources_meta["commit_first_design"]["sha256"]

    assert "PROVED — Theorem 4.5" in text_sources["conjecture_4_5_proof"]
    assert "Unified Coupling Proof" in text_sources["conjecture_4_5_proof"]
    assert "Restricted-6-RO Independent-Key" in text_sources["conjecture_4_5_proof"]
    assert "H_rej(z, h, c)" in text_sources["conjecture_4_5_proof"]
    assert "Zero-Key Exclusion (`pk_i != 0`) Is Mandatory in `Admit`" in text_sources["op7_lrs_security"]
    assert "Theorem 4.2 (Tightened `2 q_U` Anonymity Under Full Adaptive Corruptions)" in text_sources["op7_lrs_security"]
    assert "`$q_S$-AS-KOW`" in text_sources["op7_lrs_security"]
    assert "Black-Box Single-ROM Concurrent OMUF" in text_sources["commit_first_design"]
    assert r"\frac{2(q-1)}{q^2}" in text_sources["commit_first_design"]
    assert "Route B" in text_sources["commit_first_design"]
    assert '"phase8_addenda"' in text_sources["independent_estimators_py"]

    plat = rb8.get("platform_metadata")
    assert isinstance(plat, dict) and plat.get("schema") == "D4-platform-metadata-v1"

    # 2. Lean 4 Formal Verification Suite (40 modules, 160 declarations, Grassmann U2LU1, Pruning, Uniform L24, Guard < 255)
    lean_inv = lean["source_inventory"]
    lean_audit = lean["theorem_axiom_audit"]
    lean_gates = lean["hard_gates"]
    assert lean_gates["built_olean_count"] == 40
    assert lean_inv["lean_module_count"] == 40
    assert lean_inv["total_lines"] == 37248
    assert lean_inv["total_bytes"] == 9051459
    assert lean_inv["line_ending_normalization"] == "LF"
    assert len(lean_audit) == 160
    assert (lean_gates["sorry_count"], lean_gates["custom_axiom_count"], lean_gates["native_decide_count"]) == (0, 0, 0)
    assert all(row["uses_only_standard_lean_axioms"] and not row["uses_reduce_bool_or_trust_compiler"] for row in lean_audit)
    lean_core_count = sum(1 for row in lean_audit if "Bridge" not in row["theorem"])
    lean_bridge_count = sum(1 for row in lean_audit if "Bridge" in row["theorem"])
    assert (lean_core_count, lean_bridge_count) == (76, 84)

    p1_lean = lean["verified_pillars"]["pillar_1_theorem_p5_5a1"]
    unif_l20 = p1_lean["uniform_grid_optimality_L20"]
    unif_l24 = p1_lean["uniform_grid_optimality_L24"]
    pruning_lean = p1_lean["random_subtree_pruning"]
    assert (unif_l20["w_ge_21_TCitH_bytes"], unif_l20["w_ge_16_TCitH_bytes"]) == (2142, 2107)
    assert (unif_l24["w_ge_21_TCitH_bytes"], unif_l24["w_ge_16_TCitH_bytes"]) == (2056, 2026)
    assert unif_l24["pruning_checks_certified"] == 5 and len(unif_l24["residual_dp_exclusions_certified"]) == 5
    assert pruning_lean["certified_arbitrary_partition_floors"]["L_le_2_pow_20"]["w_ge_21_TCitH_bytes"] == 2062
    assert pruning_lean["certified_arbitrary_partition_floors"]["L_le_2_pow_20"]["w_ge_16_TCitH_bytes"] == 2027
    assert pruning_lean["certified_arbitrary_partition_floors"]["L_le_2_pow_24"]["w_ge_21_TCitH_bytes"] == 1976
    assert pruning_lean["certified_arbitrary_partition_floors"]["L_le_2_pow_24"]["w_ge_16_TCitH_bytes"] == 1946

    grassmann_lean = lean["verified_pillars"]["pillar_2_aliquot_zero_dfr"]["grassmann_u2lu1_linear_algebra"]
    m173_certs = grassmann_lean["production_m173_certificates"]
    assert grassmann_lean["unconditional_full_rank"] is True
    assert m173_certs["d9_r164"]["tight_bound"] == "< 2^{-155.0028}"
    assert m173_certs["d8_r165"]["tight_bound"] == "< 2^{-157.0056}"
    assert m173_certs["d11_r162"]["tight_bound"] == "< 2^{-151.0007}"
    assert m173_certs["joint_union_bound"] == "<= 17653 / 2^165 < 2^{-150.892}"

    bridge4_lean = lean["verified_pillars"]["pillar_4_implementation_bridges"]["bridge_4_bitsliced_kotter_loidreau_mrd_decoder"]
    assert "strict < 255 guard soundness" in bridge4_lean["lane4_256_slot_non_overlap_bound"]
    assert any(r["theorem"] == "InkPoolProofs.Bridge4Packed.lane4_keepMask_guard_255_sound" for r in lean_audit)

    # 3. Rust Phase 8 Streaming Latency, OS Peak RSS (<200 KiB), Side-Channel Hardening & ASM Audit
    assert rb8["schema_version"] == "8.0.0"
    micro = rb8["microbenchmarks"]
    assert micro["s1a_b1_overhead_pct"] == 0.81
    assert micro["keccak_4x_speedup_x"] == 2.62
    assert micro["lcp_tau6_speedup_x"] == 232.6
    assert micro["lcp_t98_speedup_x"] == 348.27
    assert micro["carry_agg_speedup_x"] == 4.4

    sig_profs = rb8["signature_profiles"]
    p7_sigs = p7_mat["track_7d_streaming_signature_floor"]["rust_streaming_profiles"]
    p7_profile_names = [
        "InkPool-v7-MQ2-7x18-2110",
        "InkPool-v7-MQ2-7x19-2094",
        "InkPool-v7-MQ2-6x20-2088",
        "InkPool-v7-MQ2-6x21-2056",
        "InkPool-v7-MQ2-Merged67-6x19-2116",
    ]
    speedups_total: list[float] = []
    for pname in p7_profile_names:
        prof = sig_profs[pname]
        assert prof["bit_exact_p7_parity"] is True
        assert prof["sig_bytes"] == p7_sigs[pname]["sig_bytes"]
        assert prof["external_peak_rss_os"]["under_200_kib_budget"] is True
        assert prof["external_peak_rss_os"]["sign_delta_kib"] < 200.0
        assert prof["external_peak_rss_os"]["verify_delta_kib"] < 200.0
        speedups_total.append(prof["vs_phase7_before"]["total_speedup_x"])
    assert (min(speedups_total), max(speedups_total)) == (8.34, 17.69)

    v8_expected_sizes = {
        "InkPool-v8-MQ2-7x19-T98": 2110,
        "InkPool-v8-MQ2-6x21-T101": 2088,
        "InkPool-v8-MQ2-192var": 2106,
    }
    for pname, exp_sig_b in v8_expected_sizes.items():
        prof = sig_profs[pname]
        assert prof["sig_bytes"] == exp_sig_b
        assert prof["external_peak_rss_os"]["under_200_kib_budget"] is True
        assert prof["external_peak_rss_os"]["sign_delta_kib"] < 200.0
        assert prof["external_peak_rss_os"]["verify_delta_kib"] < 200.0

    dudect8 = rb8["dudect"]
    assert dudect8["all_passed"] is True
    assert dudect8["threshold_abs_t"] == 4.5
    assert dudect8["max_observed_abs_t"] == 0.8492
    assert len(dudect8["targets"]) == 4
    dudect_labels = " | ".join(t["label"] for t in dudect8["targets"])
    assert "decaps_v8_ct" in dudect_labels
    assert "192bit" in dudect_labels
    assert "GabidulinBitSlicedCt<173,0x125>(N=168,t=83)::decode_ct" in dudect_labels
    assert "InkPool-v8-MQ2-192var::quicksilver_tcith_core_ct" in dudect_labels

    asm8 = rb8["release_asm_audit"]
    assert asm8["h4_4_noise_xx_rs_div_idiv_count"] == 0
    assert asm8["all_zero_div_idiv"] is True
    assert all(v == 0 for v in asm8["inkpool_v5_rs_ct_div_idiv_counts"].values())
    assert asm8["inkpool_v5_rs_bin_keccak_f1600_x4_avx2"]["div_idiv"] == 0

    # 4. OP 1: S4 Audit Regressions + H1 (tau=26) + H2 (Rank-837)
    assert op1["schema_version"] == "phase8-op1-h1-h2-v1.0"
    s4 = op1["s4_audit_regressions"]
    assert s4["malformed_input_pre_extraction"]["wrong_length_vectors_rejected_before_extract"] == 5
    assert s4["malformed_input_pre_extraction"]["non_boolean_512_lane_vectors_rejected_at_phase2_zero_oracle"] == 4
    assert s4["pre_yield_tape_atomicity"]["signer_aborted_before_out_unlock_yield"] is True
    assert s4["pre_yield_tape_atomicity"]["simulator_aborted_before_oracle_and_out_unlock"] is True
    assert s4["sid_256bit_and_phase2_binding"]["default_sid_bits"] == 256
    assert s4["sid_256bit_and_phase2_binding"]["enforce_pre_agreed_pk_bypass_removed"] is True
    assert s4["sid_256bit_and_phase2_binding"]["live_cross_sid_coin_replay_caught"] is True
    assert s4["active_beaver_opening_residual"]["gf16_tvd_exact"] == 0.1171875
    assert s4["active_beaver_opening_residual"]["gf128_live_r0_eq_delta_ge_plus_gz"] is True
    assert s4["active_beaver_opening_residual"]["gf128_live_r1_eq_delta_ge"] is True
    assert s4["mascot_sensitivity_and_matrix_compat"]["conservative_tau3_GB"] == 192.01
    assert s4["mascot_sensitivity_and_matrix_compat"]["single_correction_tau3_GB"] == 97.0
    assert s4["mascot_sensitivity_and_matrix_compat"]["single_correction_tau4_GB"] == 128.78

    h1 = op1["zerogrind_cf_h1"]
    m_h1 = h1["circuit_and_prep_metrics"]
    l_h1 = h1["live_2pc_and_parity"]
    assert m_h1["total_gf128_mul_triples"] == 389734
    assert m_h1["baseline_gf128_mul_triples"] == 7732530
    assert m_h1["triple_reduction_factor"] == 19.84
    assert round(m_h1["prep_cost_model"]["preprocessing_regimes"]["Ferret_sVOLE_SilentMASCOT_0Ring"]["total_GB"], 2) == 9.68
    assert l_h1["total_online_MB"] == 16.07
    assert l_h1["wire_rounds"] == 721
    assert l_h1["sig_bytes"] == m_h1["sig_bytes"] == 4790
    assert l_h1["bit_exact_single_party_parity"] is True
    assert l_h1["standard_verify_pass"] is True
    assert l_h1["public_W_Xrho_openings"] == 0
    assert l_h1["post_release_aborts_possible"] == 0
    assert h1["hvzk_and_2fork_extraction"]["extracted_matches_sk"] is True
    assert h1["active_tamper_suite"]["caught_total"] == 7
    assert h1["black_box_concurrent_omuf_suite"]["malicious_aborted_zero_oracle_queries"] == 4
    assert h1["blindness_unlinkability_suite"]["malicious_abort_identical_across_m0_m1"] is True

    h2 = op1["zerogrind_cf_h2_rank837"]
    h2_tv = h2["tensor_exhaustive_verification"]
    h2_ca = h2["cost_accounting"]
    assert (h2_tv["gf256_pairs_tested"], h2_tv["gf256_exact_errors"]) == (65536, 0)
    assert (h2_tv["gf128_basis_pairs_tested"], h2_tv["gf128_basis_exact_errors"]) == (16384, 0)
    assert h2_tv["bilinear_rank_exact"] == 837 and h2_tv["H_times_A_zero"] is True
    assert round(h2_ca["h2_standalone_zerogrind_cf_128"]["h2_total_GB"], 2) == 18.17
    assert round(h2_ca["h1_plus_h2_composed"]["h2_total_GB"], 3) == 0.911
    assert h2_ca["h1_plus_h2_composed"]["drop_vs_cf128_192gb_rounded"] == 211

    # 5. Sub-30 KB Exploratory Dual KEM + Candid Cryptanalysis + Barriers
    assert kem8["status"] == "PHASE8_SUB30KB_DUAL_KEM_VERIFIED"
    assert kem8["lwr35_dfr0"]["dfr"] == 0.0 and kem8["lwr35_dfr0"]["cases_verified"] == 129885
    mrd_e2 = kem8["mrd_e2_exhaustive"]
    assert mrd_e2["nonzero_codewords"] == 16383
    assert all(mrd_e2["rank_histogram"][str(rk)] == 0 for rk in range(6))
    assert (mrd_e2["rank_histogram"]["6"], mrd_e2["rank_histogram"]["7"]) == (8001, 8382)
    assert kem8["duals"]["LWR-944"]["dual_total_bytes"] == 28365
    assert kem8["duals"]["LWR-912"]["dual_total_bytes"] == 27805
    assert kem8["v7_am_gm_floor"]["am_gm_floor_bytes"] == 30221
    assert kem8["v7_am_gm_floor"]["am_gm_optimal_shape"] == [12, 14]
    assert kem8["q128_conditional_barrier"]["barrier_max_D"] == 34
    hyp2_exp = kem8["cryptanalysis"]["hyp2_expanded_H_xiH_rank4"]["prop7_and_maxminors"]
    assert (hyp2_exp["C_2.3715"], hyp2_exp["Q_2.3715"]) == (149.44, 106.64)

    # 6. Phase 8 Signature Theory Verification
    assert sig8_th["status"] == "PHASE8_SIG_THEORY_VERIFIED"
    dyadic = sig8_th["dyadic_top_octave_split"]
    assert dyadic["H20_tau7_T90_unmerged"]["equal_fails"] is True and dyadic["H20_tau7_T90_unmerged"]["dyadic_passes"] is True
    assert dyadic["H30_tau5_T89_merged"]["equal_fails"] is True and dyadic["H30_tau5_T89_merged"]["dyadic_passes"] is True
    lay16 = sig8_th["layout_16leaf_pareto_and_12leaf"]
    assert lay16["16_leaf_pareto_frontier_T4_5_6"] == [[32, 76, 136], [30, 78, 136], [26, 80, 136]]
    gf256 = sig8_th["gf256_deg17_modulus"]
    assert gf256["0x11b_aes"]["irreducible"] is True and gf256["0x11d"]["irreducible"] is False
    assert gf256["0x11d"]["roots"] == ["0x08", "0x47"]
    reexp = sig8_th["exact_reexpansion_count"]
    assert (reexp["7x19"]["max_post_grind_expansions"], reexp["6x21"]["max_post_grind_expansions"]) == (103, 104)
    pr_dp = sig8_th["random_subtree_pruning_and_dp"]
    assert pr_dp["arbitrary_partition_floors"]["L_le_2_20_w21"]["floor_B"] == 2062
    assert pr_dp["arbitrary_partition_floors"]["L_le_2_24_w21"]["floor_B"] == 1976
    assert pr_dp["intrinsic_17_pow8_T86"]["unavoidable_partition_loss_bits"] == 4.232874
    assert len(pr_dp["residual_5_uniform_2_24_checks"]) == 5
    assert all(row["excluded"] for row in pr_dp["residual_5_uniform_2_24_checks"])

    # 7. Track 7E Estimates & Phase 8 Cryptanalysis Addenda (computed directly from SHA-256-locked independent_estimators.py)
    assert te["kill_gates"]["Rank_Bal"]["verdict"] == "PARAMETER_BUMP_REQUIRED"
    phase8_addenda = _compute_phase8_addenda_from_estimators(REQUIRED_PROOF_AND_SCRIPT_SOURCES["independent_estimators_py"])
    assert phase8_addenda["support_minors_prop7"]["(a=8,b=1)"]["N_b_prop7"] == 2130945874916
    assert phase8_addenda["f2_binary_maxminors_a10"]["scores"]["w=2.3715"]["Q_rect_bits"] == 136.57
    assert phase8_addenda["f2_binary_maxminors_a10"]["scores"]["w=2.0"]["Q_rect_bits"] == 122.24
    assert phase8_addenda["gl8_mixed_rsl_s3"]["qbinom_8_3"] == 97155
    assert phase8_addenda["lwr_h549_sharpness_witness"]["decoded_symbol_for_0"] == 1
    assert phase8_addenda["alice_8col_rank_loss"]["log2_p_8cols"] == -83.0028

    return {
        "schema_version": "8.0.0",
        "project": (
            "InkPool / Aliquot Phase 8 Breakthrough Synthesis "
            "(Streaming 8.34x-17.69x, OP1 Blind CF H1+H2 211x, Lean 4 40/160 Closure, "
            "Exploratory Sub-30KB Dual KEM, & Proof/Cryptanalysis Audit Overhaul)"
        ),
        "platform_metadata": plat,
        "sources_verified": {k: meta["path"] for k, meta in sources_meta.items()},
        "sources_sha256": sources_meta,
        "cascade_inheritance_from_phase7": {
            "phase7_matrix_sha256": sources_meta["phase7_matrix"]["sha256"],
            "phase6_matrix_sha256": p7_mat["cascade_inheritance_from_phase6"]["phase6_matrix_sha256"],
            "phases_1_to_6_redteam_audited": p7_mat["cascade_inheritance_from_phase6"]["phases_1_to_6_redteam_audited"],
            "phases_1_to_6_cross_language_checks": p7_mat["cascade_inheritance_from_phase6"]["phases_1_to_6_cross_language_checks"],
            "phase7_dudect_targets": p7_mat["cascade_inheritance_from_phase6"]["phase7_dudect_targets"],
            "phase7_dudect_max_abs_t": p7_mat["cascade_inheritance_from_phase6"]["phase7_dudect_max_abs_t"],
            "phase8_dudect_targets": len(dudect8["targets"]),
            "phase8_dudect_max_abs_t": dudect8["max_observed_abs_t"],
            "phase8_dudect_all_passed": dudect8["all_passed"],
            "phase8_release_asm_div_idiv_count": 0,
        },
        "lean4_formal_verification_40_160": {
            "lean_version": lean["toolchain"]["lean_version"],
            "pinned_lean_semver": lean["toolchain"]["pinned_lean_semver"],
            "lean_module_count": lean_inv["lean_module_count"],
            "built_olean_count": lean_gates["built_olean_count"],
            "total_lines": lean_inv["total_lines"],
            "total_bytes": lean_inv["total_bytes"],
            "audited_theorems": len(lean_audit),
            "core_non_bridge_theorems": lean_core_count,
            "bridge_theorems": lean_bridge_count,
            "sorry_count": lean_gates["sorry_count"],
            "custom_axiom_count": lean_gates["custom_axiom_count"],
            "native_decide_count": lean_gates["native_decide_count"],
            "uniform_grid_optimality_L20": unif_l20,
            "uniform_grid_optimality_L24": unif_l24,
            "random_subtree_pruning": pruning_lean,
            "grassmann_u2lu1_linear_algebra": grassmann_lean,
            "bridge4_keepmask_guard_255_sound": True,
        },
        "track_p8_streaming_and_hardening": {
            "microbenchmarks": micro,
            "total_speedup_range_x": [min(speedups_total), max(speedups_total)],
            "signature_profiles": {
                name: {
                    "pk_bytes": prof["pk_bytes"],
                    "sk_bytes": prof["sk_bytes"],
                    "sig_bytes": prof["sig_bytes"],
                    "bit_exact_p7_parity": prof["bit_exact_p7_parity"],
                    "after_sign_ms": prof["after_sign_ms"],
                    "after_verify_ms": prof["after_verify_ms"],
                    "after_total_ms": prof["after_total_ms"],
                    "vs_phase7_before": prof["vs_phase7_before"],
                    "sign_delta_kib": prof["external_peak_rss_os"]["sign_delta_kib"],
                    "verify_delta_kib": prof["external_peak_rss_os"]["verify_delta_kib"],
                    "under_200_kib_budget": prof["external_peak_rss_os"]["under_200_kib_budget"],
                }
                for name, prof in sig_profs.items()
            },
            "security_hardening_gates": {
                "s1a_b1_full_ct_rejection": {
                    "api": "encaps_v8_with_seed / decaps_v8_ct (AliquotV8Dual-Rej|)",
                    "wire_overhead_bytes": 0,
                    "decaps_overhead_pct": micro["s1a_b1_overhead_pct"],
                },
                "s3_a6_lwr_192bit_sort": {
                    "api": "sample_fixed_histogram_l1_shell_ct_192bit",
                    "p_tie": "2^-173.236",
                    "overhead_pct": micro["s3_a6_overhead_pct"],
                },
                "s3_a9_gabidulin_slot_guard": "2 * k_g + 3 * t_rank < 255 (byte-identical inkpool_v5_rs & h4_4_noise_xx_rs)",
                "dudect": dudect8,
                "release_asm_audit": asm8,
            },
        },
        "track_p8_op1_blind_cf_h1_h2": {
            "s4_audit_regressions": s4,
            "zerogrind_cf_h1": {
                "profile": m_h1["profile"],
                "cf_profile": m_h1["cf_profile"],
                "tau": m_h1["tau"],
                "k_depths": m_h1["k_depths"],
                "total_leaves": m_h1["total_leaves"],
                "b_chal_bits": m_h1["b_chal_bits"],
                "t_open": m_h1["t_open"],
                "w_grind": m_h1["w_grind"],
                "pk_bytes": m_h1["pk_bytes"],
                "sk_bytes": m_h1["sk_bytes"],
                "sig_bytes": m_h1["sig_bytes"],
                "n_rain128_evals": m_h1["n_rain128_evals"],
                "j_hcom": m_h1["j_hcom"],
                "j_total": m_h1["j_total"],
                "total_gf128_mul_triples": m_h1["total_gf128_mul_triples"],
                "baseline_gf128_mul_triples": m_h1["baseline_gf128_mul_triples"],
                "triple_reduction_factor": m_h1["triple_reduction_factor"],
                "offline_ferret_mascot_GB": round(
                    m_h1["prep_cost_model"]["preprocessing_regimes"]["Ferret_sVOLE_SilentMASCOT_0Ring"]["total_GB"], 2
                ),
                "offline_single_corr_tau4_GB": m_h1["prep_cost_model"]["mascot_single_correction_sensitivity"][
                    "single_correction_tau4"
                ]["total_GB"],
                "offline_single_corr_tau3_GB": m_h1["prep_cost_model"]["mascot_single_correction_sensitivity"][
                    "single_correction_tau3"
                ]["total_GB"],
                "online_wire_rounds": l_h1["wire_rounds"],
                "online_total_bytes": l_h1["total_online_bytes"],
                "online_total_MB": l_h1["total_online_MB"],
                "public_W_Xrho_openings": l_h1["public_W_Xrho_openings"],
                "post_release_aborts_possible": l_h1["post_release_aborts_possible"],
                "bit_exact_single_party_parity": l_h1["bit_exact_single_party_parity"],
                "active_tamper_caught": h1["active_tamper_suite"]["caught_total"],
                "bb_omuf_malicious_zero_oracle_aborts": h1["black_box_concurrent_omuf_suite"][
                    "malicious_aborted_zero_oracle_queries"
                ],
                "hvzk_and_2fork_extracted": h1["hvzk_and_2fork_extraction"]["extracted_matches_sk"],
                "blindness_abort_identical": h1["blindness_unlinkability_suite"]["malicious_abort_identical_across_m0_m1"],
            },
            "zerogrind_cf_h2_rank837": {
                "tensor_exhaustive_verification": h2_tv,
                "cot_syndrome_and_triple_soundness": h2["cot_syndrome_and_triple_soundness"],
                "h2_standalone_zerogrind_cf_128": h2_ca["h2_standalone_zerogrind_cf_128"],
                "h1_plus_h2_composed": h2_ca["h1_plus_h2_composed"],
            },
        },
        "track_p8_exploratory_sub30kb_dual_kem": {
            "research_status": "EXPLORATORY_CRYPTOANALYSIS_PENDING",
            "lwr35_dfr0": kem8["lwr35_dfr0"],
            "mrd_e2_exhaustive": mrd_e2,
            "duals": kem8["duals"],
            "hyp1_paired_127_dual944_bytes": kem8["hyp1_paired_127_dual944_bytes"],
            "v7_am_gm_floor": kem8["v7_am_gm_floor"],
            "q128_conditional_barrier": kem8["q128_conditional_barrier"],
            "candid_prop7_mm_cryptanalysis": kem8["cryptanalysis"],
        },
        "track_p8_signature_theory": sig8_th,
        "track_7e_phase8_cryptanalysis_addenda": {
            "track_7e_rank_bal_verdict": te["kill_gates"]["Rank_Bal"]["verdict"],
            "phase8_addenda": phase8_addenda,
        },
        "proof_audits_and_overhaul_status": {
            "conjecture_4_5_dual_cca": {
                "classical_rom": "PROVED_UNIFIED_COUPLING_FACTOR1_AND_RESTRICTED_6RO_V8_ZERO_EPS_CT",
                "qrom": "CONDITIONAL_AHU19_TWO_SIDED_EXPANSION_DS_CPA_EMBEDDING_AND_V8_EPS_CT_0",
                "grassmann_u2lu1_m173_joint_tvd": m173_certs["joint_union_bound"],
            },
            "op7_lrs_security": {
                "anonymity": "TIGHTENED_2QU_VIA_H_RAND_ADAPTIVE_CORRUPTIONS",
                "non_frameability": "PROVED_WITH_EXPLICIT_QS_AS_KOW",
                "qrom_tradeoff_m_pk_424_vs_520": "53B_CAT1_VS_65B_Q128_N_ITER_2P128_151",
            },
            "commit_first_blind_2pc": {
                "omuf_theorem1_vs_theorem2_scope": "SEPARATED_CONCRETE_CIRCUIT_SHAKE_RO_VS_IDEALIZED_CH2_RO",
                "active_beaver_opening_residual": "2(q-1)/q^2 (~2^-127) statistical malicious-abort hybrid",
            },
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Build or byte-verify Phase 8 breakthrough comparison matrix.")
    parser.add_argument("--check-sources", action="store_true", help="Check availability of required Phase 6/7/8 ledgers.")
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
        total_sources = len(REQUIRED_JSON_SOURCES) + len(REQUIRED_PROOF_AND_SCRIPT_SOURCES)
        print(
            f"[PASS] {OUTPUT_PATH} verified 100% byte-for-byte ({len(serialized_bytes)} bytes) "
            f"against all {total_sources} verified Phase 6/7/8 ledgers, proofs & estimators!"
        )
        return 0

    OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT_PATH.write_bytes(serialized_bytes)
    print(f"[DONE] Wrote {OUTPUT_PATH} ({len(serialized_bytes)} bytes).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
