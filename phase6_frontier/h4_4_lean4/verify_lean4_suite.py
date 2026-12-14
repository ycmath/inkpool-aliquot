#!/usr/bin/env python3
"""
Checkout-portable, cross-OS Lean 4 verification & axiom-audit harness for Track H4.4 (`InkPoolProofs`).

Executes real toolchain checks (`lean --version` pinned semver match against `lean-toolchain`,
`lake --version`, `lake build`, `lake env lean --stdin` `#print axioms` across all 160 audited
declarations: 76 core + 84 bridge), performs a nested-comment-aware lexical hygiene scan of all 40
`.lean` modules (`0 sorry`, `0 admit`, `0 custom axiom`, `0 native_decide`, `0 opaque`,
`0 @[extern]`, `0 @[implemented_by]`, `0 unsafe`), and either writes or portably verifies
(`--verify-only`) `results/phase6_h4_4_lean4_verification.json` across Linux, macOS, and Windows.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

LEAN_PROJECT_DIR = Path(__file__).resolve().parent
INKPOOL_ROOT = LEAN_PROJECT_DIR.parents[1]
OUTPUT_JSON = INKPOOL_ROOT / "results" / "phase6_h4_4_lean4_verification.json"

ALLOWED_STANDARD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]

PORTABLE_CHECKED_KEYS = [
    "schema_version",
    "track",
    "deliverable",
    "project_dir",
    "toolchain",
    "hard_gates",
    "source_inventory",
    "verified_pillars",
    "theorem_axiom_audit",
]

AUDITED_THEOREMS: list[str] = [
    # Pillar 1 — Theorem P5-5A.1 Universal Signature Floor, Random Subtree Pruning & Uniform-Grid L<=2^24 Optimality (43 theorems)
    "InkPoolProofs.TheoremP5_5A1.two_pow_pred_ge_self",
    "InkPoolProofs.TheoremP5_5A1.two_pow_pred_gt_self",
    "InkPoolProofs.TheoremP5_5A1.lemma_p5_5a3_integer_log2",
    "InkPoolProofs.TheoremP5_5A1.lemma_p5_5a3_rational_cross_mul",
    "InkPoolProofs.TheoremP5_5A1.treeDP_eq_steinerSubsetCount",
    "InkPoolProofs.TheoremP5_5A1.brute_vs_dp_crosscheck_L5_L16",
    "InkPoolProofs.TheoremP5_5A1.kLimb_mul_conv",
    "InkPoolProofs.TheoremP5_5A1.kCheckCombLeSimple_sound",
    "InkPoolProofs.TheoremP5_5A1.topOctave_4way_sound",
    "InkPoolProofs.TheoremP5_5A1.fpComb_sound",
    "InkPoolProofs.TheoremP5_5A1.fpDom_prefixSum_bound",
    "InkPoolProofs.TheoremP5_5A1.kz20_and_grinding_imply_steinerThreshold",
    "InkPoolProofs.TheoremP5_5A1.theorem_p5_5a1_universal_floor_L20",
    "InkPoolProofs.TheoremP5_5A1.theorem_p5_5a1_universal_floor_L30",
    "InkPoolProofs.TheoremP5_5A1.corollary_p5_5a5_merged67_floor_L20",
    "InkPoolProofs.SteinerInterleaved.repTreeDP_eq_repSubsetCount",
    "InkPoolProofs.SteinerInterleaved.interleavedCumCount_le_steinerCumCount",
    "InkPoolProofs.UniformGridOptL20.uniform_grid_opt_L20_w21",
    "InkPoolProofs.UniformGridOptL20.uniform_grid_opt_L20_w16",
    "InkPoolProofs.UniformGridOptL20.uniform_grid_opt_L20_witness",
    "InkPoolProofs.UniformGridOptL20.uniform_grid_opt_L20_verified",
    "InkPoolProofs.RandomSubtreePruning.unionInternal_eq_steinerCover_add",
    "InkPoolProofs.RandomSubtreePruning.small_tau_count_le",
    "InkPoolProofs.RandomSubtreePruning.pruning_inequality_universal",
    "InkPoolProofs.RandomSubtreePruning.pruning_inequality_half",
    "InkPoolProofs.RandomSubtreePruning.arbitrary_partition_floor_L20_w21",
    "InkPoolProofs.RandomSubtreePruning.arbitrary_partition_floor_L20_w21_canonicalHeap",
    "InkPoolProofs.RandomSubtreePruning.arbitrary_partition_floor_L20_w16",
    "InkPoolProofs.RandomSubtreePruning.arbitrary_partition_floor_L24_w21",
    "InkPoolProofs.RandomSubtreePruning.arbitrary_partition_floor_L24_w21_canonicalHeap",
    "InkPoolProofs.RandomSubtreePruning.arbitrary_partition_floor_L24_w16",
    "InkPoolProofs.RandomSubtreePruning.arb_vs_uniform_L20_gap_80B",
    "InkPoolProofs.RandomSubtreePruning.perfectTree20_m8_T86_exact",
    "InkPoolProofs.RandomSubtreePruning.unavoidable_coloring_loss_17_8",
    "InkPoolProofs.RandomSubtreePruning.unavoidable_coloring_loss_17_8_canonical",
    "InkPoolProofs.UniformGridOptL24.uniform_grid_opt_L24_5pruning_checks",
    "InkPoolProofs.UniformGridOptL24.uniform_grid_opt_L24_5dp_checks",
    "InkPoolProofs.UniformGridOptL24.uniform_grid_opt_L24_w21",
    "InkPoolProofs.UniformGridOptL24.uniform_grid_opt_L24_w16",
    "InkPoolProofs.UniformGridOptL24.uniform_grid_opt_L24_w21_any",
    "InkPoolProofs.UniformGridOptL24.uniform_grid_opt_L24_w16_any",
    "InkPoolProofs.UniformGridOptL24.uniform_grid_opt_L24_witness",
    "InkPoolProofs.UniformGridOptL24.uniform_grid_opt_L24_verified",
    # Pillar 2 — Aliquot Deterministic Zero-DFR, Extension Degree & U_2 L U_1 Grassmannian Bound (23 theorems)
    "InkPoolProofs.AliquotZeroDFR.holder_l1_linf_bound",
    "InkPoolProofs.AliquotZeroDFR.aliquot_lwr_worst_case_numeric",
    "InkPoolProofs.AliquotZeroDFR.aliquot_lwr_total_error_bound",
    "InkPoolProofs.AliquotZeroDFR.decodeNibble4q_exact_all_16",
    "InkPoolProofs.AliquotZeroDFR.aliquot_lwr_end_to_end_exact_dfr_zero",
    "InkPoolProofs.AliquotZeroDFR.aliquot_rank_v5_error_subspace_bound",
    "InkPoolProofs.AliquotZeroDFR.gabidulin_unique_decoding_zero_dfr",
    "InkPoolProofs.AliquotZeroDFR.aliquot_rank_v5_all_profiles_verified",
    "InkPoolProofs.AliquotZeroDFR.opus_lemma_6_2_extension_degree_floor",
    "InkPoolProofs.AliquotZeroDFR.aliquot_rank_v7_bal_lane4_verified",
    "InkPoolProofs.GrassmannU2LU1.u2lu1_fullRank",
    "InkPoolProofs.GrassmannU2LU1.grassmann_u2lu1_tv_bound",
    "InkPoolProofs.GrassmannU2LU1.grassmann_u2lu1_pr_e0",
    "InkPoolProofs.GrassmannU2LU1.grassmann_u2lu1_pr_e0_excess",
    "InkPoolProofs.GrassmannU2LU1.u2lu1_pr_e0_m4_d2",
    "InkPoolProofs.GrassmannU2LU1.u2lu1_pr_e0_m4_d2_excess",
    "InkPoolProofs.GrassmannU2LU1.u2lu1_tv_m4_d2_analytic",
    "InkPoolProofs.GrassmannU2LU1.u2lu1_m4_d2_exhaustive_decide",
    "InkPoolProofs.GrassmannU2LU1.grassmann_m173_d9_tv_bound",
    "InkPoolProofs.GrassmannU2LU1.grassmann_m173_d8_tv_bound",
    "InkPoolProofs.GrassmannU2LU1.grassmann_m173_d11_tv_bound",
    "InkPoolProofs.GrassmannU2LU1.grassmann_m173_joint_tv_bound",
    "InkPoolProofs.GrassmannU2LU1.grassmann_m173_prose_3dec_reverse_bounds",
    # Pillar 3 — Nyberg S-Box & H3.4 Tensor One-Hot Orthogonality (10 theorems)
    "InkPoolProofs.NybergAndTensor.instIsCharTwoFieldBool",
    "InkPoolProofs.NybergAndTensor.nyberg_sbox_gadget_any_field",
    "InkPoolProofs.NybergAndTensor.nyberg_sbox_gadget_char2",
    "InkPoolProofs.NybergAndTensor.nyberg_sbox_gadget_plus_one_any_field",
    "InkPoolProofs.NybergAndTensor.nyberg_sbox_unique_witness_char2",
    "InkPoolProofs.NybergAndTensor.h34_onehot_orthogonality_any_field",
    "InkPoolProofs.NybergAndTensor.h34_onehot_orthogonality_soundness_char2",
    "InkPoolProofs.NybergAndTensor.char2_odd_weight3_forgery_impossible",
    "InkPoolProofs.NybergAndTensor.char2_without_orthogonality_weight3_trap",
    "InkPoolProofs.NybergAndTensor.h34_rank4_tensor_selector_unique",
    # Pillar 4 — Implementation Bridge 1: Non-Full-Ring Prefix Guard (6 theorems)
    "InkPoolProofs.Bridge1PrefixGuard.radix32_digits_bitmask_eq_rust",
    "InkPoolProofs.Bridge1PrefixGuard.lex_prefix_4d_radix32_iff",
    "InkPoolProofs.Bridge1PrefixGuard.h34_nonfull_ring_prefix_guard_iff",
    "InkPoolProofs.Bridge1PrefixGuard.h34_nonfull_ring_tensor_end_to_end_soundness",
    "InkPoolProofs.Bridge1PrefixGuard.h34_nonfull_ring_completeness_and_oob_rejection",
    "InkPoolProofs.Bridge1PrefixGuard.h34_nonfull_ring_tensor_contraction_eq_pk",
    # Pillar 4 — Implementation Bridge 2: 3-VOLE & 2-Lane 6-Mask HVZK Bijection (9 theorems)
    "InkPoolProofs.Bridge2VoleMaskHVZK.even_order_b3_deanonymization_leak",
    "InkPoolProofs.Bridge2VoleMaskHVZK.even_order_b3_poly_coeff3_leak",
    "InkPoolProofs.Bridge2VoleMaskHVZK.deg4_qs_single_lane_verifier_completeness",
    "InkPoolProofs.Bridge2VoleMaskHVZK.deg4_qs_3vole_bijection_U",
    "InkPoolProofs.Bridge2VoleMaskHVZK.deg4_qs_3vole_bijection_V",
    "InkPoolProofs.Bridge2VoleMaskHVZK.deg4_qs_perfect_hvzk_witness_hiding",
    "InkPoolProofs.Bridge2VoleMaskHVZK.deg4_qs_two_lane_6mask_hvzk_bijection",
    "InkPoolProofs.Bridge2VoleMaskHVZK.deg4_qs_two_lane_perfect_hvzk_witness_hiding",
    "InkPoolProofs.Bridge2VoleMaskHVZK.h34_stage1_two_lane_union_bound_verified",
    # Pillar 4 — Implementation Bridge 3: LWR i32/u32/i64 Overflow-Free Refinement (11 theorems)
    "InkPoolProofs.Bridge3LwrMachineRefinement.int32_toUInt32_and_mask_eq_emod",
    "InkPoolProofs.Bridge3LwrMachineRefinement.uint32_sub_and_mask_eq_emod",
    "InkPoolProofs.Bridge3LwrMachineRefinement.int64_and_mask_eq_emod",
    "InkPoolProofs.Bridge3LwrMachineRefinement.int64_nonneg_shiftRight_eq_ediv",
    "InkPoolProofs.Bridge3LwrMachineRefinement.prefixDotI32_no_overflow_and_eq",
    "InkPoolProofs.Bridge3LwrMachineRefinement.axpy4_i32_block_no_overflow",
    "InkPoolProofs.Bridge3LwrMachineRefinement.axpy4_i32_loop_no_overflow_and_eq",
    "InkPoolProofs.Bridge3LwrMachineRefinement.aliquot_lwr_production_i32_i64_bounds_numeric",
    "InkPoolProofs.Bridge3LwrMachineRefinement.aliquot_lwr_rust_i32_u32_refines_zero_dfr",
    "InkPoolProofs.Bridge3LwrMachineRefinement.aliquot_lwr_i64_refines_zero_dfr",
    "InkPoolProofs.Bridge3LwrMachineRefinement.aliquot_v6_cat1_tail_padding_zero_rust",
    # Pillar 4 — Implementation Bridge 4: Bit-Sliced Karatsuba Kötter-Loidreau & Packed Refinement <-> Gabidulin MRD (58 declarations)
    "InkPoolProofs.Bridge4FrobOrder.gf2_31_frobenius_order_verified",
    "InkPoolProofs.Bridge4FrobOrder.gf2_151_frobenius_order_verified",
    "InkPoolProofs.Bridge4FrobOrder.gf2_173_frobenius_order_verified",
    "InkPoolProofs.Bridge4GabidulinDecoder.lane4_interleaved_slot_disjointness",
    "InkPoolProofs.Bridge4GabidulinDecoder.lane4_all_production_profiles_disjoint",
    "InkPoolProofs.Bridge4GabidulinDecoder.lane4Shl2_getBit_spec",
    "InkPoolProofs.Bridge4GabidulinDecoder.f2PolyMul_zero_pad",
    "InkPoolProofs.Bridge4GabidulinDecoder.karatsuba_split_exact_f2",
    "InkPoolProofs.Bridge4GabidulinDecoder.karatsuba_split_general_exact_f2",
    "InkPoolProofs.Bridge4GabidulinDecoder.frobPow_inv_shift",
    "InkPoolProofs.Bridge4GabidulinDecoder.linPoly_zero_of_indep_roots",
    "InkPoolProofs.Bridge4GabidulinDecoder.gabidulinCode_isMRDCode",
    "InkPoolProofs.Bridge4GabidulinDecoder.kl_run_invariant",
    "InkPoolProofs.Bridge4GabidulinDecoder.kl_win_key_equation_and_nonzero",
    "InkPoolProofs.Bridge4GabidulinDecoder.frobNormalize_sound",
    "InkPoolProofs.Bridge4GabidulinDecoder.oreQDivBacksub_exact",
    "InkPoolProofs.Bridge4GabidulinDecoder.gabidulin_kl_decoder_mrd_bridge_zero_dfr",
    "InkPoolProofs.Bridge4GabidulinDecoder.aliquot_v6_cat1_k1_in_150_2_subcode_bridge",
    "InkPoolProofs.Bridge4GabidulinDecoder.klTruncRun_win_eq_klRun_win",
    "InkPoolProofs.Bridge4GF2Instances.instIsCharTwoFieldGF2Mod",
    "InkPoolProofs.Bridge4GF2Instances.gfBasis_f2LinIndep",
    "InkPoolProofs.Bridge4GF2Instances.gfMod_frobPow_deg_eq_self",
    "InkPoolProofs.Bridge4GF2Instances.rabin_prime_deg_irreducible",
    "InkPoolProofs.Bridge4GF2Instances.polyF31_irreducible",
    "InkPoolProofs.Bridge4GF2Instances.polyF151_irreducible",
    "InkPoolProofs.Bridge4GF2Instances.polyF173_irreducible",
    "InkPoolProofs.Bridge4GF2Instances.gf2_151_gabidulin_150_2_concrete_mrd_bridge",
    "InkPoolProofs.Bridge4GF2Instances.gf2_173_gabidulin_168_2_concrete_mrd_bridge",
    "InkPoolProofs.Bridge4GF2Instances.gf2_31_gabidulin_30_9_concrete_mrd_bridge",
    "InkPoolProofs.Bridge4GF2Instances.klTruncDecodeExec_eq_klTruncDecode",
    "InkPoolProofs.Bridge4GF2Instances.gf2_5_nonzero_error_live_decode_verified",
    "InkPoolProofs.Bridge4Packed.getSlot_bsXor",
    "InkPoolProofs.Bridge4Packed.getSlot_bsMaskSelect",
    "InkPoolProofs.Bridge4Packed.getSlot_bsSelectVec",
    "InkPoolProofs.Bridge4Packed.getSlot_bsShl2",
    "InkPoolProofs.Bridge4Packed.getSlotMod_bsMulMod",
    "InkPoolProofs.Bridge4Packed.getSlotMod_bsSq",
    "InkPoolProofs.Bridge4Packed.bsSq151Fast_eq_bsSq",
    "InkPoolProofs.Bridge4Packed.gfWordsCtNz_iff",
    "InkPoolProofs.Bridge4Packed.gfWordsCtSelect_eq",
    "InkPoolProofs.Bridge4Packed.lane4_strict_slot_disjointness",
    "InkPoolProofs.Bridge4Packed.lane4_rust_tight_slot_bound",
    "InkPoolProofs.Bridge4Packed.lane4_keepMask_boundary_255_sharp",
    "InkPoolProofs.Bridge4Packed.lane4_keepMask_guard_255_sound",
    "InkPoolProofs.Bridge4Packed.packedInit_clean_and_refines",
    "InkPoolProofs.Bridge4Packed.packedStep_clean_and_refines",
    "InkPoolProofs.Bridge4Packed.packedRun_clean_and_refines",
    "InkPoolProofs.Bridge4Packed.packedSelectWin_refines",
    "InkPoolProofs.Bridge4Packed.packedFrobNormalize_refines",
    "InkPoolProofs.Bridge4Packed.oreQDivBacksubPacked_eq",
    "InkPoolProofs.Bridge4Packed.packedDecode_eq_klTruncDecode",
    "InkPoolProofs.Bridge4Packed.packedDecode151_exact_zero_dfr",
    "InkPoolProofs.Bridge4Packed.packedDecode151Fast_exact_zero_dfr",
    "InkPoolProofs.Bridge4Packed.packedDecode151_cat1_k1_subcode_zero_dfr",
    "InkPoolProofs.Bridge4Packed.packedDecode173_exact_zero_dfr",
    "InkPoolProofs.Bridge4Packed.packedDecode173_rank_v7_bal_lane4_zero_dfr",
    "InkPoolProofs.Bridge4Packed.packedDecode31_exact_zero_dfr",
    "InkPoolProofs.Bridge4Packed.packedDecode_gf2_5_live_verified",
]


def build_verified_pillars() -> dict[str, Any]:
    """Return the canonical portable specification of all 4 verified Lean 4 pillars."""
    return {
        "pillar_1_theorem_p5_5a1": {
            "module": "InkPoolProofs.TheoremP5_5A1",
            "certificate_modules": [
                "InkPoolProofs.SteinerCertData",
                "InkPoolProofs.SteinerKDefs",
                "InkPoolProofs.SteinerFPDefs",
                "InkPoolProofs.SteinerV0A",
                "InkPoolProofs.SteinerV0B",
                "InkPoolProofs.SteinerV0C",
                "InkPoolProofs.SteinerV0D",
                "InkPoolProofs.SteinerV0E",
                "InkPoolProofs.SteinerVerify0",
                "InkPoolProofs.SteinerVerify1",
                "InkPoolProofs.SteinerVerify2",
                "InkPoolProofs.SteinerVerify3",
                "InkPoolProofs.SteinerVerify4",
                "InkPoolProofs.SteinerVerify5",
            ],
            "cost_model": {
                "salt_plus_c2_plus_pow_fixed_bytes": 52,
                "ggm_seed_bytes": 16,
                "leaf_crhf_commitment_bytes": 32,
                "tcith_per_rep_overhead_bytes": 49,
                "merged_per_rep_overhead_bytes": 64,
                "merged_v5_1_upgraded_per_rep_overhead_bytes": 67,
                "w_grind_cap_log2": 25,
                "steiner_threshold_tcith": "2^tau * 2^103",
                "steiner_threshold_merged": "2 * 2^103",
            },
            "universal_lower_bounds_proved": {
                "L_le_2_pow_20": {
                    "dyadic_intervals_certified": 23,
                    "quantifier_scope": "forall L in [1, 2^20], forall tau >= 1, forall tOpen >= 0",
                    "w_ge_0": {"TCitH_bytes": 1820, "Merged64_bytes": 1828, "Merged67_bytes": 1828},
                    "w_ge_16": {"TCitH_bytes": 1948, "Merged64_bytes": 1956, "Merged67_bytes": 1956},
                    "w_ge_21": {"TCitH_bytes": 1988, "Merged64_bytes": 1991, "Merged67_bytes": 1991},
                },
                "L_le_2_pow_30": {
                    "dyadic_intervals_certified": 33,
                    "quantifier_scope": "forall L in [1, 2^30], forall tau >= 1, forall tOpen >= 0",
                    "w_ge_0": {"TCitH_bytes": 1786, "Merged64_bytes": 1796},
                    "w_ge_16": {
                        "TCitH_bytes": 1881,
                        "Merged64_bytes": 1892,
                        "exceeds_1_8_KiB_1843B": True,
                        "exceeds_1800B": True,
                    },
                    "w_ge_21": {"TCitH_bytes": 1906, "Merged64_bytes": 1917},
                },
            },
            "lemma_p5_5a3_k_ary_efficiency": {
                "exponential_form": "forall k >= 2, k <= 2^(k - 1)",
                "strict_binary_optimality": "forall k >= 3, k < 2^(k - 1)",
                "integer_log2_form": "forall k >= 2, 16 * Nat.log2 k <= 16 * (k - 1)",
                "rational_cross_multiplied_form": "forall k >= 2, 2^a <= k^b -> 16 * a <= 16 * b * (k - 1)",
            },
            "uniform_grid_optimality_L20": {
                "module": "InkPoolProofs.UniformGridOptL20",
                "certificate_modules": [
                    "InkPoolProofs.SteinerInterleaved",
                    "InkPoolProofs.SteinerSymHelpers",
                    "InkPoolProofs.SteinerGrid13_14",
                    "InkPoolProofs.SteinerGrid7",
                    "InkPoolProofs.SteinerGrid8",
                    "InkPoolProofs.SteinerGrid9",
                    "InkPoolProofs.SteinerGrid10",
                    "InkPoolProofs.SteinerGrid11",
                    "InkPoolProofs.SteinerGrid12",
                ],
                "quantifier_scope": "forall tau >= 1, K >= 1, tOpen >= 0 with K * 2^tau <= 2^20 and interleaved Steiner threshold >= 2^103",
                "steiner_grid_13_14_scope": "SteinerGrid13_14 Layer 1a/1b: w >= 21 handles tau >= 14, w >= 16 handles tau >= 15",
                "w_ge_21_TCitH_bytes": 2142,
                "w_ge_16_TCitH_bytes": 2107,
                "tight_witness": {"tau": 7, "K": 17, "tOpen": 100, "L": 917504},
            },
            "random_subtree_pruning": {
                "module": "InkPoolProofs.RandomSubtreePruning",
                "pruning_inequality": "A_T * tau^tau * a^(T + tau - 1) * b^(H * tau) <= momentR a b H tau * b^(T + tau - 1) for z = a/b in [1/2, 1)",
                "certified_arbitrary_partition_floors": {
                    "L_le_2_pow_20": {
                        "w_ge_21_TCitH_bytes": 2062,
                        "w_ge_16_TCitH_bytes": 2027,
                        "uniform_vs_arbitrary_gap_bytes": 80,
                    },
                    "L_le_2_pow_24": {
                        "w_ge_21_TCitH_bytes": 1976,
                        "w_ge_16_TCitH_bytes": 1946,
                    },
                },
                "unavoidable_coloring_loss_17_8": {
                    "M_2pow20_8_86": "2744470056250970054305056175292416",
                    "strict_loss_gt_bits": "4.2328 (5291/1250)",
                    "certified_inequality": "2^5291 * A_86(tr)^1250 < M_{2^20, 8}(86)^1250 for all 8-colorings of height <= 20 binary trees",
                },
            },
            "uniform_grid_optimality_L24": {
                "module": "InkPoolProofs.UniformGridOptL24",
                "quantifier_scope": "forall tau >= 1, K >= 1, tOpen >= 0 with tau * 2^K <= 2^24 and interleaved Steiner threshold >= 2^103",
                "w_ge_21_TCitH_bytes": 2056,
                "w_ge_16_TCitH_bytes": 2026,
                "tight_witness": {"tau": 6, "K": 21, "tOpen": 99, "L": 12582912},
                "pruning_checks_certified": 5,
                "residual_dp_exclusions_certified": [
                    "(6, 19, 98)",
                    "(6, 20, 98)",
                    "(6, 21, 98)",
                    "(7, 18, 94)",
                    "(7, 19, 94)",
                ],
            },
        },
        "pillar_2_aliquot_zero_dfr": {
            "module": "InkPoolProofs.AliquotZeroDFR",
            "additional_modules": ["InkPoolProofs.GrassmannU2LU1"],
            "lwr_zero_dfr": {
                "parameters": {"s": 8, "q": 131072, "p": 16384, "p_v": 256, "l1_weight_cap": 548},
                "worst_case_delta_tot_bound": 16367,
                "half_decision_cell_4q": 16384,
                "deterministic_margin_units": 17,
                "nibble_alphabet_size": 16,
                "dfr": 0,
            },
            "rank_gabidulin_zero_dfr": {
                "profiles_verified": {
                    "Aliquot-Rank-v5-Bal": {"err_rank_bound": 74, "t_gab": 74, "m": 151, "dfr": 0},
                    "Aliquot-Rank-v5-CompactPK": {"err_rank_bound": 83, "t_gab": 83, "m": 173, "dfr": 0},
                    "Aliquot-Rank-v5-StdE2": {"err_rank_bound": 80, "t_gab": 83, "m": 173, "dfr": 0},
                    "Aliquot-v6-Dual-Cat1-Rank": {"err_rank_bound": 74, "t_gab": 74, "m": 151, "dfr": 0},
                    "Aliquot-Rank-v7-Bal-Lane4": {
                        "err_rank_bound": 83,
                        "t_gab": 83,
                        "m": 173,
                        "N_gab": 168,
                        "K_gab": 2,
                        "slot_usage": 253,
                        "dfr": 0,
                    },
                },
                "opus_lemma_6_2_floor": {
                    "general_m_lower_bound": 149,
                    "prime_m_lower_bound": 151,
                },
            },
            "grassmann_u2lu1_linear_algebra": {
                "module": "InkPoolProofs.GrassmannU2LU1",
                "unconditional_full_rank": True,
                "analytic_tv_bound": "Delta(D_d, U_d) <= 1 - prod_{i=0}^{d-1}(1 - 2^{i-(m-d)}) <= (2^d - 1)/2^{m-d} < 2^{2d-m}",
                "exact_first_coordinate_bias": "Pr[e_0 in F] = (2^d - 1)/2^m + 2^{d - 2m} > (2^d - 1)/(2^m - 1) for 2 <= d <= m",
                "m4_d2_exhaustive_decide": {
                    "gr_card": 35,
                    "u2lu1_total_weight": 262144,
                    "pr_1_in_F": "53248/262144 = 13/64",
                    "exact_tv": "61/2240 <= 5/8",
                    "l1_sum": 499712,
                },
                "production_m173_certificates": {
                    "d9_r164": {"dyadic_bound": "< 2^{-155}", "tight_bound": "< 2^{-155.0028}", "weierstrass_exceeds": "2^{-155.003}"},
                    "d8_r165": {"dyadic_bound": "< 2^{-157}", "tight_bound": "< 2^{-157.0056}", "weierstrass_exceeds": "2^{-157.006}"},
                    "d11_r162": {"dyadic_bound": "< 2^{-151}", "tight_bound": "< 2^{-151.0007}", "weierstrass_exceeds": "2^{-151.001}"},
                    "joint_union_bound": "<= 17653 / 2^165 < 2^{-150.892}",
                },
            },
        },
        "pillar_3_nyberg_and_tensor": {
            "module": "InkPoolProofs.NybergAndTensor",
            "lemma_p5c_3_nyberg_gadget": {
                "arbitrary_field_proved": True,
                "char2_field_proved": True,
                "unique_witness_for_every_X_proved": True,
            },
            "h3_4_tensor_onehot_orthogonality": {
                "char2_unique_selector_proved": True,
                "char2_odd_weight3_forgery_impossible_proved": True,
                "without_orthogonality_weight3_counterexample_proved": True,
                "rank4_tensor_fin32_pow_4_R_1048576_unique_proved": True,
            },
        },
        "pillar_4_implementation_bridges": {
            "modules": [
                "InkPoolProofs.Bridge1PrefixGuard",
                "InkPoolProofs.Bridge2VoleMaskHVZK",
                "InkPoolProofs.Bridge3LwrMachineRefinement",
                "InkPoolProofs.Bridge4FrobOrder",
                "InkPoolProofs.Bridge4GabidulinDecoder",
                "InkPoolProofs.Bridge4GF2Instances",
                "InkPoolProofs.Bridge4PackedLayer4A",
                "InkPoolProofs.Bridge4PackedLayer4B",
                "InkPoolProofs.Bridge4PackedRefinement",
            ],
            "bridge_1_nonfull_ring_prefix_guard": {
                "module": "InkPoolProofs.Bridge1PrefixGuard",
                "rust_python_targets": [
                    "phase5_horizon/analysis/axis5c_privacy_design.py:2682-2696",
                    "phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs:3857-3885",
                ],
                "ring_size_range_proved": "forall R in [1, 32^4 = 1,048,576]",
                "bitmask_radix32_equivalence_proved": True,
                "lexicographic_prefix_iff_proved": True,
                "soundness_completeness_and_oob_rejection_proved": True,
                "padded_ring_tensor_contraction_authenticity_proved": True,
            },
            "bridge_2_deg4_qs_3vole_and_2lane_6mask_hvzk": {
                "module": "InkPoolProofs.Bridge2VoleMaskHVZK",
                "rust_python_targets": [
                    "phase5_horizon/analysis/axis5c_privacy_design.py:1555-1615",
                    "phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs:2241-2304",
                ],
                "batching_algebra": "F_{2^128} x F_{2^128} (two independently weighted GF(2^128) lanes)",
                "even_order_b3_deanonymization_obstruction_proved": True,
                "even_order_b3_derived_from_4d_poly_coeff3_proved": True,
                "single_lane_3vole_upper_triangular_bijection_U_and_V_proved": True,
                "single_lane_witness_hiding_transcript_bijection_proved": True,
                "phase61_two_independent_f2_128_lanes_6mask_bijection_and_V_completeness_proved": True,
                "phase61_two_independent_f2_128_lanes_6mask_witness_hiding_transcript_bijection_proved": True,
                "stage1_two_lane_union_bound_exceeds_128b_proved": True,
            },
            "bridge_3_lwr_signed_i32_i64_machine_refinement": {
                "module": "InkPoolProofs.Bridge3LwrMachineRefinement",
                "rust_python_targets": [
                    "phase5_horizon/prototype/inkpool_v5_rs/src/aliquot_lwr_v5.rs",
                    "phase6_frontier/h4_4_noise_xx_rs/src/aliquot_lwr_v6.rs",
                    "phase5_horizon/analysis/axis5b_kem_design.py:486-548",
                ],
                "machine_types_verified": ["Int32", "UInt32", "Int64"],
                "prefix_acc_max_abs": 71826908,
                "midpoint_16rb_plus_7c_max_abs": 143649980,
                "i32_limit": 2147483647,
                "worst_case_lwr_error_lt_threshold": "16367 < 16384",
                "axpy4_i32_single_block_and_full_loop_no_overflow_proved": True,
                "twos_complement_i32_u32_and_i64_bitmask_shift_refines_euclidean_proved": True,
                "rust_i32_u32_with_explicit_in_i32_range_and_v6_axpy4_parity_proved": True,
                "i64_bitwise_refines_exact_zero_dfr_proved": True,
                "v6_cat1_tail_padding_zero_nibble_proved": True,
            },
            "bridge_4_bitsliced_kotter_loidreau_mrd_decoder": {
                "modules": [
                    "InkPoolProofs.Bridge4FrobOrder",
                    "InkPoolProofs.Bridge4GabidulinDecoder",
                    "InkPoolProofs.Bridge4GF2Instances",
                    "InkPoolProofs.Bridge4PackedLayer4A",
                    "InkPoolProofs.Bridge4PackedLayer4B",
                    "InkPoolProofs.Bridge4PackedRefinement",
                ],
                "rust_targets": [
                    "phase5_horizon/prototype/inkpool_v5_rs/src/gabidulin_bitsliced_ct.rs",
                    "phase6_frontier/h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs",
                ],
                "lane4_256_slot_non_overlap_bound": (
                    "2 * k_g + 3 * t < 256 (226, 253, 48 < 256) + strict < 255 guard soundness "
                    "(maxVn <= 253, keepMask[u_off + i] = false, dst.and(keepMask)[u_off + i] = 0) "
                    "with sharp boundary witness at K=3, t=83 (2K+3t = 255)"
                ),
                "lane4_shl2_cross_word_bit_spec_proved": True,
                "karatsuba_even_odd_and_zero_pad_f2_exact_proved": True,
                "kernel_frobenius_orders_and_rabin_irreducibility_certified_without_native_decide": [
                    "GF(2^31)/(X^31 + X^3 + 1) [0x9], t=10, inv_shift=21",
                    "GF(2^151)/(X^151 + X^3 + 1) [0x9], t=74, inv_shift=77",
                    "GF(2^173)/(X^173 + X^8 + X^5 + X^2 + 1) [0x125], t=83, inv_shift=90",
                ],
                "concrete_is_char_two_field_quotient_instances_constructed": [
                    "GF2_31",
                    "GF2_151",
                    "GF2_173",
                    "GF2_5",
                ],
                "canonical_basis_f2_linear_independence_proved": True,
                "gabidulin_is_mrd_code_discharged_from_first_principles": True,
                "kl_loop_invariant_and_key_equation_uniqueness_proved": True,
                "truncated_bitsliced_tracked_u_loop_refinement_proved": True,
                "frob_left_shift_normalization_and_ore_qdiv_exact_proved": True,
                "packed_layer4a_bitplane_homomorphisms_proved": True,
                "packed_layer4b_karatsuba_schoolbook_sq151fast_ct_select_proved": True,
                "packed_layer4c_full_decode_ct_refines_klTruncDecode_proved": True,
                "concrete_production_mrd_zero_dfr_bridges_instantiated": [
                    "GF(2^151) [150, 2], t=74 + Aliquot-v6-Dual-Cat1 K=1 subcode (klTruncDecode + packedDecode + bsSq151Fast)",
                    "GF(2^173) [168, 2], t=83 (CompactPK + Aliquot-Rank-v7-Bal-Lane4, klTruncDecode + packedDecode)",
                    "GF(2^31) [30, 9], t=10 (klTruncDecode + packedDecode)",
                ],
                "live_kernel_nonzero_error_gf2_5_decode_verified": True,
                "remaining_tcb_boundary": (
                    "Full loop-level packed 4-word refinement connecting Lane4/BitSliceVec/GfWords bit-plane "
                    "operations (bsXor, bsMaskSelect, bsSelectVec, bsShl2, bsMulMod, bsSq, bsSq151Fast, "
                    "gfWordsCtNz, gfWordsCtSelect), packed V/N/u loop updates, Frobenius normalization, "
                    "and Ore q-division into klTruncDecode and concrete GF(2^151)/GF(2^173)/GF(2^31)/GF(2^5) "
                    "zero-DFR recovery is proved in Bridge4PackedLayer4A/4B/Refinement. What remains in the "
                    "TCB is Rust MIR/LLVM compilation lowering gabidulin_bitsliced_ct.rs to this Lean Lane4/BitSliceVec "
                    "machine model, plus hardware side-channel execution."
                ),
            },
        },
    }


def strip_lean_comments(source: str) -> str:
    """Strip nested Lean `/- ... -/` block comments and `-- ...` line comments."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                out.append('""')
                i += 1
            else:
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_home = Path(env["ELAN_HOME"]) if "ELAN_HOME" in env else (Path.home() / ".elan")
    elan_bin = elan_home / "bin"
    if elan_bin.exists():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
    return env


def run_cmd(cmd: list[str], stdin_text: str | None = None) -> tuple[int, str, str, float]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=LEAN_PROJECT_DIR,
        env=lean_env(),
        input=stdin_text,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    elapsed = round(time.perf_counter() - t0, 3)
    return proc.returncode, proc.stdout, proc.stderr, elapsed


def parse_pinned_and_live_semver(toolchain_file: str, lean_ver_banner: str) -> str:
    """Validate that `lean --version` matches the semver pinned in `lean-toolchain` (OS-agnostically)."""
    m_tc = re.search(r":v?([0-9]+\.[0-9]+\.[0-9]+)\s*$", toolchain_file)
    if m_tc is None:
        raise RuntimeError(f"Could not parse pinned Lean semver from lean-toolchain: {toolchain_file!r}")
    expected_semver = m_tc.group(1)

    m_lv = re.search(r"Lean\s*\(version\s+([0-9]+\.[0-9]+\.[0-9]+)\b", lean_ver_banner)
    if m_lv is None:
        raise RuntimeError(f"Could not parse Lean semver from `lean --version`: {lean_ver_banner!r}")
    live_semver = m_lv.group(1)
    if live_semver != expected_semver:
        raise RuntimeError(
            f"Lean semver mismatch: `lean-toolchain` pins {expected_semver}, "
            f"but `lean --version` reported {live_semver} ({lean_ver_banner})"
        )
    return expected_semver


def parse_print_axioms(stdout: str, expected_theorems: list[str]) -> list[dict[str, Any]]:
    """Parse Lean `#print axioms` output (including multi-line wrapped axiom lists)."""
    pattern = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        re.MULTILINE,
    )
    found: dict[str, list[str]] = {}
    for m in pattern.finditer(stdout):
        name = m.group(1)
        ax_raw = m.group(2)
        axioms = [] if ax_raw is None else [tok.strip() for tok in ax_raw.split(",") if tok.strip()]
        found[name] = axioms

    rows: list[dict[str, Any]] = []
    allowed_set = set(ALLOWED_STANDARD_AXIOMS)
    for thm in expected_theorems:
        if thm not in found:
            raise RuntimeError(f"Theorem missing from `#print axioms` output: {thm}\nSTDOUT:\n{stdout}")
        axioms = found[thm]
        std_only = all(a in allowed_set for a in axioms)
        uses_compiler = any(a in {"Lean.ofReduceBool", "Lean.trustCompiler"} for a in axioms)
        rows.append(
            {
                "theorem": thm,
                "axioms": axioms,
                "uses_only_standard_lean_axioms": std_only,
                "uses_reduce_bool_or_trust_compiler": uses_compiler,
            }
        )
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify InkPoolProofs Lean 4 suite portably (all 40 modules, 160 audited declarations)."
    )
    parser.add_argument(
        "--verify-only",
        action="store_true",
        help=(
            "Run live lake build, lexical hygiene scan, and `#print axioms` audit, and verify portable "
            "proof/source/axiom agreement with `results/phase6_h4_4_lean4_verification.json` without mutating it."
        ),
    )
    parser.add_argument(
        "--cold-build",
        action="store_true",
        help="Run `lake clean` before `lake build` to measure a fresh cold build of all 40 modules.",
    )
    args = parser.parse_args()
    if args.verify_only and args.cold_build:
        print("[FAIL] --verify-only and --cold-build are mutually exclusive.", file=sys.stderr)
        return 1

    rc_lv, lean_ver_out, _, _ = run_cmd(["lean", "--version"])
    rc_lk, lake_ver_out, _, _ = run_cmd(["lake", "--version"])
    if rc_lv != 0 or rc_lk != 0:
        raise RuntimeError(f"Toolchain check failed: lean={rc_lv}, lake={rc_lk}")
    lean_version_banner = lean_ver_out.strip()
    lake_version_banner = lake_ver_out.strip()
    toolchain_file = (LEAN_PROJECT_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    pinned_semver = parse_pinned_and_live_semver(toolchain_file, lean_version_banner)

    # Check lake-manifest.json has 0 external packages
    manifest = json.loads((LEAN_PROJECT_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
    ext_pkgs = len(manifest.get("packages", []))
    assert ext_pkgs == 0, f"Expected 0 external Lake packages, found {ext_pkgs}"

    cold_build_sec: float | None = None
    if args.cold_build:
        rc_clean, clean_out, clean_err, _ = run_cmd(["lake", "clean"])
        if rc_clean != 0:
            raise RuntimeError(f"`lake clean` failed ({rc_clean}):\n{clean_out}\n{clean_err}")
        rc_cold, cold_out, cold_err, cold_build_sec = run_cmd(["lake", "build"])
        if rc_cold != 0:
            raise RuntimeError(f"Cold `lake build` failed ({rc_cold}):\n{cold_out}\n{cold_err}")
        if "warning:" in (cold_out + cold_err):
            raise RuntimeError(f"Cold `lake build` emitted compiler warnings:\n{cold_out}\n{cold_err}")

    # Run cached lake build recheck
    rc_build, build_out, build_err, build_sec = run_cmd(["lake", "build"])
    if rc_build != 0:
        raise RuntimeError(f"`lake build` failed ({rc_build}):\n{build_out}\n{build_err}")
    if "warning:" in (build_out + build_err):
        raise RuntimeError(f"`lake build` emitted compiler warnings:\n{build_out}\n{build_err}")
    m_jobs = re.search(r"Build completed successfully \((\d+) jobs\)\.", build_out + build_err)
    build_jobs = int(m_jobs.group(1)) if m_jobs else 0

    olean_files = sorted((LEAN_PROJECT_DIR / ".lake" / "build" / "lib" / "lean").rglob("*.olean"))
    built_olean_count = len(olean_files)

    # Scan all `.lean` source modules using canonical LF byte normalization
    lean_files = sorted(
        (p for p in LEAN_PROJECT_DIR.rglob("*.lean") if ".lake" not in p.parts),
        key=lambda p: p.relative_to(LEAN_PROJECT_DIR).as_posix(),
    )
    modules_meta: list[dict[str, Any]] = []
    total_lines = 0
    total_bytes = 0
    total_sorry = 0
    total_axiom = 0
    total_native = 0
    total_admit = 0
    total_opaque = 0
    total_extern = 0
    total_impl_by = 0
    total_unsafe = 0

    re_sorry = re.compile(r"\bsorry\b")
    re_admit = re.compile(r"\badmit\b")
    re_axiom = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")
    re_native = re.compile(r"\bnative_decide\b")
    re_opaque = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b")
    re_extern = re.compile(r"@\[[^\]]*\bextern\b")
    re_impl_by = re.compile(r"@\[[^\]]*\bimplemented_by\b")
    re_unsafe = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?unsafe\b")

    for p in lean_files:
        lf_bytes = p.read_bytes().replace(b"\r\n", b"\n")
        text = lf_bytes.decode("utf-8")
        lines = len(text.splitlines())
        stripped = strip_lean_comments(text)
        c_sorry = len(re_sorry.findall(stripped))
        c_axiom = len(re_axiom.findall(stripped))
        c_native = len(re_native.findall(stripped))
        c_admit = len(re_admit.findall(stripped))
        c_opaque = len(re_opaque.findall(stripped))
        c_extern = len(re_extern.findall(stripped))
        c_impl_by = len(re_impl_by.findall(stripped))
        c_unsafe = len(re_unsafe.findall(stripped))
        total_lines += lines
        total_bytes += len(lf_bytes)
        total_sorry += c_sorry
        total_axiom += c_axiom
        total_native += c_native
        total_admit += c_admit
        total_opaque += c_opaque
        total_extern += c_extern
        total_impl_by += c_impl_by
        total_unsafe += c_unsafe
        modules_meta.append(
            {
                "path": p.relative_to(LEAN_PROJECT_DIR).as_posix(),
                "lines": lines,
                "bytes": len(lf_bytes),
                "sha256": hashlib.sha256(lf_bytes).hexdigest(),
                "non_comment_sorry_count": c_sorry,
                "non_comment_axiom_count": c_axiom,
                "non_comment_native_decide_count": c_native,
                "non_comment_admit_count": c_admit,
                "non_comment_opaque_count": c_opaque,
                "non_comment_extern_count": c_extern,
                "non_comment_implemented_by_count": c_impl_by,
                "non_comment_unsafe_count": c_unsafe,
            }
        )

    assert total_sorry == 0, f"Found {total_sorry} sorry!"
    assert total_axiom == 0, f"Found {total_axiom} custom axioms!"
    assert total_native == 0, f"Found {total_native} native_decide!"
    assert total_admit == 0, f"Found {total_admit} admit!"
    assert total_opaque == 0, f"Found {total_opaque} opaque!"
    assert total_extern == 0, f"Found {total_extern} @[extern]!"
    assert total_impl_by == 0, f"Found {total_impl_by} @[implemented_by]!"
    assert total_unsafe == 0, f"Found {total_unsafe} unsafe!"
    assert built_olean_count == len(lean_files), (
        f".olean count {built_olean_count} != .lean count {len(lean_files)}"
    )

    # Run `#print axioms` on ALL audited theorems in one Lean session
    stdin_lines = ["import InkPoolProofs"] + [f"#print axioms {t}" for t in AUDITED_THEOREMS]
    rc_ax, ax_out, ax_err, ax_sec = run_cmd(["lake", "env", "lean", "--stdin"], "\n".join(stdin_lines) + "\n")
    if rc_ax != 0:
        raise RuntimeError(f"`#print axioms` failed ({rc_ax}):\n{ax_out}\n{ax_err}")

    audit_rows = parse_print_axioms(ax_out, AUDITED_THEOREMS)
    allowed_set = set(ALLOWED_STANDARD_AXIOMS)
    unexpected = sorted(
        {a for row in audit_rows for a in row["axioms"] if a not in allowed_set}
    )
    assert not unexpected, f"Unexpected axioms found: {unexpected}"
    assert all(
        row["uses_only_standard_lean_axioms"] and not row["uses_reduce_bool_or_trust_compiler"]
        for row in audit_rows
    )

    existing: dict[str, Any] = {}
    if OUTPUT_JSON.exists():
        existing = json.loads(OUTPUT_JSON.read_bytes().decode("utf-8"))

    timings: dict[str, Any] = {
        "cached_lake_build_recheck_sec": build_sec,
        f"print_axioms_{len(AUDITED_THEOREMS)}_theorems_sec": ax_sec,
    }
    cold_key = f"cold_lake_build_all_{len(modules_meta)}_modules_sec"
    if cold_build_sec is not None:
        timings[cold_key] = cold_build_sec
    elif cold_key in existing.get("timings_sec", {}):
        timings[cold_key] = existing["timings_sec"][cold_key]

    payload: dict[str, Any] = {
        "schema_version": "6.0.0",
        "track": "H4.4",
        "deliverable": "InkPoolProofs — Machine-Checked Lean 4 Formal Verification Suite (4 Pillars: Core + 4 Implementation Bridges)",
        "project_dir": "phase6_frontier/h4_4_lean4",
        "portable_verification_keys": PORTABLE_CHECKED_KEYS,
        "toolchain": {
            "lean_toolchain_file": toolchain_file,
            "pinned_lean_semver": pinned_semver,
            "lean_version": f"Lean {pinned_semver} ({toolchain_file})",
            "mathlib_dependencies": 0,
            "external_lake_packages": ext_pkgs,
        },
        "hard_gates": {
            "lake_build_exit_code": rc_build,
            "built_olean_count": built_olean_count,
            "sorry_count": total_sorry,
            "custom_axiom_count": total_axiom,
            "native_decide_count": total_native,
            "admit_count": total_admit,
            "opaque_count": total_opaque,
            "extern_count": total_extern,
            "implemented_by_count": total_impl_by,
            "unsafe_count": total_unsafe,
            "allowed_standard_axioms": ALLOWED_STANDARD_AXIOMS,
            "unexpected_axioms_found": unexpected,
            "all_theorems_verified": True,
        },
        "source_inventory": {
            "line_ending_normalization": "LF",
            "lean_module_count": len(modules_meta),
            "total_lines": total_lines,
            "total_bytes": total_bytes,
            "modules": modules_meta,
        },
        "verified_pillars": build_verified_pillars(),
        "theorem_axiom_audit": audit_rows,
        "timings_sec": timings,
        "host_runtime_metadata": {
            "note": (
                "Host-specific runtime diagnostics recorded at ledger generation time; intentionally "
                "excluded from portable `--verify-only` equality checks across Linux, macOS, and Windows."
            ),
            "lean_version_banner": lean_version_banner,
            "lake_version_banner": lake_version_banner,
            "lake_build_jobs": build_jobs,
            "timings_sec": timings,
        },
        "verbatim_print_axioms_stdout": ax_out.replace("\r\n", "\n").strip(),
    }

    if args.verify_only:
        if not OUTPUT_JSON.exists():
            print(f"[FAIL] Verification ledger missing: {OUTPUT_JSON}", file=sys.stderr)
            return 1
        mismatches = [k for k in PORTABLE_CHECKED_KEYS if existing.get(k) != payload[k]]
        if mismatches:
            print(
                f"[FAIL] `{OUTPUT_JSON.relative_to(INKPOOL_ROOT).as_posix()}` does not match live portable "
                f"Lean 4 verification on keys: {mismatches}",
                file=sys.stderr,
            )
            return 1
        print(
            f"[PASS] --verify-only: Portably verified {len(audit_rows)}/{len(audit_rows)} theorems across "
            f"{len(modules_meta)} Lean modules ({total_lines} lines, {total_bytes} LF bytes), "
            f"Lean semver {pinned_semver}, 0 sorry, 0 custom axioms, 0 native_decide, 0 warnings — "
            f"deterministic match with `{OUTPUT_JSON.name}`! "
            f"(live lake build={build_sec}s, #print axioms={ax_sec}s)"
        )
        return 0

    OUTPUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    serialized = (json.dumps(payload, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
    OUTPUT_JSON.write_bytes(serialized)
    cold_msg = f", cold build={cold_build_sec}s" if cold_build_sec is not None else ""
    print(
        f"[PASS] Verified {len(audit_rows)}/{len(audit_rows)} theorems across {len(modules_meta)} Lean modules "
        f"({total_lines} lines, {total_bytes} LF bytes), Lean semver {pinned_semver}, "
        f"0 sorry, 0 custom axioms, 0 native_decide, 0 warnings! "
        f"(lake build={build_sec}s, #print axioms={ax_sec}s{cold_msg})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
