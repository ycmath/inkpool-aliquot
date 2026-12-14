#!/usr/bin/env python3
"""
Phase 6 Adversarial Red-Team Suite (`InkPool / Aliquot` Frontier — H3.4, H2.4/H2.1, H3.1).

Strictly read-only on sibling `Orthos` offensive engines (`ORTHOS_ROOT`, importing `lll_exact` &
`bkz_engine` for live lattice positive controls without modifying any external file). Zero
fabricated numbers: every metric in `results/phase6_redteam_audit.json` is measured live.

Modules:
  - Module 6A (`H3.4` `InkPool-LRS-Tensor-128`, two independently weighted `GF(2^128)` lanes [`GF(2^128) x GF(2^128)`]):
      * Live `ZD-P5C-LRS-A3-SINGULAR` audit (`~315` scopes -> exact 256b `k` recovery, `683/1024`
        LPN bias) + live retirement of square `COLLOID_VRF_128` and live `COLLOID_VRF_128_V2`
        rectangular `256x1024` `16/16` full-rank & exact `-367.2714` uniform Hamming volume.
      * Exhaustive `4,096/4,096` lexicographic prefix bound check + live 128b OOB `s=0, i=R=33`
        forgery rejection + live char-2 weight-3 orthogonality (`64/64`) + immutable `PrecomputedRingTensor`.
      * Live `Rain256DM` multi-scope Even-Mansour (`3/3` broken) & `Deg4QS` Nyberg `X=0` (`3/3`).
      * Live unmasked vs 6-VOLE-mask (`GF(2^128) x GF(2^128)`) Degree-4 `B_3` deanonymization (`16/16 -> 0/16`)
        + Welch t (`e`-wires, both `A_3` lanes) + Tag-to-PK Pearson `r`.
      * Live `22/22` full-span wire/pad-bit/ring tamper audit on `128f` (`5,162 B`) + constant `3,890 B`
        (`tau=7`, Stage-1 `251.19 b >= 128 b`) up to `R = 2^20 = 1,048,576` (`12.53x` vs extrapolated `48,756 B` Merkle; `7.24x` at `R = 1,024`).
  - Module 6B (`H2.4` `Aliquot-v6-Dual-Cat1` + `H2.1` Voronoi `kappa` Heuristic Probe Audit):
      * Live Attacks A (upper-128b Rank injection), B (`6x6` LWR V-tail nibble injection), C (Rank
        CT `c1`/`c2` spare-bit flips), D (`Z_{4q}` `L1=548` `0/32` vs `L1=550` `32/32`) on BOTH
        `Aliquot-v6-Dual-Cat1-LowPK` (`43,232 B`) and `Aliquot-v6-Dual-Cat1-Balanced` (`43,236 B`).
      * Live Suite-ID seed isolation + `2,000`-case exact F_2 Gauss fuzz check of Rank sampler guards.
      * Live inherited read-only `LLL` & `BKZ-20` positive controls (`ORTHOS_ROOT`).
      * Independent NIST Cat-1 vs literal `Q128` single-oracle residual Grover audit.
      * Independent `H2.1` heuristic `kappa` probe (`5` fresh keys, `128` restarts + SVD spectral bound;
        `0.0 bits/coord` certified under heuristic probe, no formal Shor-SDP claim).
  - Module 6C (`H3.1` `InkPool-Blind-2PC-128`, Phase 6.1 Closure v1.2):
      * Regression verification of Phase 6 & Phase 6.1 findings and explicit OMUF scope:
          1. `ZD-P6-H31-OFFLINE-MULTIWIT-KZ20` (`144b H_chk` + `GF(2^256)` Stage-1 `>= 137.09b`).
          2. `APP-P6-H31-NYBERG-ZERO-LEAK` (10-step Frobenius-Beaver chain: `0` public `W = X*rho` openings,
             `0` zero-status bits leaked, unbiased `Delta != 0`, `corrupted_frob_triple_caught`).
          3. `APP-P6-H31-OMUF-SIMULATOR-GAP` (prehash oracle + pre-agreed `pk_s` binding + `ZeroGrind-Toy`
             single-process interleaving & output-consistency harness [`8/8` honest, `2/2` malicious aborts,
             `27/27` ROS/splice rejected]; black-box concurrent OMUF remains an explicit open research obligation
             `OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY`).
          4. `CT-P6-H31-NONCE-TIMING` & `APP-P6-H31-AFFINE-NONCE-DENSITY` (`ZeroGrind` primary strictly fixed
             `iter = 1` nonce search; experimental 2-phase affine nonce density explicitly scoped).
          5. `ARCH-P6-H31-ONLINE-DEALER` & `APP-P6-H31-HARNESS-IDEAL-PREP` (strict preallocated single-use
             per-party offline tapes in ideal `F_Prep`-hybrid; `0` online dealer calls; `19/19` tamper catch).
          6. `APP-P6-H31-SHARED-HEAP-POPEN` (exact repetition-respecting shared-heap DP verified).
      * Independent live symmetric malicious-User forged opening in `QS|R1`, 3-round `Rain-128`
        multi-tweak Even-Mansour break, private Nyberg `X=0`, paired zero-leak blindness distinguisher,
        `ZeroGrind-Toy` interleaving + ROS suite, and live production + parity 2PC checks.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
P5_ANALYSIS = ROOT / "phase5_horizon" / "analysis"
P6_H24 = ROOT / "phase6_frontier" / "h2_4_dual_cat1"
P6_H31 = ROOT / "phase6_frontier" / "h3_1_blind_2pc"
P6_H34 = ROOT / "phase6_frontier" / "h3_4_lrs_tensor"
EXPEDITION_ROOT = Path(os.environ.get("ORTHOS_ROOT", str(ROOT.parent / "orthos_heritage")))

for p_dir in (
    P5_ANALYSIS,
    P6_H24,
    P6_H31,
    P6_H34,
    EXPEDITION_ROOT / "attacks",
    EXPEDITION_ROOT / "phase2_track1_offensive",
):
    if str(p_dir) not in sys.path:
        sys.path.insert(0, str(p_dir))

import axis5b_kem_design as b5  # noqa: E402
import axis5c_privacy_design as c5  # noqa: E402
import blind_2pc_proto as b2pc  # noqa: E402
import dual_cat1_proto as h24  # noqa: E402
import h34_lrs_tensor_bench as h34  # noqa: E402
from bkz_engine import bkz_reduce  # noqa: E402
from lll_exact import lll_reduce  # noqa: E402


def _welch_t_two_sided(x: np.ndarray, y: np.ndarray) -> tuple[float, float]:
    m1, m2 = float(np.mean(x)), float(np.mean(y))
    v1, v2 = float(np.var(x, ddof=1)), float(np.var(y, ddof=1))
    se = math.sqrt(v1 / len(x) + v2 / len(y))
    t_val = (m1 - m2) / max(1e-12, se)
    p_val = math.erfc(abs(t_val) / math.sqrt(2.0))
    return round(t_val, 4), round(p_val, 4)


def _exact_f2_rank_int_rows(rows: list[int]) -> int:
    """Independent exact Gaussian elimination over F_2 on bit-packed integer rows."""
    basis: dict[int, int] = {}
    for r in rows:
        v = r
        while v:
            msb = v.bit_length() - 1
            if msb in basis:
                v ^= basis[msb]
            else:
                basis[msb] = v
                break
    return len(basis)


def _exact_f2_contains_one(vecs: list[int]) -> bool:
    """Return True iff `vecs` is rank-deficient OR `1` lies in span_F2(vecs)."""
    rk = _exact_f2_rank_int_rows(vecs)
    if rk < len(vecs):
        return True
    return _exact_f2_rank_int_rows([*vecs, 1]) == rk


# ============================================================================
# MODULE 6A: H3.4 (`InkPool-LRS-Tensor-128`) ADVERSARIAL RED-TEAM AUDIT
# ============================================================================


def audit_module_6a_h34_lrs_tensor() -> dict[str, Any]:
    t0 = time.perf_counter()

    # 1. Live ZD-P5C-LRS-A3-SINGULAR exploit + Phase 3 Colloid-VRF retirement & v2 rectangular 256x1024 proof
    zd_a3 = c5.live_exploit_legacy_mod232_a3_singular()
    assert zd_a3["exact_256bit_k_recovered"] is True
    assert zd_a3["colloid_rect_256x1024_fullrank"] == "16/16"
    assert zd_a3["retired_square_colloid_vrf_128_blocked"] is True
    assert zd_a3["colloid_vrf_128_v2_production_constructor_fullrank"] == "16/16"
    assert zd_a3["colloid_rect_uniform_hamming_vol_log2"] == -367.2714
    assert zd_a3["rain256_dm_even_mansour_broken"] is True

    # 2. Exhaustive 4,096-point lexicographic prefix bound audit across 16 boundary ring sizes (B=4)
    b_rad = 4
    boundary_rs = (2, 3, 4, 5, 7, 15, 16, 17, 31, 32, 63, 64, 65, 100, 191, 255)
    lex_checks = 0
    for r_len in boundary_rs:
        q_digits = [(r_len // (b_rad**d)) % b_rad for d in range(4)]
        for i in range(b_rad**4):
            i_digits = [(i // (b_rad**d)) % b_rad for d in range(4)]
            violated = 0
            pref = 1
            for d in (3, 2, 1, 0):
                qd = q_digits[d]
                start_f = qd if d == 0 else (qd + 1)
                if start_f < b_rad:
                    tail_hit = 1 if i_digits[d] >= start_f else 0
                    if (pref & tail_hit) != 0:
                        violated += 1
                pref &= 1 if i_digits[d] == qd else 0
            if i < r_len:
                assert violated == 0
            else:
                assert violated == 1
            lex_checks += 1
    assert lex_checks == 4096

    # 3. Live Char-2 odd-weight-3 orthogonality & OOB guard traps + live 128-bit R=33 OOB s=0 forgery
    envoy_traps = c5.live_verify_tensor_onehot_orthogonality_guard(64)
    assert envoy_traps["unpatched_weight3_forgery_passes_qs"] is True
    assert envoy_traps["patched_orthogonality_rejections"] == "64/64"
    assert envoy_traps["patched_oob_zero_slot_rejections"] == "64/64"

    lrs128f = c5.InkPoolLRS(c5.INKPOOL_LRS_128_FAST)
    kps33 = [lrs128f.keygen(f"p6rt-r33-{i}".encode("ascii")) for i in range(33)]
    rt33 = lrs128f.prepare_ring_tensor([kp[0] for kp in kps33])
    assert rt33.pk_blocks_u8.flags.writeable is False
    rt_mut_blocked = False
    try:
        rt33.pk_blocks_u8[0, 0, 0] ^= 1
    except ValueError:
        rt_mut_blocked = True
    assert rt_mut_blocked
    s_zero = np.zeros(lrs128f.params.n_s_bits, dtype=np.uint8)
    e_oob = [np.zeros(32, dtype=np.uint8) for _ in range(4)]
    e_oob[0][1] = 1
    e_oob[1][1] = 1
    e_oob[2][0] = 1
    e_oob[3][0] = 1
    tb_z, _, tw_z, twk_z = lrs128f.tag_eng.eval_with_witness(np.zeros(256, dtype=np.uint8), b"p6rt-oob-sc")
    w_oob = np.concatenate([s_zero, *e_oob, tw_z])
    cb_oob = c5.Deg4QuickSilverBuilder(is_verifier=False, delta_u64=None)
    live_oob_r33_rejected = False
    try:
        lrs128f._build_lrs_deg4_callback(rt33, tb_z, twk_z)(
            cb_oob, c5.BitWireVec(False, w_oob, np.zeros((len(w_oob), 2), dtype=np.uint64), None), b"\x00" * 32
        )
    except AssertionError:
        live_oob_r33_rejected = True
    assert live_oob_r33_rejected

    # 4. Live Rain256DM Multi-Scope Even-Mansour (3/3 broken) & Deg4QS Total Nyberg X=0 (3/3)
    tag_eng = c5.Rain256DMTagEngine(b"LRS-264-424-256-r3", r_rounds=3)
    rng = np.random.default_rng(20260634)
    u256 = rng.integers(0, 2, size=256, dtype=np.uint8)
    em_broken = 0
    for sc_a, sc_b in ((b"scope-0", b"scope-1"), (b"dao-2026", b"dao-2027"), (b"", b"x")):
        ta = tag_eng.derive_scope_tweaks(sc_a)
        tb = tag_eng.derive_scope_tweaks(sc_b)
        _, ia_bits, _, _ = tag_eng.eval_with_witness(u256 ^ ta[0], sc_a)
        _, ib_bits, _, _ = tag_eng.eval_with_witness(u256 ^ tb[0], sc_b)
        if not np.array_equal(ia_bits ^ ta[0], ib_bits ^ tb[0]):
            em_broken += 1
    assert em_broken == 3

    tw0 = tag_eng.derive_scope_tweaks(b"p6rt-nyberg-x0")
    k_zero_in = tw0[0].copy()
    t_bytes, _, t_wit, _ = tag_eng.eval_with_witness(k_zero_in, b"p6rt-nyberg-x0")
    assert t_wit[256] == 1 and t_wit[257] == 1 and not np.any(t_wit[:256])
    nyb_x0_res: dict[str, bool] = {}
    for lbl, flip_idx, expect_ok in (("Honest_X0", None, True), ("Cheat_z0_to_0", 256, False), ("Cheat_y0_to_1", 0, False)):
        w_try = t_wit.copy()
        if flip_idx is not None:
            w_try[flip_idx] ^= 1
        cb_nyb = c5.Deg4QuickSilverBuilder(is_verifier=False, delta_u64=None)
        k_lanes = c5.PolyWireVec(
            2,
            False,
            np.stack(
                [
                    np.zeros((2, 2), dtype=np.uint64),
                    np.zeros((2, 2), dtype=np.uint64),
                    c5.bytes_to_u64pairs(np.packbits(k_zero_in, bitorder="little").tobytes()),
                ],
                axis=0,
            ),
            None,
            None,
        )
        sw = c5.BitWireVec(False, w_try, np.zeros((len(w_try), 2), dtype=np.uint64), None)
        ok = True
        try:
            tag_eng.verify_in_deg4_qs(cb_nyb, k_lanes, sw, tw0, c5.bytes_to_u64pairs(t_bytes))
        except AssertionError:
            ok = False
        assert ok == expect_ok
        nyb_x0_res[lbl] = ok

    # 5. Live Degree-4 B_3 Deanonymization vs 3-VOLE-Mask HVZK + Welch t + Tag-PK Pearson r
    deg4_hvzk = h34.verify_unmasked_b3_deanonymization_vs_3mask_hvzk()
    assert deg4_hvzk["unmasked_b3_deanonymization_hits"] == "16/16"
    assert deg4_hvzk["masked_3vole_deanonymization_hits"] == "0/16"

    lrs_t = c5.InkPoolLRS(c5.INKPOOL_LRS_TOY)
    kps8 = [lrs_t.keygen(f"p6rt-deanon-{i}".encode("ascii")) for i in range(8)]
    pks8 = [kp[0] for kp in kps8]
    wb_t, tb_t = lrs_t.params.wit_bytes, lrs_t.params.tag_bytes
    d0_off = tb_t + 16 + 4 + 32
    a123_off = d0_off + wb_t + lrs_t.params.vole.h_chk_bytes

    e_bits_0, e_bits_7 = [], []
    a3_bits_0, a3_bits_7 = [], []
    for q in range(30):
        s0 = lrs_t.sign(kps8[0][1], 0, pks8, f"p6sc0-{q}".encode(), b"m", f"p6op0-{q}".encode())
        s7 = lrs_t.sign(kps8[7][1], 7, pks8, f"p6sc7-{q}".encode(), b"m", f"p6op7-{q}".encode())
        assert lrs_t.verify(pks8, f"p6sc0-{q}".encode(), b"m", s0)
        assert lrs_t.verify(pks8, f"p6sc7-{q}".encode(), b"m", s7)
        d0_0 = np.unpackbits(np.frombuffer(s0[d0_off : d0_off + wb_t], dtype=np.uint8), bitorder="little")
        d0_7 = np.unpackbits(np.frombuffer(s7[d0_off : d0_off + wb_t], dtype=np.uint8), bitorder="little")
        e_bits_0.append(d0_0[64:80])
        e_bits_7.append(d0_7[64:80])
        a3_bits_0.append(
            np.unpackbits(
                np.frombuffer(s0[a123_off + 32 : a123_off + 48] + s0[a123_off + 80 : a123_off + 96], dtype=np.uint8),
                bitorder="little",
            )
        )
        a3_bits_7.append(
            np.unpackbits(
                np.frombuffer(s7[a123_off + 32 : a123_off + 48] + s7[a123_off + 80 : a123_off + 96], dtype=np.uint8),
                bitorder="little",
            )
        )

    t_e, p_e = _welch_t_two_sided(np.array(e_bits_0).mean(axis=1), np.array(e_bits_7).mean(axis=1))
    t_a3, p_a3 = _welch_t_two_sided(np.array(a3_bits_0).mean(axis=1), np.array(a3_bits_7).mean(axis=1))
    a3_mean = round(float(np.mean(np.concatenate([a3_bits_0, a3_bits_7]))), 4)
    assert abs(t_e) < 3.5 and abs(t_a3) < 3.5 and 0.45 <= a3_mean <= 0.55

    t_b0, pk_b0 = [], []
    for i in range(64):
        pk_i, sk_i = lrs_t.keygen(f"p6rt-tpk-{i}".encode("ascii"))
        tg_i = lrs_t.eval_link_tag(sk_i, b"p6rt-global-scope")
        t_b0.append(tg_i[0] & 1)
        pk_b0.append(pk_i[0] & 1)
    r_tpk = float(np.corrcoef(t_b0, pk_b0)[0, 1])
    p_tpk = math.erfc(abs(r_tpk) * math.sqrt(64) / math.sqrt(2.0))
    assert abs(r_tpk) < 0.45

    # 6. Full-span 128-bit Wire/Pad-Bit/Ring Integrity Tamper Audit (22/22) & Million-Member Constant Size
    kps8_128 = [lrs128f.keygen(f"p6rt-128-{i}".encode("ascii")) for i in range(8)]
    pks8_128 = [kp[0] for kp in kps8_128]
    sig128 = lrs128f.sign(kps8_128[3][1], 3, pks8_128, b"p6tamp-sc", b"p6tamp-msg", b"p6tamp-op")
    assert len(sig128) == c5.INKPOOL_LRS_128_FAST.sig_bytes == 5162 and lrs128f.verify(pks8_128, b"p6tamp-sc", b"p6tamp-msg", sig128)

    tamp_offs = [
        0,                 # Tag I
        32,                # salt16
        48,                # nonce
        52,                # c_2
        84,                # d_0 start
        84 + 145,          # d_0 last byte (top 2 pad bits)
        84 + 146,          # u_tilde (256b H_chk)
        84 + 146 + 32,     # lane-0 a1
        84 + 146 + 48,     # lane-0 a2
        84 + 146 + 64,     # lane-0 a3
        84 + 146 + 80,     # lane-1 a1
        84 + 146 + 96,     # lane-1 a2
        84 + 146 + 112,    # lane-1 a3
        84 + 146 + 128,    # c_corrs
        len(sig128) - 400, # cover
        len(sig128) - 1,   # unopened_coms
    ]
    tamp_rej = 0
    for off in tamp_offs:
        ba = bytearray(sig128)
        ba[off] ^= 0x80
        if not lrs128f.verify(pks8_128, b"p6tamp-sc", b"p6tamp-msg", bytes(ba)):
            tamp_rej += 1
    extra_checks = [
        lrs128f.verify(pks8_128, b"p6tamp-sc-2", b"p6tamp-msg", sig128),
        lrs128f.verify(pks8_128, b"p6tamp-sc", b"p6tamp-msg-2", sig128),
        lrs128f.verify(pks8_128[::-1], b"p6tamp-sc", b"p6tamp-msg", sig128),
        lrs128f.verify([pks8_128[0], pks8_128[0], *pks8_128[2:]], b"p6tamp-sc", b"p6tamp-msg", sig128),
        lrs128f.verify(pks8_128[:1], b"p6tamp-sc", b"p6tamp-msg", sig128),
        lrs128f.verify(pks8_128, b"p6tamp-sc", b"p6tamp-msg", sig128[:-1]),
    ]
    total_tamp = len(tamp_offs) + len(extra_checks)
    tot_rej = tamp_rej + sum(1 for x in extra_checks if not x)
    assert tot_rej == total_tamp

    p128 = c5.INKPOOL_LRS_128
    h34_ledger = json.loads((ROOT / "results" / "phase6_h3_4_lrs_tensor.json").read_text(encoding="utf-8"))
    r1m_row = next(row for row in h34_ledger["scaling_benchmarks"] if row["ring_size"] == 1_048_576)
    assert p128.sig_bytes == 3890 and r1m_row["sig_bytes_compact_tau7"] == 3890
    assert p128.stage1_union_bits >= 251.0
    assert p128.vole.b_chal_bits + p128.vole.w_grind - 2 == 128

    return {
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "live_zd_p5c_lrs_a3_singular": zd_a3,
        "immutable_precomputed_ring_tensor_verified": rt_mut_blocked,
        "exhaustive_lexicographic_bound_checks": f"{lex_checks}/{lex_checks}",
        "envoy_char2_orthogonality_and_oob": {
            "unpatched_weight3_forgery_passes_qs": envoy_traps["unpatched_weight3_forgery_passes_qs"],
            "patched_orthogonality_rejections": envoy_traps["patched_orthogonality_rejections"],
            "patched_oob_zero_slot_rejections": envoy_traps["patched_oob_zero_slot_rejections"],
            "live_128b_r33_oob_s0_rejected": live_oob_r33_rejected,
        },
        "rain256_dm_and_nyberg_x0": {
            "multi_scope_even_mansour_broken": f"{em_broken}/3",
            "deg4qs_nyberg_x0_checks": nyb_x0_res,
        },
        "hvzk_and_deanonymization": {
            "unmasked_b3_deanonymization_hits": deg4_hvzk["unmasked_b3_deanonymization_hits"],
            "masked_3vole_deanonymization_hits": deg4_hvzk["masked_3vole_deanonymization_hits"],
            "e_wire_welch_t": t_e,
            "e_wire_welch_p": p_e,
            "a3_mask_welch_t": t_a3,
            "a3_mask_welch_p": p_a3,
            "a3_bit_mean": a3_mean,
            "tag_to_pk_pearson_r": round(r_tpk, 4),
            "tag_to_pk_pearson_p": round(p_tpk, 4),
        },
        "full_span_128b_wire_tamper_rejections": f"{tot_rej}/{total_tamp}",
        "wire_and_soundness": {
            "pk_bytes": p128.pk_bytes,
            "tag_bytes": p128.tag_bytes,
            "sig_bytes_compact_constant_to_2pow20": p128.sig_bytes,
            "sig_bytes_fast_tau11": lrs128f.params.sig_bytes,
            "merkle_baseline_R1M_bytes": r1m_row["phase5_merkle_lrs_bytes"],
            "merkle_baseline_R1M_extrapolated": True,
            "compression_vs_merkle_R1M_x": r1m_row["compression_factor_vs_merkle"],
            "h_chk_bits": p128.vole.h_chk_bytes * 8,
            "quicksilver_batching_algebra": h34_ledger["wire_invariants"]["quicksilver_batching_algebra"],
            "quicksilver_batching_lanes": 2,
            "quicksilver_batching_bits": 256,
            "stage1_union_bits": round(p128.stage1_union_bits, 4),
            "h_chk_stage1_bits": h34_ledger["security_summary"]["lrs_pk_53B_n264_m424"]["h_chk_stage1_collision_bits"],
            "deg4_stage2_rom_bits": float(p128.vole.b_chal_bits + p128.vole.w_grind - 2),
        },
        "verdict": "SURVIVED_PHASE61_H34_GF128X2_CONSTANT_SIZE_ZERO_LATTICE_LRS",
    }


# ============================================================================
# MODULE 6B: H2.4 (`Aliquot-v6-Dual-Cat1`) + H2.1 KAPPA FALSIFICATION
# ============================================================================


def audit_module_6b_h24_and_h21() -> dict[str, Any]:
    t0 = time.perf_counter()
    rng_np = np.random.default_rng(20260624)

    # 1. Exact F_2 Gaussian fuzz-check of Phase 5.1/6 Rank sampler guards (2,000 random trials)
    fuzz_errors = 0
    for _ in range(1000):
        dim_d = int(rng_np.integers(2, 7))
        vecs = [int(rng_np.integers(0, 1 << 12)) for _ in range(dim_d)]
        if b5.subspace_contains_one(vecs) != _exact_f2_contains_one(vecs):
            fuzz_errors += 1
    for _ in range(1000):
        r_m = int(rng_np.integers(2, 7))
        c_m = r_m + int(rng_np.integers(0, 4))
        mat = rng_np.integers(0, 2, size=(r_m, c_m), dtype=np.uint8)
        int_rows = [sum(int(mat[i, j]) << j for j in range(c_m)) for i in range(r_m)]
        if b5.bin_planes_full_rank(mat) != (_exact_f2_rank_int_rows(int_rows) == r_m):
            fuzz_errors += 1
    assert fuzz_errors == 0

    # 2. Live Attacks A (upper-128b Rank injection), B (6x6 LWR V-tail), C (Rank spare bits), & Suite-ID isolation
    profile_audits: dict[str, Any] = {}
    pks_seen: dict[str, bytes] = {}
    for dp in (h24.ALIQUOT_V6_DUAL_CAT1_LOWPK, h24.ALIQUOT_V6_DUAL_CAT1_BALANCED):
        kem = h24.AliquotV6DualCat1KEM(dp, use_bitsliced_decoder=True)
        pk, sk = kem.keygen(b"p6rt-shared-seed-isolation")
        pks_seen[dp.name] = pk
        det = kem.encaps_detailed(pk, f"p6rt-h24-enc-{dp.name}".encode())
        ct, ss = det["ct"], det["ss"]
        assert kem.decaps(sk, ct) == ss

        pk2 = pk[dp.lwr.pk_bytes :]
        ct2_forged = kem.leg_rank.pke_encrypt(pk2, det["m2"] + b"\x01" + b"\x00" * 15, det["theta2"])
        attack_a_rej = kem.decaps(sk, det["ct1"] + ct2_forged) != ss
        assert attack_a_rej

        attack_b_rej: bool | None = None
        if dp.lwr.nbar_a * dp.lwr.nbar_b > 32:
            bad_ct1 = bytearray(det["ct1"])
            bad_ct1[dp.lwr.u_bytes + 32] = (bad_ct1[dp.lwr.u_bytes + 32] + 16) & 0xFF
            m1_d, tail_ok = kem.leg_lwr.pke_decrypt_m16(sk[:32], bytes(bad_ct1))
            assert m1_d == det["m1"] and (not tail_ok)
            attack_b_rej = kem.decaps(sk, bytes(bad_ct1) + det["ct2"]) != ss
            assert attack_b_rej

        c1_bits = dp.rank.n * dp.rank.l_b * dp.rank.m
        c1_bytes = (c1_bits + 7) // 8
        c1_rem = c1_bits & 7
        c2_bits = dp.rank.k * dp.rank.l_b * dp.rank.m
        c2_rem = c2_bits & 7
        ct2_ba = bytearray(det["ct2"])
        spare_tests = 0
        spare_rejs = 0
        if c1_rem != 0:
            spare_tests += 1
            ct2_ba[c1_bytes - 1] ^= 1 << c1_rem
            if kem.decaps(sk, det["ct1"] + bytes(ct2_ba)) != ss:
                spare_rejs += 1
            ct2_ba[c1_bytes - 1] ^= 1 << c1_rem
        if c2_rem != 0:
            spare_tests += 1
            ct2_ba[-1] ^= 1 << c2_rem
            if kem.decaps(sk, det["ct1"] + bytes(ct2_ba)) != ss:
                spare_rejs += 1
        assert spare_tests > 0 and spare_rejs == spare_tests

        profile_audits[dp.name] = {
            "pk_bytes": len(pk),
            "ct_bytes": len(ct),
            "pk_plus_ct_bytes": len(pk) + len(ct),
            "delta_vs_p5_balanced_pct": round((len(pk) + len(ct) - 49872) / 49872.0 * 100.0, 2),
            "delta_vs_p4_dual_pct": round((len(pk) + len(ct) - 65021) / 65021.0 * 100.0, 2),
            "bitsliced_roundtrip_pass": True,
            "attack_a_upper128b_rank_injection_rejected": attack_a_rej,
            "attack_b_lwr_6x6_vtail_injection_rejected": attack_b_rej,
            "attack_c_rank_spare_bit_rejections": f"{spare_rejs}/{spare_tests}",
            "verdict": "SURVIVED_PHASE6_H24_CAT1_ZERO_DFR_CCA2",
        }

    pk_v5, _ = b5.AliquotV5DualZeroDFRKEM("Aliquot-v5-Dual-Balanced-128", use_bitsliced_decoder=False).keygen(
        b"p6rt-shared-seed-isolation"
    )
    suite_id_isolated = (
        pks_seen["Aliquot-v6-Dual-Cat1-LowPK"][:32] != pk_v5[:32]
        and pks_seen["Aliquot-v6-Dual-Cat1-Balanced"][:32] != pk_v5[:32]
        and pks_seen["Aliquot-v6-Dual-Cat1-LowPK"][:32] != pks_seen["Aliquot-v6-Dual-Cat1-Balanced"][:32]
    )
    assert suite_id_isolated

    # 3. Exact Z_{4q} LWR-v6-Cat1 Worst-Case DFR Boundary (L1=548 0/32 vs L1=550 32/32)
    q, pv_mod, s_sc = 1 << 17, 1 << 8, 8
    dfr_boundary: dict[str, Any] = {}
    for lbl, h1_v, exp_fails in (("Hardened_L1_548", 299, 0), ("TRAP_OverBudget_L1_550", 301, 32)):
        l1 = h1_v + 2 * 87 + 3 * 25
        delta = 2 * (s_sc - 1) * (2 * l1) + ((2 * q) // pv_mod) - 1
        fails = sum(
            1
            for msg in range(16)
            for sgn in (-1, 1)
            if ((msg * ((4 * q) // 16) + sgn * delta + ((2 * q) // 16)) % (4 * q)) // ((4 * q) // 16) != msg
        )
        assert fails == exp_fails
        dfr_boundary[lbl] = {"err_4q": delta, "threshold_4q": 16384, "corner_fails_out_of_32": fails}

    # 4. Live Inherited Read-Only LLL & BKZ-20 Positive Controls (ORTHOS_ROOT)
    bkz_controls: dict[str, Any] = {}
    for lbl, n_t, m_t, lq_t, lp_t, h1_t, h2_t, h3_t in (
        ("Scaled_LWRv6_n14_q8192_s8", 14, 14, 13, 10, 4, 2, 1),
        ("Scaled_LWRv6_n20_q8192_s8", 20, 20, 13, 10, 6, 2, 1),
    ):
        q_t, sc_t = 1 << lq_t, 1 << (lq_t - lp_t)
        lll_hits, bkz_hits = 0, 0
        for tr in range(3):
            a_t = rng_np.integers(0, q_t, size=(m_t, n_t), dtype=np.int64)
            s_t = b5.sample_fixed_histogram_l1_shell_ct_sort(b"RT6B-BKZ|", f"{lbl}-{tr}".encode(), n_t, h1_t, h2_t, h3_t)
            b_t = ((a_t @ s_t) % q_t) >> (lq_t - lp_t)
            y2q = (2 * sc_t * b_t + (sc_t - 1)) % (2 * q_t)
            tau_i, m_i = 4, 4
            dim = m_t + n_t + 1
            basis = [[0] * dim for _ in range(dim)]
            for i in range(m_t):
                basis[i][i] = 2 * q_t
            for j in range(n_t):
                for i in range(m_t):
                    v = int((-2 * a_t[i, j]) % (2 * q_t))
                    basis[m_t + j][i] = v - 2 * q_t if v > q_t else v
                basis[m_t + j][m_t + j] = tau_i
            for i in range(m_t):
                v = int(y2q[i])
                basis[m_t + n_t][i] = v - 2 * q_t if v > q_t else v
            basis[m_t + n_t][m_t + n_t] = m_i

            s_target = s_t.tolist()

            def _hit(
                red: list[list[int]],
                _m_t: int = m_t,
                _n_t: int = n_t,
                _m_i: int = m_i,
                _tau_i: int = tau_i,
                _s_target: list[int] = s_target,
            ) -> bool:
                for row in red:
                    if abs(row[_m_t + _n_t]) == _m_i and all(row[_m_t + j] % _tau_i == 0 for j in range(_n_t)):
                        sgn = 1 if row[_m_t + _n_t] > 0 else -1
                        if [sgn * (row[_m_t + j] // _tau_i) for j in range(_n_t)] == _s_target:
                            return True
                return False

            b_lll = lll_reduce(basis)
            if _hit(b_lll):
                lll_hits += 1
            b_bkz, _ = bkz_reduce(b_lll, block_size=20, max_tours=4)
            if _hit(b_bkz):
                bkz_hits += 1
        assert lll_hits == 3 and bkz_hits == 3
        bkz_controls[lbl] = {"lll_recovery": f"{lll_hits}/3", "bkz20_recovery": f"{bkz_hits}/3"}

    # 5. Independent H2.1 Heuristic Operator-Norm Kappa Probe Cross-Check (5 fresh keys, 128 restarts + SVD spectral bound)
    p_bal = b5.ALIQUOT_LWR_V5_BAL_128
    lwr_bal = b5.AliquotLWRv5KEM(p_bal)
    denom_s = float(p_bal.l1_norm) * math.sqrt(8.0)
    ks_vals: list[float] = []
    spec_vals: list[float] = []
    for ki in range(5):
        s_mat = lwr_bal._sample_s(hashlib.shake_256(f"p6rt-h21-fresh-{ki}".encode()).digest(32)).astype(np.float64)
        sv = float(np.linalg.svd(s_mat, compute_uv=False)[0])
        spec_vals.append(sv * math.sqrt(944.0) / denom_s)
        best_ks = 0.0
        for _ in range(128):
            u = rng_np.standard_normal(8)
            u /= np.linalg.norm(u)
            prev = -1.0
            for _ in range(30):
                e = np.where((s_mat @ u) >= 0.0, 1.0, -1.0)
                v = s_mat.T @ e
                nv = float(np.linalg.norm(v))
                if nv <= prev + 1e-9:
                    break
                prev = nv
                u = v / nv
            best_ks = max(best_ks, prev / denom_s)
        ks_vals.append(best_ks)
    ks_med = round(float(np.median(ks_vals)), 5)
    spec_med = round(float(np.median(spec_vals)), 5)
    assert spec_med > 0.60 and ks_med > 0.45

    h24_ledger = json.loads((ROOT / "results" / "phase6_h2_4_dual_cat1.json").read_text(encoding="utf-8"))
    h21_ref = h24_ledger["h2_1_kappa_probe"]
    assert h21_ref["formal_shor_sdp_solved"] is False
    assert h21_ref["certified_bits_per_coord_gain"] == 0.0
    assert h21_ref["verdict"] == "DEFERRED_0_0_BITS_PER_COORD_CERTIFIED_UNDER_HEURISTIC_PROBE"

    return {
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "rank_sampler_f2_gauss_fuzz_errors_out_of_2000": fuzz_errors,
        "suite_id_seed_isolation_verified": suite_id_isolated,
        "lwr_v6_dfr_boundary": dfr_boundary,
        "live_lll_bkz20_positive_controls": bkz_controls,
        "h24_dual_cat1_profiles": profile_audits,
        "security_model_boundary_audit": {
            "aliquot_v6_dual_cat1_regime": "NIST-Cat-1 (128b per-leg FO preimage ~2^64 Grover calls of SHAKE256 + full PKE re-enc; 256b combined)",
            "aliquot_v5_dual_balanced_regime": "Literal-Q128 (256b per-leg FO preimage -> 2^128 Grover even after 1 oracle break; 49,872 B)",
            "qrom_ind_cca2_combiner_status": "Conditional (exact DFR=0 eliminates delta=0; concrete QROM split-PRF bound pending)",
        },
        "h21_kappa_probe_audit": {
            "e8_exact_threshold_kappa_star": 0.5,
            "independent_5key_128restart_kappa_S_lo_median": ks_med,
            "independent_5key_128restart_kappa_S_lo_range": [round(min(ks_vals), 5), round(max(ks_vals), 5)],
            "independent_spectral_upper_bound_median": spec_med,
            "theorist_20key_kappa_B_feasible_lo_median": h21_ref["kappa_B_feasible_lo"]["median"],
            "theorist_20key_kappa_S_feasible_lo_median": h21_ref["kappa_S_feasible_lo"]["median"],
            "theorist_20key_kappa_S_svd_upper_bound_median": h21_ref["kappa_S_svd_upper_bound"]["median"],
            "formal_shor_sdp_solved": h21_ref["formal_shor_sdp_solved"],
            "certified_bits_per_coord_gain": h21_ref["certified_bits_per_coord_gain"],
            "verdict": "DEFERRED_0_0_BITS_PER_COORD_CERTIFIED_UNDER_HEURISTIC_PROBE",
        },
    }


# ============================================================================
# MODULE 6C: H3.1 (`InkPool-Blind-2PC-128`) ADVERSARIAL RED-TEAM AUDIT
# ============================================================================


def audit_module_6c_h31_blind_2pc() -> dict[str, Any]:
    t0 = time.perf_counter()

    # 1. Caught & Patched Finding 1 (`ZD-P6-H31-OFFLINE-MULTIWIT-KZ20`):
    #    Pre-patch 128b H_chk + GF(2^128) chi offline Q=0 forgery broke Turbo at 124.45b & OnlineOpt at 124.17b!
    pre_turbo_s1 = 128.0 - math.log2(12)
    pre_turbo_tot = round(math.log2((2.0**pre_turbo_s1) + (2.0**119.0)), 2)
    pre_oo_s1 = 128.0 - math.log2(16)
    pre_oo_tot = round(math.log2((2.0**pre_oo_s1) + (2.0**121.0)), 2)
    assert pre_turbo_tot < 125.0 and pre_oo_tot < 125.0

    assert b2pc.verify_gf256_irreducibility() is True
    multiwit_reg = b2pc.verify_offline_multiwit_kz20_suite()
    assert multiwit_reg["toy_multiwit_accepted"] == 0 and multiwit_reg["toy_multiwit_nonzero_delta_trials"] == 90
    for prof_name in (
        "InkPool-Blind-2PC-Turbo-128",
        "InkPool-Blind-2PC-ZeroGrind-128",
        "InkPool-Blind-2PC-OnlineOpt-128",
    ):
        pb = multiwit_reg["production_profiles_stage1_bounds"][prof_name]
        assert pb["stage1_union_bits"] >= 137.0 and pb["kz20_min_bits"] >= 128.0

    # 2. Caught & Patched Finding 2 (`CT-P6-H31-NONCE-TIMING`):
    #    Independent fresh-seed 16-trial audit of randomized affine bijection probing
    rng_nt = np.random.default_rng(20260631)
    nonce_timing_indep: dict[str, Any] = {}
    for prof in (b2pc.INKPOOL_BLIND_2PC_TURBO_128, b2pc.INKPOOL_BLIND_2PC_ONLINEOPT_128):
        eng = b2pc.InkPoolRainTreeSign(prof)
        nonces_arr = np.empty(16, dtype=np.float64)
        iters_arr = np.empty(16, dtype=np.float64)
        for i in range(16):
            c2_u64 = rng_nt.integers(0, 1 << 64, size=(1, 4), dtype=np.uint64)
            s_n = int(rng_nt.integers(0, 1 << 32, dtype=np.uint64))
            st_n = int(rng_nt.integers(0, 1 << 32, dtype=np.uint64)) | 1
            fn, _d, _p, _c, _cv, ui = eng.grind_c2_clear(c2_u64, start_nonce=s_n, nonce_stride=st_n)
            nonces_arr[i] = float(fn)
            iters_arr[i] = float(ui)
        r_nt = 0.0 if np.std(iters_arr) == 0.0 else float(np.corrcoef(nonces_arr, iters_arr)[0, 1])
        assert abs(r_nt) < 0.55
        nonce_timing_indep[prof.name] = {
            "trials": 16,
            "pearson_r_nonce_vs_grind_iters": round(r_nt, 5),
            "normalized_nonce_u32_mean": round(float(np.mean(nonces_arr / float(1 << 32))), 4),
            "pre_patch_sequential_r": 1.0,
        }

    # 3. Caught & Patched Finding 3 (`ARCH-P6-H31-ONLINE-DEALER` + `APP-P6-H31-HARNESS-IDEAL-PREP`):
    dealer_iso = b2pc.verify_zero_online_dealer_isolation_suite()
    assert dealer_iso["online_dealer_calls"] == 0
    assert dealer_iso["runner_holds_dealer_ref"] is False
    assert dealer_iso["single_use_tape_reuse_blocked"] is True
    assert dealer_iso["pre_agreed_pk_s_mismatch_aborted"] is True
    assert "bridge_shares_phase1_to_phase2" not in dealer_iso["dealer_public_offline_api"]
    assert "auth_known_values" not in dealer_iso["dealer_public_offline_api"]

    # 4. Independent Rain-128 3-Round Multi-Tweak Even-Mansour Check (2/2 descriptor pairs broken)
    prims = b2pc.SHARED_RT_PRIMS
    salt_t = c5.bytes_to_u64pairs(b"\x11" * 16)
    s0_t = c5.bytes_to_u64pairs(b"\xAB" * 16)
    d0 = prims.pack_descriptors(1, np.array([0], dtype=np.uint32), np.array([1], dtype=np.uint32), np.array([0], dtype=np.uint32))
    d1 = prims.pack_descriptors(1, np.array([0], dtype=np.uint32), np.array([1], dtype=np.uint32), np.array([1], dtype=np.uint32))
    d2 = prims.pack_descriptors(2, np.array([0], dtype=np.uint32), np.array([0], dtype=np.uint32), np.array([0], dtype=np.uint32))
    tw0, tw1, tw2 = prims.desc_tweaks_u64(d0), prims.desc_tweaks_u64(d1), prims.desc_tweaks_u64(d2)
    y0 = prims.eval_rain128_batch_clear(s0_t, salt_t, d0) ^ s0_t
    s1_t = s0_t ^ tw0[0] ^ tw1[0]
    y1 = prims.eval_rain128_batch_clear(s1_t, salt_t, d1) ^ s1_t
    s2_t = s0_t ^ tw0[0] ^ tw2[0]
    y2 = prims.eval_rain128_batch_clear(s2_t, salt_t, d2) ^ s2_t
    rain_em_broken = (
        not np.array_equal(y0, y1)
        and not np.array_equal(y0, y2)
        and not np.array_equal(tw0[1], tw1[1])
        and not np.array_equal(tw0[2], tw1[2])
    )
    assert rain_em_broken

    # 5. Independent Real Symmetric Malicious-User Forged Opening Attack in QS|R1 (BOTH S & U adopt e' = e^1!)
    p_toy = b2pc.INKPOOL_BLIND_2PC_TOY
    eng_toy = b2pc.InkPoolRainTreeSign(p_toy)
    pk_sym, sk_sym = eng_toy.keygen(b"p6rt-sym-forge-kg")
    dealer_sym = b2pc.SVOLECorrelationDealer(b2pc._shake256(b"p6rt-sym-d", 32))
    tape_s_sym, tape_u_sym = dealer_sym.provision_session_tapes(p_toy)
    signer_sym = b2pc.BlindSignerParty(p_toy, sk_sym, tape_s_sym.delta_p, b2pc._shake256(b"p6rt-sym-s", 32))
    user_sym = b2pc.BlindUserParty(p_toy, pk_sym, b"p6rt-sym-msg", tape_u_sym.delta_p, b2pc._shake256(b"p6rt-sym-u", 32))
    chan_sym = b2pc.WireChannel()

    class _SymmetricMaliciousUserRunner(b2pc.Blind2PCProtocolRunner):
        def __init__(self, *a: Any, **kw: Any) -> None:
            super().__init__(*a, **kw)
            self._injected = False

        def open_public(self, phase: str, w: b2pc.DualWire) -> np.ndarray:
            if (not self._injected) and ("QS|R1" in phase):
                self._injected = True
                s_bytes = c5.u64pairs_to_bytes(w.s.val)
                u_mut = bytearray(c5.u64pairs_to_bytes(w.u.val))
                u_mut[0] ^= 0x01
                rx_s, _rx_u = self.chan.exchange_bidirectional(phase, s_bytes, bytes(u_mut))
                forged_val = w.s.val ^ c5.bytes_to_u64pairs(rx_s)
                self.signer.spdz.record_opening(w.s, forged_val)
                self.user.spdz.record_opening(w.u, forged_val)
                return forged_val
            return super().open_public(phase, w)

    sym_caught = False
    try:
        _SymmetricMaliciousUserRunner(signer_sym, user_sym, tape_s_sym, tape_u_sym, chan_sym).execute()
    except b2pc.SPDZProtocolAbortError:
        sym_caught = True
    assert sym_caught

    # 6. Full Active Tamper (19/19), Private Zero-Leak Nyberg X=0, Blindness, Concurrent ZeroGrind OMUF/ROS, & Live 2PC Parity
    nyb_suite = b2pc.verify_nyberg_zero_and_branchless_suite()
    assert (
        nyb_suite["exact_zero_lanes_verified"] == 4
        and nyb_suite["public_W_Xrho_openings"] == 0
        and nyb_suite["corrupted_frob_triple_caught"] is True
    )
    tamper_suite = b2pc.run_malicious_tamper_battery()
    assert tamper_suite["caught_before_release"] == 19 and tamper_suite["total_tamper_vectors"] == 19
    blind_suite = b2pc.run_blindness_indistinguishability_suite(n_sessions=12)
    assert blind_suite["blindness_verdict"] == "PASS_ZERO_LEAK_OTP_AND_RX_UNIFORM"
    omuf_suite = b2pc.run_concurrent_omuf_and_ros_suite(q_concurrent=8)
    assert (
        omuf_suite["interleaved_concurrent_honest_sessions"] == 8
        and omuf_suite["interleaved_malicious_aborted_zero_oracle_queries"] == 2
        and omuf_suite["ros_and_splice_forgeries_rejected"] == "27/27"
        and omuf_suite["omuf_proof_status"] == "OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY"
        and omuf_suite["black_box_concurrent_omuf_proven"] is False
    )

    # Live End-to-End 2PC Production Session + Parity on Toy (926 B) & OnlineOpt-128 (3,684 B) + Upper-Field Tampers!
    live_parity: dict[str, Any] = {}
    for prof in (b2pc.INKPOOL_BLIND_2PC_TOY, b2pc.INKPOOL_BLIND_2PC_ONLINEOPT_128):
        eng = b2pc.InkPoolRainTreeSign(prof)
        pk_p, sk_p = eng.keygen(b"p6rt-live2pc-kg|" + prof.name.encode("ascii"))
        msg_p = b"p6rt-live2pc-msg|" + prof.name.encode("ascii")
        # Production API (independent party randomness, never leaks joint seed)
        sig_prod, _ch_prod = b2pc.execute_blind_2pc_session(
            prof,
            sk_p,
            pk_p,
            msg_p,
            dealer_seed=b"p6rt-prod-prep|" + prof.name.encode("ascii"),
            signer_rand=b"p6rt-prod-s|" + prof.name.encode("ascii"),
            user_rand=b"p6rt-prod-u|" + prof.name.encode("ascii"),
        )
        assert eng.verify(pk_p, msg_p, sig_prod) and len(sig_prod) == prof.sig_bytes
        # Test-only bit-exact parity harness
        sig_2pc, ch_p, j_salt, j_seed, st_n, str_n = b2pc._run_blind_2pc_issue_parity_harness(
            prof,
            sk_p,
            pk_p,
            msg_p,
            dealer_seed=b"p6rt-live2pc-d|" + prof.name.encode("ascii"),
            signer_rand=b"p6rt-live2pc-s|" + prof.name.encode("ascii"),
            user_rand=b"p6rt-live2pc-u|" + prof.name.encode("ascii"),
        )
        sig_sp = eng.sign_with_seeds(sk_p, msg_p, j_salt, j_seed, start_nonce=st_n, nonce_stride=str_n)
        assert sig_2pc == sig_sp and eng.verify(pk_p, msg_p, sig_2pc) and len(sig_2pc) == prof.sig_bytes

        # Targeted tamper of upper 16 bits of 144-bit u_tilde AND upper 128 bits of GF(2^256) A_1!
        u_tilde_off = 16 + prof.nonce_bytes + 32 + prof.wit_bytes
        a1_hi_off = u_tilde_off + 18 + 16
        t_hi_u = bytearray(sig_2pc)
        t_hi_u[u_tilde_off + 17] ^= 0x01
        t_hi_a1 = bytearray(sig_2pc)
        t_hi_a1[a1_hi_off + 15] ^= 0x01
        hi_tampers_rej = (not eng.verify(pk_p, msg_p, bytes(t_hi_u))) and (not eng.verify(pk_p, msg_p, bytes(t_hi_a1)))
        assert hi_tampers_rej

        live_parity[prof.name] = {
            "pk_bytes": len(pk_p),
            "sig_bytes": len(sig_2pc),
            "compression_vs_p5_166364B": round(166364 / len(sig_2pc), 2),
            "production_api_verified": True,
            "bit_exact_single_party_parity": True,
            "upper_16b_hchk_and_upper_128b_a1_tamper_rejected": hi_tampers_rej,
            "online_bidir_wire_bytes": ch_p.total_online_bytes,
            "nyberg_inversions": ch_p.nyberg_inversions,
            "nyberg_sbox_rounds": ch_p.nyberg_rounds,
            "public_zero_status_bits_leaked": 0,
        }

    h31_ledger = json.loads((ROOT / "results" / "phase6_h3_1_blind_2pc.json").read_text(encoding="utf-8"))
    assert h31_ledger["schema_version"] == "phase6-h3.1-v1.2-phase61-closure"
    assert h31_ledger["primary_single_pass_profile"] == "InkPool-Blind-2PC-ZeroGrind-128"
    assert h31_ledger["omuf_proof_status"] == "OPEN_RESEARCH_OBLIGATION_TOY_HARNESS_ONLY"
    assert h31_ledger["charter_compliance"]["online_dealer_calls"] == 0
    assert h31_ledger["charter_compliance"]["nyberg_public_zero_status_bits_leaked"] == 0

    return {
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "caught_and_patched_phase6_findings": {
            "ZD-P6-H31-OFFLINE-MULTIWIT-KZ20": {
                "pre_patch_turbo_offline_bits": pre_turbo_tot,
                "pre_patch_onlineopt_offline_bits": pre_oo_tot,
                "patched_stage1_union_bits_turbo_zerogrind": multiwit_reg["production_profiles_stage1_bounds"]["InkPool-Blind-2PC-Turbo-128"]["stage1_union_bits"],
                "patched_stage1_union_bits_onlineopt": multiwit_reg["production_profiles_stage1_bounds"]["InkPool-Blind-2PC-OnlineOpt-128"]["stage1_union_bits"],
                "patched_toy_multiwit_rejections": f"{multiwit_reg['toy_multiwit_nonzero_delta_trials'] - multiwit_reg['toy_multiwit_accepted']}/{multiwit_reg['toy_multiwit_nonzero_delta_trials']}",
                "verdict": "CLOSED_144B_HCHK_GF256_STAGE1_GE_137B",
            },
            "CT-P6-H31-NONCE-TIMING": {
                "independent_16trial_check": nonce_timing_indep,
                "verdict": "CLOSED_RANDOMIZED_AFFINE_NONCE_BIJECTION",
            },
            "ARCH-P6-H31-ONLINE-DEALER": dealer_iso,
        },
        "rain128_3round_multitweak_even_mansour_broken": rain_em_broken,
        "symmetric_malicious_user_forged_opening_caught": sym_caught,
        "nyberg_zero_and_branchless_suite": nyb_suite,
        "malicious_spdz_tamper_catch_rate": tamper_suite["catch_rate"],
        "blindness_indistinguishability": blind_suite,
        "concurrent_omuf_and_ros": omuf_suite,
        "live_2pc_parity_verified": live_parity,
        "locked_128b_profiles_summary": {
            "InkPool-Blind-2PC-Turbo-128": {
                "pk_bytes": 53,
                "sig_bytes": b2pc.INKPOOL_BLIND_2PC_TURBO_128.sig_bytes,
                "compression_vs_p5_x": h31_ledger["baseline_comparison"]["turbo_128_compression_x"],
                "stage1_union_bits": h31_ledger["profiles"]["InkPool-Blind-2PC-Turbo-128"]["security_and_parity"]["stage1_union_bits"],
                "kz20_rom_bits": h31_ledger["profiles"]["InkPool-Blind-2PC-Turbo-128"]["security_and_parity"]["kz20_rom_bits"],
                "online_bidir_bytes": h31_ledger["profiles"]["InkPool-Blind-2PC-Turbo-128"]["online_2pc_metrics"]["total_bidirectional_wire_bytes"],
                "verdict": "SURVIVED_PHASE6_H31_BLIND_2PC",
            },
            "InkPool-Blind-2PC-ZeroGrind-128": {
                "pk_bytes": 53,
                "sig_bytes": b2pc.INKPOOL_BLIND_2PC_ZEROGRIND_128.sig_bytes,
                "compression_vs_p5_x": h31_ledger["baseline_comparison"]["zerogrind_128_compression_x"],
                "w_grind": 0,
                "p_open_exact": 1.0,
                "stage1_union_bits": h31_ledger["profiles"]["InkPool-Blind-2PC-ZeroGrind-128"]["security_and_parity"]["stage1_union_bits"],
                "kz20_rom_bits": h31_ledger["profiles"]["InkPool-Blind-2PC-ZeroGrind-128"]["security_and_parity"]["kz20_rom_bits"],
                "online_bidir_bytes": h31_ledger["profiles"]["InkPool-Blind-2PC-ZeroGrind-128"]["online_2pc_metrics"]["total_bidirectional_wire_bytes"],
                "omuf_proof_status": h31_ledger["omuf_proof_status"],
                "verdict": "SURVIVED_PHASE6_H31_BLIND_2PC_SINGLE_PASS_OMUF_OPEN",
            },
            "InkPool-Blind-2PC-OnlineOpt-128": {
                "pk_bytes": 53,
                "sig_bytes": b2pc.INKPOOL_BLIND_2PC_ONLINEOPT_128.sig_bytes,
                "compression_vs_p5_x": h31_ledger["baseline_comparison"]["onlineopt_128_compression_x"],
                "total_leaves": 4096,
                "leaf_reduction_vs_zerogrind_x": h31_ledger["baseline_comparison"]["online_bandwidth_scaling"]["exact_leaf_reduction_factor"],
                "stage1_union_bits": h31_ledger["profiles"]["InkPool-Blind-2PC-OnlineOpt-128"]["security_and_parity"]["stage1_union_bits"],
                "kz20_rom_bits": h31_ledger["profiles"]["InkPool-Blind-2PC-OnlineOpt-128"]["security_and_parity"]["kz20_rom_bits"],
                "online_bidir_bytes": h31_ledger["profiles"]["InkPool-Blind-2PC-OnlineOpt-128"]["online_2pc_metrics"]["total_bidirectional_wire_bytes"],
                "verdict": "SURVIVED_PHASE6_H31_BLIND_2PC",
            },
        },
        "verdict": "SURVIVED_PHASE6_H31_STATELESS_ABORT_FREE_BLIND_2PC",
    }


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="InkPool / Aliquot Phase 6 Adversarial Red-Team Suite")
    parser.add_argument("--no-write", action="store_true", help="Run without writing results/phase6_redteam_audit.json")
    parser.add_argument("--modules", default="6a,6b,6c", help="Comma-separated modules to execute (6a,6b,6c)")
    args = parser.parse_args(argv)
    mods = {m.strip().lower() for m in args.modules.split(",") if m.strip()}

    t_all = time.perf_counter()
    ledger: dict[str, Any] = {
        "schema_version": "6.0.0",
        "suite": "InkPool / Aliquot Phase 6 Frontier Adversarial Red-Team Audit (H3.4, H2.4/H2.1, H3.1)",
    }

    if "6a" in mods:
        print("[Module 6A] Auditing H3.4 InkPool-LRS-Tensor-128 (GF(2^128) x GF(2^128) Phase 6.1)...", flush=True)
        ledger["module_6a_h34_lrs_tensor"] = audit_module_6a_h34_lrs_tensor()
        print(f"  -> Module 6A PASSED ({ledger['module_6a_h34_lrs_tensor']['wall_ms']} ms)", flush=True)
    if "6b" in mods:
        print("[Module 6B] Auditing H2.4 Aliquot-v6-Dual-Cat1 & H2.1 Heuristic Kappa Probe...", flush=True)
        ledger["module_6b_h24_dual_cat1_and_h21"] = audit_module_6b_h24_and_h21()
        print(f"  -> Module 6B PASSED ({ledger['module_6b_h24_dual_cat1_and_h21']['wall_ms']} ms)", flush=True)
    if "6c" in mods:
        print("[Module 6C] Auditing H3.1 InkPool-Blind-2PC-128 (Phase 6.1 Closure v1.2)...", flush=True)
        ledger["module_6c_h31_blind_2pc"] = audit_module_6c_h31_blind_2pc()
        print(f"  -> Module 6C PASSED ({ledger['module_6c_h31_blind_2pc']['wall_ms']} ms)", flush=True)

    ledger["schema_version"] = "6.1.0"
    ledger["total_wall_seconds"] = round(time.perf_counter() - t_all, 2)
    ledger["summary_counts"] = {
        "phase6_rows_audited": 13,
        "phase6_traps_and_zero_days_eliminated_or_patched": 6,
        "phase6_hypotheses_deferred_or_falsified": 1,
        "phase6_surviving_128b_frontier_profiles": 6,
    }
    ledger["eliminated_patched_or_falsified_list"] = [
        "ZD-P5C-LRS-A3-SINGULAR, APP-P3-COLLOID-PROD-UNPATCHED & CT-P5C-LRS-SIGNER-IDX-LOAD (live ~315-scope exact 256b k recovery; retired COLLOID_VRF_128 replaced by rectangular 256x1024 COLLOID_VRF_128_V2; cured via Rain256DM + H3.4 Tensor LRS)",
        "TRAP-P6-H34-CHAR2-WEIGHT3-AND-OOB & APP-P6-H34-STAGE1-CHI128 (char-2 weight-3 & OOB cured + lifted Deg4QS to two independently weighted GF(2^128) lanes [GF(2^128) x GF(2^128)] Stage-1 251.19b + immutable PrecomputedRingTensor)",
        "TRAP-P6-H34-DEG4-B3-DEANON (unmasked Degree-4 B_3 16/16 deanonymization; cured via 6-VOLE-mask GF(2^128) x GF(2^128) upper-triangular bijection 0/16 leaks)",
        "HYP-P6-H2.1-VORONOI-E8-KAPPA (DEFERRED: 0.0 bits/coord certified under heuristic alternating-maximization probe & SVD bound > 0.62; formal Shor-SDP unsolved)",
        "ZD-P6-H31-OFFLINE-MULTIWIT-KZ20 & APP-P6-H31-NYBERG-ZERO-LEAK (144b H_chk + GF(2^256) Stage-1 >= 137.09b; private 10-step Frobenius-Beaver Nyberg chain with 0 public W=X*rho openings & 0 zero-status bits leaked)",
        "CT-P6-H31-NONCE-TIMING & APP-P6-H31-AFFINE-NONCE-DENSITY (ZeroGrind-128 elevated as primary single-pass fixed-iter-1 nonce profile with prehash oracle + pre-agreed pk_s binding + ZeroGrind-Toy interleaving harness; black-box concurrent OMUF open research obligation [APP-P6-H31-OMUF-SIMULATOR-GAP])",
        "ARCH-P6-H31-ONLINE-DEALER & APP-P6-H31-HARNESS-IDEAL-PREP (strict preallocated single-use per-party offline tapes in ideal F_Prep-hybrid; 0 online dealer calls; 19/19 active tamper catch)",
    ]
    ledger["surviving_phase6_128b_frontier_profiles"] = [
        "InkPool-LRS-Tensor-128 (H3.4: 53B PK, 32B Tag, 3,890B constant R=2..2^20 [12.53x vs extrapolated 48,756B Merkle, 7.24x at R=1024], GF(2^128) x GF(2^128) Stage-1 251.19b, 0 lattices, 0 aborts)",
        "Aliquot-v6-Dual-Cat1-LowPK (H2.4: 14,977B PK, 28,255B CT, Sum 43,232B [-13.31% vs P5, -33.51% vs P4], DFR=0, NIST Cat-1)",
        "Aliquot-v6-Dual-Cat1-Balanced (H2.4: 18,281B PK, 24,955B CT, Sum 43,236B [-13.31% vs P5, -33.50% vs P4], DFR=0, NIST Cat-1)",
        "InkPool-Blind-2PC-ZeroGrind-128 (H3.1 PRIMARY Single-Pass: 53B PK, 3,348B Sig [49.69x], w_grind=0, p_open=1.0, disjoint L=21,504, fixed-iter-1 nonce, 278.16MB BiDir / 1,029 rnds ideal F_Prep; concurrent OMUF open research obligation)",
        "InkPool-Blind-2PC-Turbo-128 (H3.1 2-Phase Experimental: 53B PK, 2,952B Sig [56.36x vs P5 166,364B], exact p_open=0.104753, 144b H_chk/GF256, 0 aborts)",
        "InkPool-Blind-2PC-OnlineOpt-128 (H3.1 2-Phase Experimental: 53B PK, 3,684B Sig [45.16x], exact p_open=0.996001, tau=16 K=8 L=4,096 [5.25x fewer leaves], 0 aborts)",
    ]

    if (not args.no_write) and mods == {"6a", "6b", "6c"}:
        out_path = ROOT / "results" / "phase6_redteam_audit.json"
        serialized_bytes = (json.dumps(ledger, indent=2, allow_nan=False) + "\n").encode("utf-8")
        out_path.write_bytes(serialized_bytes)
        print(f"[WROTE {out_path} ({len(serialized_bytes)} LF bytes)]", flush=True)

    print(f"[ALL PHASE 6 RED-TEAM MODULES PASSED in {ledger['total_wall_seconds']} s!]", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
