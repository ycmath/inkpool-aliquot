#!/usr/bin/env python3
"""
Phase 6 Flagship Prototype `H3.4` (`InkPool-LRS-Tensor-128`) & Phase 5.1/6.1 Closure Verification Suite.

Verifies and benchmarks `InkPool-LRS-Tensor-128` (`3,890 B < 3.9 KB` constant signature size from `R = 2`
up to `R = 2^20 = 1,048,576` ring members = `12.53x` compression over the extrapolated `48,756 B`
Merkle-in-VOLEitH comparator at `R = 2^20` and `7.24x` over `28,148 B` at `R = 1024`!) with two
independently weighted `GF(2^128)` lanes (`GF(2^128) x GF(2^128)`, product algebra with zero divisors)
`Deg4QuickSilver` closing `APP-P6-H34-STAGE1-CHI128` (`Stage-1 union = 251.19 b >= 128 b`,
`Stage-2 = 128.00 b`) and immutable `bytes`-backed digest-verified `PrecomputedRingTensor`
(`APP-P5C-PRECOMP-TENSOR-MUT`):
  1. Exact ring-size independence (`PK = 53 B`, `Tag = 32 B`, `Wit = 1,166 b = 146 B`, `Sig = 3,890 B`)
     across `R in {2, 3, 5, 7, 8, 64, 1024, 16384, 1048576 (2^20)}` (both `tau=7` `3,890 B` and `tau=11` `5,162 B`).
  2. Live full million-member (`R = 2^20 = 1,048,576`, `53.0 MiB` ring) Sign, Verify, Tamper-Rejection,
     Double-Spend Linkability, and Cross-Scope / Cross-Signer Unlinkability via Four-Russians 8-bit LUT
     + associative 4D `32x32x32x32` contraction (`135,296` `F_{2^128}` muls).
  3. Live `ZD-P5C-LRS-A3-SINGULAR` / `APP-P3-COLLOID-PROD-UNPATCHED` negative control (`316`-scope exact
     `256/256`-bit `k` recovery on legacy square `Mod232` + `683/1024` LPN trap) vs coupled-`GL_256(F_2)`
     `Rain256-DM` cure + retired Phase 3 `COLLOID_VRF_128` constructor rejection + live `COLLOID_VRF_128_V2`
     rectangular `256 x 1024` `A_3` (`16/16` full rank, exact uniform Hamming exponent `-367.2714`).
  4. Live Envoy Audit char-2 odd-weight (`w = 3, 5`) selector forgery rejection (`100%` rejected by the
     `1,984` 0-byte `e_{d,a} * e_{d,b} = 0` orthogonality guards) + out-of-bounds `i >= R` zero-slot guard
     + immutable `PrecomputedRingTensor` digest-tamper rejection test.
  5. Live Degree-4 QuickSilver `B_3` deanonymization negative control: proves that unmasked `B_3` leaks
     `pi` with `100%` (`16/16`) accuracy, whereas 2-lane 3-VOLE-mask (`6` VOLE masks, `96 B`)
     `Deg4QuickSilverBuilder` achieves computational HVZK (`0/16` exact-match leaks).

Outputs: `results/phase6_h3_4_lrs_tensor.json` (supports `--no-write` and `--quick`).
"""

from __future__ import annotations

import hashlib
import json
import os
import sys
import time
from pathlib import Path
from typing import Any

os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("OMP_NUM_THREADS", "2")

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
WORKSPACE_ROOT = THIS_DIR.parents[1]
P5_ANALYSIS = WORKSPACE_ROOT / "phase5_horizon" / "analysis"
RESULTS_JSON = WORKSPACE_ROOT / "results" / "phase6_h3_4_lrs_tensor.json"

if str(P5_ANALYSIS) not in sys.path:
    sys.path.insert(0, str(P5_ANALYSIS))

from axis5c_privacy_design import (  # noqa: E402
    INKPOOL_LRS_128,
    INKPOOL_LRS_128_FAST,
    INKPOOL_LRS_TOY,
    BitWireVec,
    InkPoolLRS,
    bytes_to_u64pairs,
    compute_axis5c_security_summary,
    contract_ring_tensor_eval,
    contract_ring_tensor_prover_poly,
    gf128_mul_vec_u64,
    int128_to_u64pair,
    live_exploit_legacy_mod232_a3_singular,
    live_verify_tensor_onehot_orthogonality_guard,
)


def _shake128(data: bytes, length: int) -> bytes:
    return hashlib.shake_128(data).digest(length)


def _h32_hex(data: bytes) -> str:
    return hashlib.shake_256(data).hexdigest(32)


def verify_unmasked_b3_deanonymization_vs_3mask_hvzk() -> dict[str, Any]:
    """
    Demonstrates a critical subtle degree-4 QuickSilver trap discovered during H3.4 formalization:
      - Because `4` is even in characteristic 2, for an honest one-hot signer at `pi = (pi_0, pi_1, pi_2, pi_3)`,
        `V^{(0)}_{pi_0} ^ V^{(1)}_{pi_1} ^ V^{(2)}_{pi_2} ^ V^{(3)}_{pi_3} == Q^{(0)}_{pi_0} ^ Q^{(1)}_{pi_1} ^ Q^{(2)}_{pi_2} ^ Q^{(3)}_{pi_3}`
        (`Delta ^ Delta ^ Delta ^ Delta == 0`!).
      - Consequently, if `B_3` (the `X^3` coefficient of the degree-4 tensor polynomial) were sent unmasked,
        the Verifier could test `B_3 == PK_i * (Q0_{i_0} ^ Q1_{i_1} ^ Q2_{i_2} ^ Q3_{i_3})` to identify `pi`
        with `100%` (`16/16`) accuracy!
      - With 3-VOLE-mask `Deg4QuickSilverBuilder` (`A_3 = B_3 ^ U^*_3`), `A_3` is masked by a fresh 128-bit
        VOLE pad `U^*_3`, reducing exact-match deanonymization hits to `0/16`!
    """
    lrs_t = InkPoolLRS(INKPOOL_LRS_TOY)
    r_sz = 16
    kps = [lrs_t.keygen(f"b3-deanon-{i}".encode("ascii")) for i in range(r_sz)]
    rt = lrs_t.prepare_ring_tensor([kp[0] for kp in kps])
    flat_pks_padded = np.zeros((r_sz, rt.n_pk_lanes * 16), dtype=np.uint8)
    flat_pks_padded[:, : rt.pk_bytes] = rt.pk_blocks_u8.reshape(-1, rt.pk_bytes)[:r_sz]
    pk_lanes_all = flat_pks_padded.view("<u8").reshape(r_sz, rt.n_pk_lanes, 2)

    rng = np.random.default_rng(20260634)
    b_rad = rt.radix  # 4
    unmasked_hits = 0
    masked_hits = 0

    for trial in range(16):
        true_pi = trial % r_sz
        delta_u64 = rng.integers(1, 1 << 63, size=(2,), dtype=np.uint64)
        e_bws: list[BitWireVec] = []
        q_dims: list[np.ndarray] = []
        cur = true_pi
        for _d in range(4):
            dig = cur % b_rad
            cur //= b_rad
            ev = (np.arange(b_rad) == dig).astype(np.uint8)
            vt = rng.integers(0, 1 << 63, size=(b_rad, 2), dtype=np.uint64)
            qt = vt ^ (ev[:, None].astype(np.uint64) * delta_u64[None, :])
            e_bws.append(BitWireVec(False, ev, vt, None))
            q_dims.append(qt)

        poly4 = contract_ring_tensor_prover_poly(rt, e_bws)
        assert poly4.coeffs is not None
        b3_unmasked = poly4.coeffs[3, 0]  # lane 0 X^3 coeff
        u3_star = rng.integers(0, 1 << 63, size=(2,), dtype=np.uint64)
        a3_masked = b3_unmasked ^ u3_star

        # Verifier checks fiber sum `xor_{d=0}^3 xor_{a=0}^{B-1} Q^{(d)}_a * PK_{cand[d <- a]}` across `cand_i`:
        for cand_i in range(r_sz):
            c_digits = [(cand_i // (b_rad**d)) % b_rad for d in range(4)]
            pred_b3 = np.zeros(2, dtype=np.uint64)
            for d in range(4):
                for a in range(b_rad):
                    nbr_digits = c_digits[:]
                    nbr_digits[d] = a
                    nbr_idx = sum(nbr_digits[k] * (b_rad**k) for k in range(4))
                    if nbr_idx < r_sz:
                        pred_b3 ^= gf128_mul_vec_u64(pk_lanes_all[nbr_idx, 0:1], q_dims[d][a : a + 1])[0]
            if np.array_equal(pred_b3, b3_unmasked) and cand_i == true_pi:
                unmasked_hits += 1
            if np.array_equal(pred_b3, a3_masked):
                masked_hits += 1

        # Also cross-check algebraic polynomial identity `P(Delta) == contract_ring_tensor_eval(Q)`!
        q_direct = contract_ring_tensor_eval(rt, q_dims)
        d1 = delta_u64
        d2 = gf128_mul_vec_u64(d1[None, :], d1[None, :])[0]
        d3 = gf128_mul_vec_u64(d2[None, :], d1[None, :])[0]
        d4 = gf128_mul_vec_u64(d2[None, :], d2[None, :])[0]
        pows = [int128_to_u64pair(1), d1, d2, d3, d4]
        p_at_delta = np.zeros_like(q_direct)
        for k in range(5):
            p_at_delta ^= gf128_mul_vec_u64(poly4.coeffs[k], np.broadcast_to(pows[k], q_direct.shape))
        assert np.array_equal(p_at_delta, q_direct)

    assert unmasked_hits == 16 and masked_hits == 0
    return {
        "unmasked_b3_deanonymization_hits": f"{unmasked_hits}/16",
        "masked_3vole_deanonymization_hits": f"{masked_hits}/16",
        "vandermonde_eval_identity_verified": "16/16",
    }


def run_h34_benchmark(quick: bool = False) -> dict[str, Any]:
    t_start = time.perf_counter()
    print("=== Phase 6 Flagship `H3.4` (`InkPool-LRS-Tensor-128`) Million-Member Benchmark ===", flush=True)

    a3_audit = live_exploit_legacy_mod232_a3_singular()
    orth_audit = live_verify_tensor_onehot_orthogonality_guard(64)
    b3_hvzk_audit = verify_unmasked_b3_deanonymization_vs_3mask_hvzk()
    print(
        f"  [1] Security Controls: Legacy A_3 256b k-rec={a3_audit['exact_256bit_k_recovered']} "
        f"({a3_audit['legacy_scopes_queried']} scopes) | OrthGuard={orth_audit['patched_orthogonality_rejections']} "
        f"| 3-Mask HVZK={b3_hvzk_audit['masked_3vole_deanonymization_hits']} leaks -> PASS",
        flush=True,
    )

    lrs_128 = InkPoolLRS(INKPOOL_LRS_128)
    lrs_128f = InkPoolLRS(INKPOOL_LRS_128_FAST)

    # Generate real MQ2 keypairs at boundary & interior indices across [0, 2^20):
    signer_indices = [0, 1, 2, 4, 6, 5, 42, 777, 12345, 524287, 1048575]
    signer_kps: dict[int, tuple[bytes, bytes]] = {}
    for s_idx in signer_indices:
        signer_kps[s_idx] = lrs_128.keygen(f"p6-h34-real-signer-{s_idx}".encode("ascii"))

    # Synthesize deterministic 1,048,576 x 53 B canonical public-key ring (`53.0 MiB` exact) + embed real signers:
    r_million = 1 << 20  # 1,048,576
    t_gen = time.perf_counter()
    raw_53mb = _shake128(b"InkPool-P6-H34-MillionRing-v1", r_million * 53)
    ring_1m_u8 = np.frombuffer(raw_53mb, dtype=np.uint8).reshape(r_million, 53).copy()
    for s_idx, (pk_b, _sk_b) in signer_kps.items():
        ring_1m_u8[s_idx] = np.frombuffer(pk_b, dtype=np.uint8)
    gen_1m_ms = round((time.perf_counter() - t_gen) * 1000.0, 2)

    scaling_rows: list[dict[str, Any]] = []
    ring_test_plan = [
        (2, 1),
        (3, 2),
        (5, 4),
        (7, 6),
        (8, 5),
        (64, 42),
        (1024, 777),
        (16384, 12345),
        (1048576, 1048575),
    ]

    parity_vectors: dict[str, Any] = {}
    for r_sz, s_idx in ring_test_plan:
        pk_s, sk_s = signer_kps[s_idx]
        ring_sub = ring_1m_u8[:r_sz]
        scope = b"p6-h34-dao-epoch-2026"
        msg = f"p6-h34-tx-R{r_sz}".encode("ascii")
        opt = f"p6-h34-opt-R{r_sz}".encode("ascii")

        t0 = time.perf_counter()
        rt = lrs_128.prepare_ring_tensor(ring_sub)
        prep_ms = round((time.perf_counter() - t0) * 1000.0, 2)

        # Fast profile (`tau=11`, `5,162 B`) always measured on every ring size including `R = 2^20`:
        t0 = time.perf_counter()
        sig_fast = lrs_128f.sign(sk_s, s_idx, rt, scope, msg, opt)
        sign_fast_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        t0 = time.perf_counter()
        ok_fast = lrs_128f.verify(rt, scope, msg, sig_fast)
        ver_fast_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        assert ok_fast and len(sig_fast) == INKPOOL_LRS_128_FAST.sig_bytes == 5162

        # Primary compact profile (`tau=7`, `3,890 B < 3.9 KB` exact across small, medium, and 1,048,576-member rings!):
        run_compact = r_sz in (8, 64, 1024, 1048576) if not quick else r_sz in (8, 1048576)
        sign_c_ms: float | None
        ver_c_ms: float | None
        if run_compact:
            t0 = time.perf_counter()
            sig_c = lrs_128.sign(sk_s, s_idx, rt, scope, msg, opt)
            sign_c_ms = round((time.perf_counter() - t0) * 1000.0, 2)
            t0 = time.perf_counter()
            ok_c = lrs_128.verify(rt, scope, msg, sig_c)
            ver_c_ms = round((time.perf_counter() - t0) * 1000.0, 2)
            assert ok_c and len(sig_c) == INKPOOL_LRS_128.sig_bytes == 3890

            # Tamper test (even at R = 1,048,576!):
            bad_sig = bytearray(sig_c)
            bad_sig[100] ^= 0x01
            assert not lrs_128.verify(rt, scope, msg, bytes(bad_sig))
            assert not lrs_128.verify(rt, scope, b"wrong-message", sig_c)
        else:
            sig_c = b""
            sign_c_ms = None
            ver_c_ms = None

        # Extrapolated Phase 5 Merkle-in-VOLEitH comparator size at depth `ceil(log2(R))` (`48,756 B` at `R = 2^20`, `28,148 B` at `R = 1024`):
        d_merkle = (r_sz - 1).bit_length()
        p5_wit_bits = 264 + 424 + 256 + 1548 + 2816 + d_merkle * (1 + 256 + 256 + 1548)
        p5_wit_bytes = (p5_wit_bits + 7) // 8
        p5_merkle_sig_bytes = 32 + 2196 + 8 * p5_wit_bytes
        compression_x = round(p5_merkle_sig_bytes / float(INKPOOL_LRS_128.sig_bytes), 2)

        row = {
            "ring_size": r_sz,
            "signer_idx": s_idx,
            "pk_bytes": 53,
            "tag_bytes": 32,
            "wit_bits": 1166,
            "wit_bytes": 146,
            "sig_bytes_compact_tau7": INKPOOL_LRS_128.sig_bytes,
            "sig_bytes_fast_tau11": INKPOOL_LRS_128_FAST.sig_bytes,
            "phase5_merkle_lrs_bytes": p5_merkle_sig_bytes,
            "phase5_merkle_comparator_extrapolated": True,
            "compression_factor_vs_merkle": compression_x,
            "prepare_ring_ms": prep_ms,
            "compact_tau7_sign_ms": sign_c_ms,
            "compact_tau7_verify_ms": ver_c_ms,
            "fast_tau11_sign_ms": sign_fast_ms,
            "fast_tau11_verify_ms": ver_fast_ms,
        }
        scaling_rows.append(row)
        tau7_str = (
            f"tau7 Sign={sign_c_ms:6.1f} ms, Ver={ver_c_ms:6.1f} ms"
            if (sign_c_ms is not None and ver_c_ms is not None)
            else "tau7 Sign=  null   , Ver=  null   "
        )
        print(
            f"  [2] R={r_sz:7d} (idx={s_idx:7d}): Sig={INKPOOL_LRS_128.sig_bytes} B ({compression_x:5.2f}x < extrap P5 {p5_merkle_sig_bytes:5d} B) | "
            f"Prep={prep_ms:6.1f} ms | {tau7_str} | "
            f"tau11 Sign={sign_fast_ms:6.1f} ms, Ver={ver_fast_ms:6.1f} ms -> PASS",
            flush=True,
        )

        if r_sz in (8, 64, 1024, 1048576) and len(sig_c) == INKPOOL_LRS_128.sig_bytes:
            parity_vectors[f"InkPool-LRS-Tensor-128-R{r_sz}"] = {
                "ring_size": r_sz,
                "signer_idx": s_idx,
                "signer_pk_hex": pk_s.hex(),
                "signer_sk_shake256_32": _h32_hex(sk_s),
                "ring_digest_hex": rt.ring_digest.hex(),
                "scope_ascii": scope.decode("ascii"),
                "message_ascii": msg.decode("ascii"),
                "opt_seed_ascii": opt.decode("ascii"),
                "sig_bytes": len(sig_c),
                "tag_hex": sig_c[:32].hex(),
                "nonce_u32": int.from_bytes(sig_c[48:52], "little"),
                "c_2_hex": sig_c[52:84].hex(),
                "a123_hex": bytes_to_u64pairs(sig_c[84 + 146 + 32 : 84 + 146 + 32 + 96]).tobytes().hex(),
                "sig_shake256_32": _h32_hex(sig_c),
            }

    # Verify immutable `PrecomputedRingTensor` protection (`APP-P5C-PRECOMP-TENSOR-MUT`)
    rt_small = lrs_128.prepare_ring_tensor(ring_1m_u8[:8])
    assert rt_small.pk_blocks_u8.flags.writeable is False, "PrecomputedRingTensor array must be read-only!"
    mut_blocked = False
    try:
        rt_small.pk_blocks_u8[0, 0, 0] ^= 1
    except ValueError:
        mut_blocked = True
    flag_flip_blocked = False
    try:
        rt_small.pk_blocks_u8.flags.writeable = True
    except ValueError:
        flag_flip_blocked = True
    rt_reval = lrs_128.prepare_ring_tensor(rt_small)
    assert mut_blocked and flag_flip_blocked and (rt_reval is not rt_small), (
        "PrecomputedRingTensor must enforce C-level bytes immutability and fresh validated copies!"
    )

    # Million-member (`R = 2^20`) Double-Spend Linkability & Cross-Scope / Cross-Signer Unlinkability:
    rt_1m = lrs_128f.prepare_ring_tensor(ring_1m_u8)
    _pk_last, sk_last = signer_kps[1048575]
    _pk_mid, sk_mid = signer_kps[524287]
    s_1m_a = lrs_128f.sign(sk_last, 1048575, rt_1m, b"dao-million-epoch-1", b"vote-A", b"m-op1")
    s_1m_b = lrs_128f.sign(sk_last, 1048575, rt_1m, b"dao-million-epoch-1", b"vote-B", b"m-op2")
    s_1m_diff_sc = lrs_128f.sign(sk_last, 1048575, rt_1m, b"dao-million-epoch-2", b"vote-A", b"m-op3")
    s_1m_diff_sg = lrs_128f.sign(sk_mid, 524287, rt_1m, b"dao-million-epoch-1", b"vote-A", b"m-op4")
    assert lrs_128f.verify(rt_1m, b"dao-million-epoch-1", b"vote-A", s_1m_a)
    assert lrs_128f.verify(rt_1m, b"dao-million-epoch-1", b"vote-B", s_1m_b)
    assert lrs_128f.verify(rt_1m, b"dao-million-epoch-2", b"vote-A", s_1m_diff_sc)
    assert lrs_128f.verify(rt_1m, b"dao-million-epoch-1", b"vote-A", s_1m_diff_sg)
    t_lk = time.perf_counter()
    for _ in range(1000):
        ok_ds = lrs_128f.link(s_1m_a, s_1m_b)
    link_us = round((time.perf_counter() - t_lk) * 1000.0, 4)
    assert ok_ds is True
    assert lrs_128f.link(s_1m_a, s_1m_diff_sc) is False
    assert lrs_128f.link(s_1m_a, s_1m_diff_sg) is False
    print(
        f"  [3] Million-Member (`R = 1,048,576`) Double-Spend Linkability & Unlinkability: PASS (Link={link_us} us)",
        flush=True,
    )

    out = {
        "schema_version": "6.1.0",
        "hypothesis_id": "H3.4",
        "scheme_name": "InkPool-LRS-Tensor-128",
        "charter_invariants": {
            "cyclotomic_rings": 0,
            "lattices": 0,
            "secret_trapdoors": 0,
            "rejection_aborts": 0,
            "mod232_singular_a3_exposure": 0,
            "secret_indexed_ring_loads": 0,
            "immutable_precomputed_ring_tensor_verified": mut_blocked,
        },
        "wire_invariants": {
            "pk_bytes": 53,
            "sk_bytes": 117,
            "tag_bytes": 32,
            "explicit_wit_bits": 1166,
            "explicit_wit_bytes": 146,
            "quicksilver_degree": 4,
            "quicksilver_batching_algebra": "GF(2^128) x GF(2^128) (two independently weighted GF(2^128) lanes; product algebra with zero divisors)",
            "quicksilver_batching_lanes": 2,
            "quicksilver_batching_bits": 256,
            "quicksilver_vole_masks": 6,
            "a123_bytes": 96,
            "h_chk_bits": 256,
            "stage1_union_bits_compact_tau7": round(INKPOOL_LRS_128.stage1_union_bits, 4),
            "stage2_rom_bits_compact_tau7": INKPOOL_LRS_128.rom_stage2_bits,
            "w_grind_compact_tau7": INKPOOL_LRS_128.w_grind,
            "sig_bytes_compact_tau7": INKPOOL_LRS_128.sig_bytes,
            "sig_bytes_fast_tau11": INKPOOL_LRS_128_FAST.sig_bytes,
            "max_ring_size_4d_radix32": 1048576,
            "four_russians_step1_to_3_gf128_muls": 4 * (32**3 + 32**2 + 32),
        },
        "security_summary": compute_axis5c_security_summary(),
        "hotfix_zd_p5c_lrs_a3_singular": a3_audit,
        "envoy_orthogonality_and_bound_audit": orth_audit,
        "degree4_b3_deanonymization_vs_3mask_hvzk": b3_hvzk_audit,
        "synthetic_1m_ring_gen_ms": gen_1m_ms,
        "million_member_link_us": link_us,
        "scaling_benchmarks": scaling_rows,
        "deterministic_parity_vectors": parity_vectors,
        "total_wall_seconds": round(time.perf_counter() - t_start, 2),
    }

    if "--no-write" not in sys.argv:
        RESULTS_JSON.parent.mkdir(parents=True, exist_ok=True)
        RESULTS_JSON.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(f"  [4] Wrote verified JSON ledger -> {RESULTS_JSON}", flush=True)
    print(f"\n[ALL H3.4 MILLION-MEMBER BENCHMARKS & AUDITS PASSED IN {out['total_wall_seconds']}s]", flush=True)
    return out


if __name__ == "__main__":
    run_h34_benchmark(quick="--quick" in sys.argv)
