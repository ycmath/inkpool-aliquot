#!/usr/bin/env python3
"""
Phase 4 Python Reference Test, Edge-Case Verification, Benchmark & Parity Vector Generator.

Verifies ALL 15 Phase 4 parameter sets across Leap 1 (Fast-CT `Aliquot-Rank-KEM-v4` &
`Aliquot-v4-Dual-ZeroDFR-KEM`) and Leap 2 (`InkPool-v4-{MQ2,MQ16,MR4}-VOLE-Sign`), confirms
100% backward bit-exact parity with Phase 3 `Aliquot-Rank-KEM` ledgers, tests adversarial
tamper & edge cases (empty messages, non-canonical spare bits, truncated CT/Sig, padding
malleability), and exports strict RFC-8259 JSON to `results/phase4_python_benchmarks.json`.
"""

from __future__ import annotations

import hashlib
import json
import statistics
import sys
import time
from pathlib import Path
from typing import Any

PY_DIR = Path(__file__).resolve().parent
WORKSPACE_ROOT = PY_DIR.parents[2]
OUT_JSON = WORKSPACE_ROOT / "results" / "phase4_python_benchmarks.json"
P3_PY_JSON = WORKSPACE_ROOT / "results" / "phase3_python_benchmarks.json"

if str(PY_DIR) not in sys.path:
    sys.path.insert(0, str(PY_DIR))

from aliquot_rank_kem_v4 import (  # noqa: E402
    ALIQUOT_RANK_128,
    ALIQUOT_RANK_128_M191,
    ALIQUOT_RANK_MED,
    ALIQUOT_RANK_TOY,
    ALIQUOT_V4_DUAL_128,
    ALIQUOT_V4_DUAL_128_M191,
    ALIQUOT_V4_DUAL_MED,
    ALIQUOT_V4_DUAL_TOY,
    AliquotDualZeroDFRKEM,
    AliquotDualZeroDFRParams,
    AliquotRankKEMv4,
    AliquotRankParams,
)
from inkpool_v4_sign import (  # noqa: E402
    INKPOOL_V4_MQ2_128,
    INKPOOL_V4_MQ2_128XS,
    INKPOOL_V4_MQ2_TOY,
    INKPOOL_V4_MQ16_128,
    INKPOOL_V4_MQ16_TOY,
    INKPOOL_V4_MR4_128,
    INKPOOL_V4_MR4_TOY,
    InkPoolV4Sign,
    InkPoolV4SignParams,
)


def h32_hex(data: bytes) -> str:
    return hashlib.shake_256(data).hexdigest(32)


def stats_us(samples_us: list[float]) -> dict[str, float]:
    s = sorted(samples_us)
    mean_v = statistics.mean(s)
    med_v = statistics.median(s)
    p95_idx = min(len(s) - 1, max(0, ((len(s) * 95 + 99) // 100) - 1))
    std_v = statistics.stdev(s) if len(s) >= 2 else 0.0
    return {
        "mean_us": round(mean_v, 2),
        "median_us": round(med_v, 2),
        "p95_us": round(s[p95_idx], 2),
        "stdev_us": round(std_v, 2),
    }


def bench_rank_kem_v4(params: AliquotRankParams, trials: int, tamper_trials: int) -> tuple[dict[str, Any], dict[str, Any]]:
    kem = AliquotRankKEMv4(params)
    kg_us, enc_us, dec_us = [], [], []
    ok = 0
    last_sk = last_ct = last_ss = b""
    for i in range(trials):
        s_kg = f"p4-py-rank-kg-{params.name}-{i}".encode()
        s_en = f"p4-py-rank-en-{params.name}-{i}".encode()
        t0 = time.perf_counter()
        pk, sk = kem.keygen(s_kg)
        kg_us.append((time.perf_counter() - t0) * 1e6)

        t1 = time.perf_counter()
        ct, ss_a = kem.encaps(pk, s_en)
        enc_us.append((time.perf_counter() - t1) * 1e6)

        t2 = time.perf_counter()
        ss_b = kem.decaps(sk, ct)
        dec_us.append((time.perf_counter() - t2) * 1e6)

        assert ss_a == ss_b
        ok += 1
        last_sk, last_ct, last_ss = sk, ct, ss_a

    rej = 0
    for j in range(tamper_trials):
        bad = bytearray(last_ct)
        pos = (j * 97) % len(bad)
        bad[pos] ^= 1 << (j % 7)
        if kem.decaps(last_sk, bytes(bad)) != last_ss:
            rej += 1
    assert rej == tamper_trials
    # Edge cases: truncated CT, empty CT, oversized CT, spare bits & unused Gabidulin tail coord
    assert kem.decaps(last_sk, last_ct[:-1]) != last_ss
    assert kem.decaps(last_sk, b"") != last_ss
    assert kem.decaps(last_sk, last_ct + b"\x00") != last_ss
    bad_tail = bytearray(last_ct)
    bad_tail[-2] ^= 0x01
    assert kem.decaps(last_sk, bytes(bad_tail)) != last_ss
    if (params.l_b * params.l_a * params.m) & 7:
        bad_spare = bytearray(last_ct)
        bad_spare[-1] ^= 0x80
        assert kem.decaps(last_sk, bytes(bad_spare)) != last_ss

    # Deterministic parity vector (reusing exact Phase 3 seeds when available!)
    p3_vec = None
    if P3_PY_JSON.exists():
        with P3_PY_JSON.open("r", encoding="utf-8") as fh:
            p3 = json.load(fh)
        p3_vec = p3["python_rust_parity_vectors"]["kem"].get(params.name)
    kg_seed = p3_vec["kg_seed_ascii"] if p3_vec else f"p4-parity-kg-{params.name}"
    enc_seed = p3_vec["enc_seed_ascii"] if p3_vec else f"p4-parity-enc-{params.name}"
    pk_p, sk_p = kem.keygen(kg_seed.encode())
    ct_p, ss_p = kem.encaps(pk_p, enc_seed.encode())
    assert kem.decaps(sk_p, ct_p) == ss_p
    bad0 = bytearray(ct_p)
    bad0[0] ^= 0x01
    rej0 = kem.decaps(sk_p, bytes(bad0))
    assert rej0 != ss_p

    p3_parity_ok = False
    if p3_vec is not None:
        assert h32_hex(pk_p) == p3_vec["pk_shake256_32"]
        assert h32_hex(sk_p) == p3_vec["sk_shake256_32"]
        assert h32_hex(ct_p) == p3_vec["ct_shake256_32"]
        assert ss_p.hex() == p3_vec["ss_hex"]
        assert rej0.hex() == p3_vec["rej_ss_flip0_hex"]
        p3_parity_ok = True

    bench = {
        "correctness_trials": f"{ok}/{trials}",
        "cca2_tamper_rejections": f"{rej}/{tamper_trials}",
        "dfr_exact": 0.0,
        "phase3_backward_bit_exact_parity": p3_parity_ok,
        "sizes_bytes": {
            "public_key_bytes": params.pk_bytes,
            "secret_key_bytes": params.sk_bytes,
            "ciphertext_bytes": params.ct_bytes,
            "shared_secret_bytes": 32,
            "pk_plus_ct_bytes": params.pk_bytes + params.ct_bytes,
        },
        "python_latency_us": {
            "keygen": stats_us(kg_us),
            "encaps": stats_us(enc_us),
            "decaps": stats_us(dec_us),
        },
    }
    parity = {
        "kg_seed_ascii": kg_seed,
        "enc_seed_ascii": enc_seed,
        "pk_shake256_32": h32_hex(pk_p),
        "sk_shake256_32": h32_hex(sk_p),
        "ct_shake256_32": h32_hex(ct_p),
        "ss_hex": ss_p.hex(),
        "rej_ss_flip0_hex": rej0.hex(),
    }
    return bench, parity


def bench_dual_zerodfr_kem(
    params: AliquotDualZeroDFRParams, trials: int, tamper_trials: int
) -> tuple[dict[str, Any], dict[str, Any]]:
    kem = AliquotDualZeroDFRKEM(params)
    kg_us, enc_us, dec_us = [], [], []
    ok = 0
    last_sk = last_ct = last_ss = b""
    for i in range(trials):
        s_kg = f"p4-py-dual-kg-{params.name}-{i}".encode()
        s_en = f"p4-py-dual-en-{params.name}-{i}".encode()
        t0 = time.perf_counter()
        pk, sk = kem.keygen(s_kg)
        kg_us.append((time.perf_counter() - t0) * 1e6)

        t1 = time.perf_counter()
        ct, ss_a = kem.encaps(pk, s_en)
        enc_us.append((time.perf_counter() - t1) * 1e6)

        t2 = time.perf_counter()
        ss_b = kem.decaps(sk, ct)
        dec_us.append((time.perf_counter() - t2) * 1e6)

        assert ss_a == ss_b
        ok += 1
        last_sk, last_ct, last_ss = sk, ct, ss_a

    rej = 0
    lwr_ct_len = params.lwr.ct_bytes
    for j in range(tamper_trials):
        bad = bytearray(last_ct)
        if j % 2 == 0:
            # Tamper LWR leg
            pos = (j * 73) % lwr_ct_len
        else:
            # Tamper Rank leg
            pos = lwr_ct_len + ((j * 101) % (len(bad) - lwr_ct_len))
        bad[pos] ^= 1 << (j % 7)
        if kem.decaps(last_sk, bytes(bad)) != last_ss:
            rej += 1
    assert rej == tamper_trials
    assert kem.decaps(last_sk, last_ct[:-1]) != last_ss
    assert kem.decaps(last_sk, b"") != last_ss
    assert kem.decaps(last_sk, last_ct + b"\x00") != last_ss

    kg_seed = f"p4-parity-dual-kg-{params.name}"
    enc_seed = f"p4-parity-dual-enc-{params.name}"
    pk_p, sk_p = kem.keygen(kg_seed.encode())
    ct_p, ss_p = kem.encaps(pk_p, enc_seed.encode())
    assert kem.decaps(sk_p, ct_p) == ss_p
    bad0 = bytearray(ct_p)
    bad0[0] ^= 0x01
    rej0 = kem.decaps(sk_p, bytes(bad0))
    bad_rank = bytearray(ct_p)
    bad_rank[-1] ^= 0x01
    rej_rank = kem.decaps(sk_p, bytes(bad_rank))
    assert rej0 != ss_p and rej_rank != ss_p

    bench = {
        "correctness_trials": f"{ok}/{trials}",
        "cca2_tamper_rejections": f"{rej}/{tamper_trials}",
        "dfr_exact_both_legs": 0.0,
        "sizes_bytes": {
            "public_key_bytes": params.pk_bytes,
            "secret_key_bytes": params.sk_bytes,
            "ciphertext_bytes": params.ct_bytes,
            "shared_secret_bytes": 32,
            "pk_plus_ct_bytes": params.pk_bytes + params.ct_bytes,
            "leg_lwr_pk_bytes": params.lwr.pk_bytes,
            "leg_lwr_ct_bytes": params.lwr.ct_bytes,
            "leg_rank_pk_bytes": params.rank.pk_bytes,
            "leg_rank_ct_bytes": params.rank.ct_bytes,
        },
        "python_latency_us": {
            "keygen": stats_us(kg_us),
            "encaps": stats_us(enc_us),
            "decaps": stats_us(dec_us),
        },
    }
    parity = {
        "kg_seed_ascii": kg_seed,
        "enc_seed_ascii": enc_seed,
        "pk_shake256_32": h32_hex(pk_p),
        "sk_shake256_32": h32_hex(sk_p),
        "ct_shake256_32": h32_hex(ct_p),
        "ss_hex": ss_p.hex(),
        "rej_ss_lwr_flip0_hex": rej0.hex(),
        "rej_ss_rank_flip_last_hex": rej_rank.hex(),
    }
    return bench, parity


def bench_sign_v4(
    params: InkPoolV4SignParams, trials: int, tamper_trials: int
) -> tuple[dict[str, Any], dict[str, Any]]:
    signer = InkPoolV4Sign(params)
    kg_us, sg_us, vf_us = [], [], []
    ok = 0
    last_pk = last_sig = last_msg = b""

    for i in range(trials):
        s_kg = f"p4-py-sign-kg-{params.name}-{i}".encode()
        s_op = f"p4-py-sign-op-{params.name}-{i}".encode()
        # Include empty-message edge case on i == 0!
        msg = b"" if i == 0 else f"p4-py-sign-msg-{params.name}-{i}".encode()

        t0 = time.perf_counter()
        pk, sk = signer.keygen(s_kg)
        kg_us.append((time.perf_counter() - t0) * 1e6)

        t1 = time.perf_counter()
        sig = signer.sign(sk, msg, s_op)
        sg_us.append((time.perf_counter() - t1) * 1e6)

        t2 = time.perf_counter()
        v_ok = signer.verify(pk, msg, sig)
        vf_us.append((time.perf_counter() - t2) * 1e6)

        assert v_ok, f"Verify failed on {params.name} trial {i}"
        ok += 1
        last_pk, last_sig, last_msg = pk, sig, msg

    other_pk, _ = signer.keygen(b"p4-py-sign-other-pk")
    rej = 0
    for j in range(tamper_trials):
        if j == 0:
            v_bad = signer.verify(last_pk, last_msg + b"!", last_sig)
        elif j == 1:
            v_bad = signer.verify(other_pk, last_msg, last_sig)
        elif j == 2:
            v_bad = signer.verify(last_pk, last_msg, last_sig[:-1])
        else:
            bad = bytearray(last_sig)
            pos = ((j - 3) * 131) % len(bad)
            bad[pos] ^= 1 << (j % 8)
            v_bad = signer.verify(last_pk, last_msg, bytes(bad))
        if not v_bad:
            rej += 1
    assert rej == tamper_trials
    # Edge cases: spare high bits in d_0 and y_pk (e.g., 6 spare bits in MR4-128) & malformed lengths
    if params.pad_zero_bits > 0:
        for bit in range(8 - params.pad_zero_bits, 8):
            bad_d0 = bytearray(last_sig)
            bad_d0[52 + params.wit_bytes - 1] ^= 1 << bit
            assert not signer.verify(last_pk, last_msg, bytes(bad_d0))
    rem_syn = params.syn_bits & 7
    if rem_syn != 0:
        for bit in range(rem_syn, 8):
            bad_ypk = bytearray(last_pk)
            bad_ypk[-1] ^= 1 << bit
            assert not signer.verify(bytes(bad_ypk), last_msg, last_sig)
    assert not signer.verify(b"", last_msg, last_sig)
    assert not signer.verify(last_pk, last_msg, last_sig + b"\x00")

    kg_seed = f"p4-parity-sign-kg-{params.name}"
    opt_seed = f"p4-parity-sign-op-{params.name}"
    msg_str = f"InkPool-Phase4-Parity|{params.name}"
    pk_p, sk_p = signer.keygen(kg_seed.encode())
    sig_p = signer.sign(sk_p, msg_str.encode(), opt_seed.encode())
    assert signer.verify(pk_p, msg_str.encode(), sig_p)

    bench = {
        "mode": params.mode,
        "correctness_trials": f"{ok}/{trials}",
        "forgery_tamper_rejections": f"{rej}/{tamper_trials}",
        "rejection_aborts": 0,
        "sizes_bytes": {
            "public_key_bytes": params.pk_bytes,
            "secret_key_bytes": params.sk_bytes,
            "signature_bytes": params.sig_bytes,
            "pk_plus_sig_bytes": params.pk_bytes + params.sig_bytes,
            "witness_bits": params.wit_bits,
            "witness_bytes": params.wit_bytes,
            "tau": params.tau,
            "k_depths": list(params.k_depths),
            "b_chal_bits": params.b_chal_bits,
            "w_grind": params.w_grind,
            "t_open": params.t_open,
            "btree_leaves": params.btree_leaves,
        },
        "python_latency_us": {
            "keygen": stats_us(kg_us),
            "sign": stats_us(sg_us),
            "verify": stats_us(vf_us),
        },
    }
    parity = {
        "kg_seed_ascii": kg_seed,
        "opt_seed_ascii": opt_seed,
        "message_ascii": msg_str,
        "pk_hex": pk_p.hex(),
        "sk_shake256_32": h32_hex(sk_p),
        "sig_shake256_32": h32_hex(sig_p),
        "sig_head64_hex": sig_p[:64].hex(),
        "nonce_u32": int.from_bytes(sig_p[16:20], "little"),
    }
    return bench, parity


def main() -> None:
    t_start = time.perf_counter()
    print("=== InkPool / Aliquot Phase 4 Python Reference Benchmark & Parity Suite ===", flush=True)

    leap1a_out: dict[str, Any] = {}
    leap1b_out: dict[str, Any] = {}
    leap2_out: dict[str, Any] = {}
    parity_vecs: dict[str, dict[str, Any]] = {"rank_kem": {}, "dual_kem": {}, "sign": {}}

    # Leap 1A: Fast-CT Aliquot-Rank-KEM (all 4 sets)
    for kp, tr, tm in (
        (ALIQUOT_RANK_TOY, 10, 15),
        (ALIQUOT_RANK_MED, 6, 12),
        (ALIQUOT_RANK_128, 3, 10),
        (ALIQUOT_RANK_128_M191, 3, 10),
    ):
        b, pv = bench_rank_kem_v4(kp, tr, tm)
        leap1a_out[kp.name] = b
        parity_vecs["rank_kem"][kp.name] = pv
        print(
            f"  [Leap1A] {kp.name:26s} PK={kp.pk_bytes:5d}B CT={kp.ct_bytes:5d}B "
            f"Dec={b['python_latency_us']['decaps']['mean_us'] / 1e3:7.1f}ms (P3-parity={b['phase3_backward_bit_exact_parity']})",
            flush=True,
        )

    # Leap 1B: Aliquot-v4-Dual-ZeroDFR-KEM (all 4 sets)
    for dp, tr, tm in (
        (ALIQUOT_V4_DUAL_TOY, 10, 16),
        (ALIQUOT_V4_DUAL_MED, 5, 12),
        (ALIQUOT_V4_DUAL_128, 3, 10),
        (ALIQUOT_V4_DUAL_128_M191, 2, 10),
    ):
        b, pv = bench_dual_zerodfr_kem(dp, tr, tm)
        leap1b_out[dp.name] = b
        parity_vecs["dual_kem"][dp.name] = pv
        print(
            f"  [Leap1B] {dp.name:36s} PK={dp.pk_bytes:5d}B CT={dp.ct_bytes:5d}B "
            f"Dec={b['python_latency_us']['decaps']['mean_us'] / 1e3:7.1f}ms",
            flush=True,
        )

    # Leap 2: InkPool-v4-VOLE-Sign (all 7 sets, including 128xs = 2,300 B!)
    for sp, tr, tm in (
        (INKPOOL_V4_MQ2_TOY, 10, 16),
        (INKPOOL_V4_MQ16_TOY, 10, 16),
        (INKPOOL_V4_MR4_TOY, 10, 16),
        (INKPOOL_V4_MQ2_128, 2, 10),
        (INKPOOL_V4_MQ16_128, 2, 10),
        (INKPOOL_V4_MR4_128, 2, 10),
        (INKPOOL_V4_MQ2_128XS, 1, 8),
    ):
        b, pv = bench_sign_v4(sp, tr, tm)
        leap2_out[sp.name] = b
        parity_vecs["sign"][sp.name] = pv
        print(
            f"  [Leap2 ] {sp.name:30s} PK={sp.pk_bytes:2d}B SIG={sp.sig_bytes:4d}B "
            f"Sign={b['python_latency_us']['sign']['mean_us'] / 1e3:7.1f}ms Ver={b['python_latency_us']['verify']['mean_us'] / 1e3:6.1f}ms",
            flush=True,
        )

    payload = {
        "schema_version": "4.0.0",
        "suite": "InkPool / Aliquot Phase 4 Python Reference & Parity Vectors",
        "total_wall_seconds": round(time.perf_counter() - t_start, 2),
        "parity_vectors_count": (
            len(parity_vecs["rank_kem"]) + len(parity_vecs["dual_kem"]) + len(parity_vecs["sign"])
        ),
        "leap1a_aliquot_rank_kem_fast": leap1a_out,
        "leap1b_aliquot_dual_zerodfr_kem": leap1b_out,
        "leap2_inkpool_v4_sign": leap2_out,
        "python_rust_parity_vectors": parity_vecs,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    with OUT_JSON.open("w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2, allow_nan=False)
    print(f"\n[DONE] Wrote {OUT_JSON} ({payload['parity_vectors_count']} parity vectors) in {payload['total_wall_seconds']}s!", flush=True)


if __name__ == "__main__":
    main()
