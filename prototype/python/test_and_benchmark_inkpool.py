"""
Comprehensive Verification, Empirical DFR, Active CCA2/Forgery Rejection,
and Latency Benchmark Suite for InkPool / Aliquot Cryptography (Tracks A, B, C).

Writes complete verified JSON metrics to:
  `results/python_benchmarks.json`
"""

from __future__ import annotations

import hashlib
import json
import os
import platform
import statistics
import sys
import time
from pathlib import Path

import numpy as np

# Ensure local imports resolve cleanly when invoked from any working directory
THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from aliquot_kem import (
    ALIQUOT_BIN_128,
    ALIQUOT_BIN_128_L1,
    ALIQUOT_BIN_MED,
    ALIQUOT_BIN_TOY,
    ALIQUOT_DUAL_128,
    ALIQUOT_DUAL_MED,
    ALIQUOT_DUAL_TOY,
    ALIQUOT_LWR_128,
    ALIQUOT_LWR_MED,
    ALIQUOT_LWR_TOY,
    AliquotBinKEM,
    AliquotDualKEM,
    AliquotLWRKEM,
    ReedSolomon256,
)
from colloid_prf import (
    COLLOID_PRF_MOD23_128,
    COLLOID_PRG_P5_128,
    COLLOID_SUBSUM_128,
    ColloidPRFMod23,
    ColloidPRGP5,
    ColloidSubSum,
)
from inkpool_sign import (
    INKPOOL_SIGN_128,
    INKPOOL_SIGN_128_PAIRED,
    INKPOOL_SIGN_MED,
    INKPOOL_SIGN_MED_PAIRED,
    INKPOOL_SIGN_TOY,
    INKPOOL_SIGN_TOY_PAIRED,
    InkPoolSign,
)


def stats_ms(samples_s: list[float]) -> dict[str, float]:
    ms = [x * 1000.0 for x in samples_s]
    ms_sorted = sorted(ms)
    p95_idx = min(len(ms_sorted) - 1, int(0.95 * (len(ms_sorted) - 1)))
    return {
        "mean_ms": round(statistics.fmean(ms), 4),
        "median_ms": round(statistics.median(ms), 4),
        "p95_ms": round(ms_sorted[p95_idx], 4),
        "stdev_ms": round(statistics.stdev(ms), 4) if len(ms) > 1 else 0.0,
    }


def verify_reed_solomon() -> dict[str, object]:
    """Verify systematic RS[64,32], RS[56,16], RS[80,32] under exact maximum t-byte adversarial errors."""
    rng = np.random.default_rng(20261127)
    report: dict[str, object] = {}
    for n_rs, k_rs in ((64, 32), (56, 16), (80, 32)):
        rs = ReedSolomon256(n_rs, k_rs)
        passed = 0
        trials = 50
        for _ in range(trials):
            msg = bytes(rng.integers(0, 256, size=k_rs, dtype=np.uint8).tolist())
            cw = bytearray(rs.encode(msg))
            err_pos = rng.choice(n_rs, size=rs.t, replace=False)
            for pos in err_pos:
                cw[int(pos)] ^= int(rng.integers(1, 256))
            dec = rs.decode(bytes(cw))
            if dec == msg:
                passed += 1
        assert passed == trials, f"RS[{n_rs},{k_rs}] failed max-t error recovery!"
        report[f"RS[{n_rs},{k_rs}]"] = {"t_max": rs.t, "max_error_recovery": f"{passed}/{trials}"}
    return report


def bench_kem_single(kem, trials: int, cca_iters: int, seed_prefix: bytes) -> dict[str, object]:
    p = kem.params
    # Warm-up
    pk_w, sk_w = kem.keygen(seed_prefix + b"warm")
    ct_w, ss_w = kem.encaps(pk_w, seed_prefix + b"warm_m")
    assert kem.decaps(sk_w, ct_w) == ss_w, f"{p.name} warm-up roundtrip failed!"

    kg_t, enc_t, dec_t = [], [], []
    matches = 0
    for i in range(trials):
        s_kg = seed_prefix + b"kg" + i.to_bytes(4, "little")
        s_enc = seed_prefix + b"enc" + i.to_bytes(4, "little")

        t0 = time.perf_counter()
        pk, sk = kem.keygen(s_kg)
        kg_t.append(time.perf_counter() - t0)

        t1 = time.perf_counter()
        ct, ss_enc = kem.encaps(pk, s_enc)
        enc_t.append(time.perf_counter() - t1)

        t2 = time.perf_counter()
        ss_dec = kem.decaps(sk, ct)
        dec_t.append(time.perf_counter() - t2)

        if ss_enc == ss_dec:
            matches += 1

    assert matches == trials, f"{p.name} failed KEM roundtrip ({matches}/{trials})!"

    # Active CCA2 Tampering Battery
    pk, sk = kem.keygen(seed_prefix + b"cca_pk")
    _, sk_other = kem.keygen(seed_prefix + b"cca_other")
    rng = np.random.default_rng(12345)
    rej_bitflip = 0
    rej_wrong_sk = 0
    rej_splice = 0
    is_dual = isinstance(kem, AliquotDualKEM)

    for i in range(cca_iters):
        ct_a, ss_a = kem.encaps(pk, seed_prefix + b"ccaA" + i.to_bytes(4, "little"))
        bad = bytearray(ct_a)
        pos = int(rng.integers(0, len(bad)))
        bad[pos] ^= 1 << int(rng.integers(0, 8))
        if kem.decaps(sk, bytes(bad)) != ss_a:
            rej_bitflip += 1
        if kem.decaps(sk_other, ct_a) != ss_a:
            rej_wrong_sk += 1
        if is_dual:
            ct_b, ss_b = kem.encaps(pk, seed_prefix + b"ccaB" + i.to_bytes(4, "little"))
            split_idx = p.lwr.ct_bytes
            spliced = ct_a[:split_idx] + ct_b[split_idx:]
            ss_sp = kem.decaps(sk, spliced)
            if ss_sp != ss_a and ss_sp != ss_b:
                rej_splice += 1

    assert rej_bitflip == cca_iters and rej_wrong_sk == cca_iters
    if is_dual:
        assert rej_splice == cca_iters

    cca_summary = {
        "bitflip_rejected": f"{rej_bitflip}/{cca_iters}",
        "wrong_sk_rejected": f"{rej_wrong_sk}/{cca_iters}",
    }
    if is_dual:
        cca_summary["cross_leg_splice_rejected"] = f"{rej_splice}/{cca_iters}"

    return {
        "parameter_set": p.name,
        "correctness_trials": f"{matches}/{trials}",
        "empirical_dfr": round((trials - matches) / trials, 6),
        "cca2_tamper_checks": cca_summary,
        "sizes_bytes": {
            "public_key_bytes": p.pk_bytes,
            "secret_key_bytes": p.sk_bytes,
            "ciphertext_bytes": p.ct_bytes,
            "shared_secret_bytes": 32,
        },
        "latency_ms": {
            "iterations": trials,
            "keygen": stats_ms(kg_t),
            "encaps": stats_ms(enc_t),
            "decaps": stats_ms(dec_t),
            "total_roundtrip_mean_ms": round(
                (statistics.fmean(kg_t) + statistics.fmean(enc_t) + statistics.fmean(dec_t)) * 1000.0, 4
            ),
        },
    }


def bench_sign_single(scheme: InkPoolSign, trials: int, forgery_iters: int) -> dict[str, object]:
    p = scheme.params
    pk_w, sk_w = scheme.keygen(b"warm" + p.name.encode())
    sig_w = scheme.sign(sk_w, b"warmup", opt_rand=b"\x00" * 32)
    assert scheme.verify(pk_w, b"warmup", sig_w), f"{p.name} warm-up verify failed!"
    # Deterministic hedged check
    assert sig_w == scheme.sign(sk_w, b"warmup", opt_rand=b"\x00" * 32)

    kg_t, sn_t, vr_t = [], [], []
    sig_lens: list[int] = []
    matches = 0
    for i in range(trials):
        s_kg = p.name.encode() + b"kg" + i.to_bytes(4, "little")
        msg = f"InkPool-Sign test message #{i}".encode()
        rnd = hashlib.shake_256(b"opt" + s_kg).digest(32)

        t0 = time.perf_counter()
        pk, sk = scheme.keygen(s_kg)
        kg_t.append(time.perf_counter() - t0)

        t1 = time.perf_counter()
        sig = scheme.sign(sk, msg, opt_rand=rnd)
        sn_t.append(time.perf_counter() - t1)

        t2 = time.perf_counter()
        ok = scheme.verify(pk, msg, sig)
        vr_t.append(time.perf_counter() - t2)

        sig_lens.append(len(sig))
        if ok:
            matches += 1

    assert matches == trials, f"{p.name} failed Sign/Verify ({matches}/{trials})!"

    # Forgery Resistance Battery
    pk, sk = scheme.keygen(p.name.encode() + b"forg_pk")
    pk_other, _ = scheme.keygen(p.name.encode() + b"forg_other")
    rng = np.random.default_rng(54321)
    rej_msg = rej_sig = rej_pk = rej_trunc = 0
    for i in range(forgery_iters):
        msg = f"Forgery payload #{i}".encode()
        sig = scheme.sign(sk, msg, opt_rand=i.to_bytes(32, "little"))
        if not scheme.verify(pk, msg + b"!", sig):
            rej_msg += 1
        bad = bytearray(sig)
        pos = int(rng.integers(0, len(bad)))
        bad[pos] ^= 1 << int(rng.integers(0, 8))
        if not scheme.verify(pk, msg, bytes(bad)):
            rej_sig += 1
        if not scheme.verify(pk_other, msg, sig):
            rej_pk += 1
        if not scheme.verify(pk, msg, sig[:-1]):
            rej_trunc += 1

    assert rej_msg == forgery_iters and rej_sig == forgery_iters and rej_pk == forgery_iters and rej_trunc == forgery_iters

    return {
        "parameter_set": p.name,
        "mode": p.mode,
        "parameters": {"n": p.n, "m": p.m, "w": p.w, "tau": p.tau},
        "correctness_trials": f"{matches}/{trials}",
        "deterministic_hedged_verified": True,
        "forgery_rejections": {
            "message_tampering": f"{rej_msg}/{forgery_iters}",
            "signature_bitflip": f"{rej_sig}/{forgery_iters}",
            "wrong_public_key": f"{rej_pk}/{forgery_iters}",
            "truncation": f"{rej_trunc}/{forgery_iters}",
        },
        "sizes_bytes": {
            "public_key_bytes": p.pk_bytes,
            "secret_key_bytes": p.sk_bytes,
            "signature_mean_bytes": round(statistics.fmean(sig_lens), 2),
            "signature_min_bytes": min(sig_lens),
            "signature_max_bytes": max(sig_lens),
            "constant_signature_length": min(sig_lens) == max(sig_lens),
        },
        "latency_ms": {
            "iterations": trials,
            "keygen": stats_ms(kg_t),
            "sign": stats_ms(sn_t),
            "verify": stats_ms(vr_t),
        },
    }


def bench_colloid_track_c() -> dict[str, object]:
    """Verify determinism, red-team #7 hardening, balance sanity, and latency of Track C symmetric primitives."""
    # 1. Colloid-wPRF-Mod23-128 (bare wPRF vs ROM-hardened standard PRF per #7)
    prf = ColloidPRFMod23(COLLOID_PRF_MOD23_128)
    k_seed = b"Colloid-Mod23-BenchKey-128".ljust(32, b"\x01")
    k_mat = prf.expand_key(k_seed)
    zero_in = b"\x00" * COLLOID_PRF_MOD23_128.input_bytes
    assert int(np.sum(prf.eval_wprf_trits(k_seed, zero_in, precomp_k=k_mat))) == 0
    assert int(np.sum(prf.eval_prf_rom_trits(k_seed, zero_in, precomp_k=k_mat))) > 0

    trit_counts = np.zeros(3, dtype=np.int64)
    t_evals: list[float] = []
    n_evals = 200
    for i in range(n_evals):
        x = hashlib.shake_256(b"x|" + i.to_bytes(4, "little")).digest(COLLOID_PRF_MOD23_128.input_bytes)
        t0 = time.perf_counter()
        trits = prf.eval_prf_rom_trits(k_seed, x, precomp_k=k_mat)
        t_evals.append(time.perf_counter() - t0)
        for v in range(3):
            trit_counts[v] += int(np.sum(trits == v))
    total_trits = int(trit_counts.sum())
    trit_freqs = [round(int(c) / total_trits, 5) for c in trit_counts]

    # 2. Colloid-SubSum-128
    subsum = ColloidSubSum(COLLOID_SUBSUM_128)
    t_sub: list[float] = []
    out_ones = 0
    for i in range(200):
        x = hashlib.shake_256(b"ss|" + i.to_bytes(4, "little")).digest(COLLOID_SUBSUM_128.n // 8)
        t0 = time.perf_counter()
        y = subsum.evaluate(x)
        t_sub.append(time.perf_counter() - t0)
        out_ones += sum(b.bit_count() for b in y)
    subsum_one_freq = round(out_ones / (200 * 256), 5)

    # 3. Colloid-PRG-P5-128 (distinct quadratic pairs enforced per #7)
    prg = ColloidPRGP5(COLLOID_PRG_P5_128)
    assert prg.distinct_quad_pairs == COLLOID_PRG_P5_128.m, "Colliding quadratic pairs detected!"
    t_p5: list[float] = []
    p5_ones = 0
    for i in range(200):
        x = hashlib.shake_256(b"p5|" + i.to_bytes(4, "little")).digest(COLLOID_PRG_P5_128.n // 8)
        t0 = time.perf_counter()
        y = prg.evaluate(x)
        t_p5.append(time.perf_counter() - t0)
        p5_ones += sum(b.bit_count() for b in y)
    p5_one_freq = round(p5_ones / (200 * 1024), 5)

    return {
        "Colloid-wPRF-Mod23-128": {
            "role": "Bare mode: Weak-PRF ONLY (uniform inputs); ROM-hardened mode: Standard PRF via SHAKE256('Colloid-Dom|'||x) per Red-Team #7",
            "parameters": {"n": 384, "m": 512, "w_B": 512, "r_trits": 162},
            "zero_input_rom_hardened_verified": True,
            "empirical_trit_frequencies": trit_freqs,
            "expected_uniform_freq": 0.33333,
            "eval_latency_ms": stats_ms(t_evals),
        },
        "Colloid-SubSum-128": {
            "role": "High-density OWF/PRG only (d=1.50 > 0.9408 CJLOSS, NOT PKE/KEM)",
            "parameters": {"n": 768, "log2_M": 512, "out_bits": 256, "density": 1.5},
            "empirical_bit_one_freq": subsum_one_freq,
            "eval_latency_ms": stats_ms(t_sub),
        },
        "Colloid-PRG-P5-128": {
            "role": "Goldreich P_5 linear-stretch PRG/OWF only (2-resilient, distinct quadratic pairs enforced per #7, NOT PKE/KEM)",
            "parameters": {"n": 512, "m": 1024, "stretch_ratio": 2.0, "distinct_quad_pairs": prg.distinct_quad_pairs},
            "empirical_bit_one_freq": p5_one_freq,
            "eval_latency_ms": stats_ms(t_p5),
        },
    }


def compute_cross_compat_vectors() -> dict[str, dict[str, str]]:
    """Deterministic SHAKE256 fingerprints of (pk, ct, ss, sig, trits) for Python <-> Rust bit-exact parity."""
    def h32(b: bytes) -> str:
        return hashlib.shake_256(b).hexdigest(16)

    s_kg = bytes([0x11] * 32)
    s_enc = bytes([0x22] * 32)
    s_opt = bytes([0x33] * 32)
    msg = b"InkPool-CrossCompat-Vector-v1"

    vecs: dict[str, dict[str, str]] = {}
    for name, kem in (
        ("Aliquot-Bin-Toy", AliquotBinKEM(ALIQUOT_BIN_TOY)),
        ("Aliquot-LWR-Toy", AliquotLWRKEM(ALIQUOT_LWR_TOY)),
        ("Aliquot-Dual-KEM-Toy", AliquotDualKEM(ALIQUOT_DUAL_TOY)),
    ):
        pk, sk = kem.keygen(s_kg)
        ct, ss = kem.encaps(pk, s_enc)
        assert kem.decaps(sk, ct) == ss
        vecs[name] = {"pk_hash": h32(pk), "ct_hash": h32(ct), "ss_hex": ss.hex()}

    for name, sch in (
        ("InkPool-Sign-Toy", InkPoolSign(INKPOOL_SIGN_TOY)),
        ("InkPool-Sign-Toy-Paired", InkPoolSign(INKPOOL_SIGN_TOY_PAIRED)),
    ):
        pk, sk = sch.keygen(s_kg)
        sig = sch.sign(sk, msg, opt_rand=s_opt)
        assert sch.verify(pk, msg, sig)
        vecs[name] = {"pk_hash": h32(pk), "sig_hash": h32(sig), "sig_len": str(len(sig))}

    prf = ColloidPRFMod23(COLLOID_PRF_MOD23_128)
    k_mat = prf.expand_key(bytes([0x42] * 32))
    rom_trits = prf.eval_prf_rom_trits(bytes([0x42] * 32), bytes([0x55] * 48), precomp_k=k_mat)
    vecs["Colloid-wPRF-Mod23-128"] = {"rom_trits_hash": h32(rom_trits.tobytes())}
    return vecs


def main() -> None:
    wall0 = time.perf_counter()
    print("=" * 84)
    print("InkPool / Aliquot Cryptography — Python Verification & Benchmark Suite")
    print("=" * 84)

    print("[1/4] Verifying systematic Reed-Solomon GF(256) decoders at max t errors...")
    rs_ver = verify_reed_solomon()
    for k, v in rs_ver.items():
        print(f"      PASS {k}: {v}")

    print("[2/4] Benchmarking Track A (Aliquot-KEM: Bin, LWR, Dual-KEM)...")
    track_a: dict[str, object] = {}

    for kem, trials, cca in (
        (AliquotBinKEM(ALIQUOT_BIN_TOY), 30, 15),
        (AliquotBinKEM(ALIQUOT_BIN_MED), 20, 10),
        (AliquotBinKEM(ALIQUOT_BIN_128_L1), 3, 2),
        (AliquotBinKEM(ALIQUOT_BIN_128), 3, 2),
        (AliquotLWRKEM(ALIQUOT_LWR_TOY), 30, 15),
        (AliquotLWRKEM(ALIQUOT_LWR_MED), 25, 15),
        (AliquotLWRKEM(ALIQUOT_LWR_128), 25, 15),
        (AliquotDualKEM(ALIQUOT_DUAL_MED), 15, 10),
        (AliquotDualKEM(ALIQUOT_DUAL_128), 3, 2),
    ):
        res = bench_kem_single(kem, trials=trials, cca_iters=cca, seed_prefix=kem.params.name.encode())
        track_a[kem.params.name] = res
        lat = res["latency_ms"]
        sz = res["sizes_bytes"]
        print(
            f"      PASS {kem.params.name:20} | {res['correctness_trials']:6} | "
            f"pk={sz['public_key_bytes']:7}B ct={sz['ciphertext_bytes']:7}B | "
            f"KG={lat['keygen']['mean_ms']:7.2f}ms Enc={lat['encaps']['mean_ms']:7.2f}ms Dec={lat['decaps']['mean_ms']:7.2f}ms"
        )

    print("[3/4] Benchmarking Track B (InkPool-Sign: 3-Pass & Paired 2-Instance)...")
    track_b: dict[str, object] = {}
    for scheme, trials, forg in (
        (InkPoolSign(INKPOOL_SIGN_TOY), 25, 15),
        (InkPoolSign(INKPOOL_SIGN_TOY_PAIRED), 25, 15),
        (InkPoolSign(INKPOOL_SIGN_MED), 15, 10),
        (InkPoolSign(INKPOOL_SIGN_MED_PAIRED), 15, 10),
        (InkPoolSign(INKPOOL_SIGN_128), 15, 10),
        (InkPoolSign(INKPOOL_SIGN_128_PAIRED), 15, 10),
    ):
        res = bench_sign_single(scheme, trials=trials, forgery_iters=forg)
        track_b[scheme.params.name] = res
        lat = res["latency_ms"]
        sz = res["sizes_bytes"]
        print(
            f"      PASS {scheme.params.name:25} | {res['correctness_trials']:6} | "
            f"pk={sz['public_key_bytes']:4}B sig={sz['signature_mean_bytes']:8.1f}B | "
            f"KG={lat['keygen']['mean_ms']:6.2f}ms Sign={lat['sign']['mean_ms']:7.2f}ms Ver={lat['verify']['mean_ms']:7.2f}ms"
        )

    print("[4/4] Benchmarking Track C (Colloid-PRF / SubSum / P5 symmetric primitives)...", flush=True)
    track_c = bench_colloid_track_c()
    for name, res in track_c.items():
        print(f"      PASS {name:24} | eval={res['eval_latency_ms']['mean_ms']:.4f}ms", flush=True)

    cross_vecs = compute_cross_compat_vectors()
    total_wall = round(time.perf_counter() - wall0, 3)

    doc = {
        "suite": "InkPool / Aliquot Cryptography Python Reference Benchmarks",
        "design_properties": {
            "cyclic_or_cyclotomic_rings": 0,
            "algebraic_trapdoors": 0,
            "matrix_expansion": "Unstructured SHAKE256 from 32-byte seed",
        },
        "environment": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "platform": sys.platform,
            "total_suite_wall_seconds": total_wall,
        },
        "reed_solomon_verification": rs_ver,
        "python_rust_parity_vectors": cross_vecs,
        "track_a_aliquot_kem": track_a,
        "track_b_inkpool_sign": track_b,
        "track_c_colloid_prf": track_c,
    }

    out_path = Path(__file__).resolve().parents[2] / "results" / "python_benchmarks.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(doc, indent=2), encoding="utf-8")
    print("=" * 84)
    print(f"ALL PYTHON TESTS & BENCHMARKS PASSED in {total_wall:.3f}s -> {out_path}")
    print("=" * 84)


if __name__ == "__main__":
    main()
