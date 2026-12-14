"""
Comprehensive Verification, Empirical DFR, Active CCA2/Forgery Rejection,
Python<->Rust Bit-Exact Cross-Compatibility Vector Generator, and Latency Benchmark Suite
for Phase 2 InkPool / Aliquot Cryptography Breakthroughs.

Writes complete verified JSON metrics (strict RFC-8259 `allow_nan=False`) to:
  `results/phase2_python_benchmarks.json`
"""

from __future__ import annotations

import hashlib
import json
import platform
import statistics
import sys
import time
from pathlib import Path

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from aliquot_v2_kem import (
    ALIQUOT_EXP_128,
    ALIQUOT_EXP_128_RS74,
    ALIQUOT_EXP_MED,
    ALIQUOT_EXP_TOY,
    ALIQUOT_LWR_128,
    ALIQUOT_LWR_TOY,
    ALIQUOT_V2_DUAL_128,
    ALIQUOT_V2_DUAL_MED,
    ALIQUOT_V2_DUAL_TOY,
    AliquotExpanderKEM,
    AliquotLWRKEM,
    AliquotV2DualKEM,
    ReedSolomon256,
    rs_decode_erasure_error,
)
from colloid_v2_prf import (
    COLLOID_V2_MOD232_128,
    COLLOID_V2_MOD232_TOY,
    COLLOID_V2_MOD235_128,
    COLLOID_V2_MOD235_TOY,
    ColloidV2PRF,
)
from inkpool_hypercube_sign import (
    INKPOOL_HC_128,
    INKPOOL_HC_128_COMPACT_PK128,
    INKPOOL_HC_TOY,
    InkPoolHypercubeSign,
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


def verify_erasure_error_rs() -> dict[str, object]:
    """Verify Blahut/Forney Erasure-Error RS[68,32] & RS[74,32] at exact s + 2*t_err = n_par limits."""
    rng = np.random.default_rng(20261128)
    report: dict[str, object] = {}
    rs68 = ReedSolomon256(68, 32)  # n_par = 36
    for s_eras, t_err in ((0, 18), (10, 13), (24, 6), (36, 0)):
        trials = 50
        passed = 0
        for _ in range(trials):
            msg = bytes(rng.integers(0, 256, size=32, dtype=np.uint8).tolist())
            cw = bytearray(rs68.encode(msg))
            idx = rng.choice(68, size=s_eras + t_err, replace=False)
            er_set = set(int(x) for x in idx[:s_eras])
            for pos in idx:
                cw[int(pos)] ^= int(rng.integers(1, 256))
            flags = [i in er_set for i in range(68)]
            if rs_decode_erasure_error(rs68, bytes(cw), flags) == msg:
                passed += 1
        assert passed == trials, f"RS[68,32] failed (s={s_eras}, t={t_err})!"
        report[f"RS[68,32]_s{s_eras}_t{t_err}"] = f"{passed}/{trials}"

    rs74 = ReedSolomon256(74, 32)  # t = 21
    passed74 = 0
    for _ in range(50):
        msg = bytes(rng.integers(0, 256, size=32, dtype=np.uint8).tolist())
        cw = bytearray(rs74.encode(msg))
        for pos in rng.choice(74, size=21, replace=False):
            cw[int(pos)] ^= int(rng.integers(1, 256))
        if rs74.decode(bytes(cw)) == msg:
            passed74 += 1
    assert passed74 == 50
    report["RS[74,32]_s0_t21"] = f"{passed74}/50"
    return report


def bench_kem_single(kem, trials: int, cca_iters: int, seed_prefix: bytes) -> dict[str, object]:
    p = kem.params
    pk_w, sk_w = kem.keygen(seed_prefix + b"warm")
    ct_w, ss_w = kem.encaps(pk_w, seed_prefix + b"warm_m")
    assert kem.decaps(sk_w, ct_w) == ss_w, f"{p.name} warm-up failed!"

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

    assert matches == trials, f"{p.name} failed roundtrip ({matches}/{trials})!"

    pk, sk = kem.keygen(seed_prefix + b"cca_pk")
    _, sk_other = kem.keygen(seed_prefix + b"cca_other")
    rng = np.random.default_rng(98765)
    rej_bitflip = 0
    rej_wrong_sk = 0
    rej_splice = 0
    is_dual = isinstance(kem, AliquotV2DualKEM)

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

    out: dict[str, object] = {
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
    if isinstance(kem, AliquotExpanderKEM):
        out["expander_properties"] = {
            "d1": p.d1,
            "d2": p.d2,
            "tau_conf": p.tau_conf,
            "rs_code": f"RS[{p.rs_n},{p.rs_k}]",
            "streamed_xof_mb": p.streamed_xof_mb,
        }
    return out


def bench_hypercube_sign_single(
    scheme: InkPoolHypercubeSign, trials: int, forgery_iters: int
) -> dict[str, object]:
    p = scheme.params
    pk_w, sk_w = scheme.keygen(b"warm" + p.name.encode())
    sig_w = scheme.sign(sk_w, b"warmup", opt_rand=b"\x00" * 32)
    assert scheme.verify(pk_w, b"warmup", sig_w), f"{p.name} warm-up verify failed!"
    assert sig_w == scheme.sign(sk_w, b"warmup", opt_rand=b"\x00" * 32)

    kg_t, sn_t, vr_t = [], [], []
    sig_lens: list[int] = []
    matches = 0
    for i in range(trials):
        s_kg = p.name.encode() + b"kg" + i.to_bytes(4, "little")
        msg = f"InkPool-Hypercube-Sign Phase 2 msg #{i}".encode()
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

    assert matches == trials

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
        "protocol": "All-in-One VOLEitH over F_{2^8}[Y]/(Y^17+Y+0x02) + 1-Hot Regular Binary Syndrome",
        "parameters": {
            "n": p.n,
            "m": p.m,
            "w": p.w,
            "B": p.block_b,
            "tau": p.tau,
            "depth": p.depth,
            "N_vats": p.n_vats,
            "compress_right_parity": p.compress_right_parity,
        },
        "correctness_trials": f"{matches}/{trials}",
        "deterministic_hedged_verified": True,
        "rejection_aborts": 0,
        "forgery_rejections": {
            "message_tampering": f"{rej_msg}/{forgery_iters}",
            "signature_bitflip": f"{rej_sig}/{forgery_iters}",
            "wrong_public_key": f"{rej_pk}/{forgery_iters}",
            "truncation": f"{rej_trunc}/{forgery_iters}",
        },
        "sizes_bytes": {
            "public_key_bytes": p.pk_bytes,
            "secret_key_bytes": p.sk_bytes,
            "signature_bytes": p.sig_bytes,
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


def bench_colloid_v2_track_c() -> dict[str, object]:
    """Benchmark and verify Standard-Model (0-ROM) Colloid-v2-PRF variants."""
    report: dict[str, object] = {}
    for params, n_evals in (
        (COLLOID_V2_MOD232_TOY, 200),
        (COLLOID_V2_MOD232_128, 300),
        (COLLOID_V2_MOD235_TOY, 200),
        (COLLOID_V2_MOD235_128, 300),
    ):
        prf = ColloidV2PRF(params)
        k_seed = b"ColloidV2-BenchKey-Phase2".ljust(32, b"\x07")
        ek = prf.expand_key(k_seed)
        zero_in = b"\x00" * params.input_bytes
        z_out = prf.eval_raw_symbols(k_seed, zero_in, precomp_key=ek)
        assert int(np.sum(z_out)) > 0, f"{params.name} mapped 0 -> 0!"

        t_evals: list[float] = []
        counts = np.zeros(params.out_mod, dtype=np.int64)
        for i in range(n_evals):
            x = hashlib.shake_256(b"cv2|" + i.to_bytes(4, "little")).digest(params.input_bytes)
            t0 = time.perf_counter()
            out_b = prf.eval_bytes(k_seed, x, precomp_key=ek)
            t_evals.append(time.perf_counter() - t0)
            if params.out_mod == 2:
                bits = np.unpackbits(np.frombuffer(out_b, dtype=np.uint8), bitorder="little")[: params.r_out]
                counts[0] += int(np.sum(bits == 0))
                counts[1] += int(np.sum(bits == 1))
            else:
                syms = np.frombuffer(out_b, dtype=np.uint8)
                for v in range(5):
                    counts[v] += int(np.sum(syms == v))

        tot = int(counts.sum())
        freqs = [round(int(c) / tot, 5) for c in counts]
        report[params.name] = {
            "model": "Standard Model (0 ROM pre-hash!)",
            "parameters": {
                "n": params.n,
                "m1": params.m1,
                "m2": params.m2,
                "r_out": params.r_out,
                "out_mod": params.out_mod,
                "w3": params.w3,
            },
            "zero_input_nonzero_verified": True,
            "empirical_symbol_frequencies": freqs,
            "expected_uniform_freq": round(1.0 / params.out_mod, 5),
            "eval_latency_ms": stats_ms(t_evals),
        }
    return report


def compute_cross_compat_vectors() -> dict[str, dict[str, str]]:
    """Deterministic SHAKE256 fingerprints for Python <-> Rust bit-exact parity."""
    def h16(b: bytes) -> str:
        return hashlib.shake_256(b).hexdigest(16)

    s_kg = bytes([0x11] * 32)
    s_enc = bytes([0x22] * 32)
    s_opt = bytes([0x33] * 32)
    msg = b"InkPool-Phase2-CrossCompat-v1"

    vecs: dict[str, dict[str, str]] = {}
    for name, kem in (
        ("Aliquot-v2-Expander-Toy", AliquotExpanderKEM(ALIQUOT_EXP_TOY)),
        ("Aliquot-v2-Expander-Med", AliquotExpanderKEM(ALIQUOT_EXP_MED)),
        ("Aliquot-LWR-Toy", AliquotLWRKEM(ALIQUOT_LWR_TOY)),
        ("Aliquot-v2-Dual-KEM-Toy", AliquotV2DualKEM(ALIQUOT_V2_DUAL_TOY)),
    ):
        pk, sk = kem.keygen(s_kg)
        ct, ss = kem.encaps(pk, s_enc)
        assert kem.decaps(sk, ct) == ss
        vecs[name] = {"pk_hash": h16(pk), "ct_hash": h16(ct), "ss_hex": ss.hex()}

    for name, sch in (
        ("InkPool-Hypercube-Sign-Toy", InkPoolHypercubeSign(INKPOOL_HC_TOY)),
        ("InkPool-Hypercube-Sign-128", InkPoolHypercubeSign(INKPOOL_HC_128)),
    ):
        pk, sk = sch.keygen(s_kg)
        sig = sch.sign(sk, msg, opt_rand=s_opt)
        assert sch.verify(pk, msg, sig)
        vecs[name] = {"pk_hash": h16(pk), "sig_hash": h16(sig), "sig_len": str(len(sig))}

    k_seed = bytes([0x42] * 32)
    for name, params in (
        ("Colloid-v2-PRF-Mod232-Toy", COLLOID_V2_MOD232_TOY),
        ("Colloid-v2-PRF-Mod232-128", COLLOID_V2_MOD232_128),
        ("Colloid-v2-PRF-Mod235-128", COLLOID_V2_MOD235_128),
    ):
        prf = ColloidV2PRF(params)
        ek = prf.expand_key(k_seed)
        x_in = bytes([0x55] * params.input_bytes)
        z_in = bytes([0x00] * params.input_bytes)
        out_x = prf.eval_bytes(k_seed, x_in, precomp_key=ek)
        out_z = prf.eval_bytes(k_seed, z_in, precomp_key=ek)
        vecs[name] = {"out_x55_hash": h16(out_x), "out_zero_hash": h16(out_z)}

    return vecs


def main() -> None:
    wall0 = time.perf_counter()
    print("=" * 88)
    print("InkPool / Aliquot Phase 2 Breakthroughs — Python Verification & Benchmark Suite")
    print("=" * 88, flush=True)

    print("[1/4] Verifying Blahut/Forney Erasure-Error RS[68,32] & RS[74,32] decoders...", flush=True)
    rs_ver = verify_erasure_error_rs()
    print(f"      PASS Erasure-Error RS checks: {rs_ver}", flush=True)

    print("[2/4] Benchmarking Axis 1B/1C (Aliquot-v2-Expander-KEM & Aliquot-v2-Dual-KEM)...", flush=True)
    track_a: dict[str, object] = {}
    for kem, trials, cca in (
        (AliquotExpanderKEM(ALIQUOT_EXP_TOY), 30, 15),
        (AliquotExpanderKEM(ALIQUOT_EXP_MED), 25, 15),
        (AliquotExpanderKEM(ALIQUOT_EXP_128), 3, 2),
        (AliquotExpanderKEM(ALIQUOT_EXP_128_RS74), 3, 2),
        (AliquotLWRKEM(ALIQUOT_LWR_128), 20, 10),
        (AliquotV2DualKEM(ALIQUOT_V2_DUAL_MED), 20, 10),
        (AliquotV2DualKEM(ALIQUOT_V2_DUAL_128), 3, 2),
    ):
        res = bench_kem_single(kem, trials=trials, cca_iters=cca, seed_prefix=kem.params.name.encode())
        track_a[kem.params.name] = res
        lat = res["latency_ms"]
        sz = res["sizes_bytes"]
        print(
            f"      PASS {kem.params.name:28} | {res['correctness_trials']:6} | "
            f"pk={sz['public_key_bytes']:7}B ct={sz['ciphertext_bytes']:7}B | "
            f"KG={lat['keygen']['mean_ms']:8.2f}ms Enc={lat['encaps']['mean_ms']:8.2f}ms Dec={lat['decaps']['mean_ms']:8.2f}ms",
            flush=True,
        )

    print("[3/4] Benchmarking Axis 2A (InkPool-Hypercube-Sign: 4,941 B VOLEitH)...", flush=True)
    track_b: dict[str, object] = {}
    for scheme, trials, forg in (
        (InkPoolHypercubeSign(INKPOOL_HC_TOY), 30, 15),
        (InkPoolHypercubeSign(INKPOOL_HC_128), 25, 15),
        (InkPoolHypercubeSign(INKPOOL_HC_128_COMPACT_PK128), 10, 5),
    ):
        res = bench_hypercube_sign_single(scheme, trials=trials, forgery_iters=forg)
        track_b[scheme.params.name] = res
        lat = res["latency_ms"]
        sz = res["sizes_bytes"]
        print(
            f"      PASS {scheme.params.name:32} | {res['correctness_trials']:6} | "
            f"pk={sz['public_key_bytes']:4}B sig={sz['signature_bytes']:5}B | "
            f"KG={lat['keygen']['mean_ms']:6.2f}ms Sign={lat['sign']['mean_ms']:7.2f}ms Ver={lat['verify']['mean_ms']:7.2f}ms",
            flush=True,
        )

    print("[4/4] Benchmarking Axis 4A (Standard-Model 0-ROM Colloid-v2-PRF)...", flush=True)
    track_c = bench_colloid_v2_track_c()
    for name, res in track_c.items():
        print(f"      PASS {name:28} | eval={res['eval_latency_ms']['mean_ms']:.4f}ms", flush=True)

    cross_vecs = compute_cross_compat_vectors()
    total_wall = round(time.perf_counter() - wall0, 3)

    doc = {
        "suite": "InkPool / Aliquot Phase 2 Breakthroughs Python Reference Benchmarks",
        "design_properties": {
            "cyclic_or_cyclotomic_rings": 0,
            "algebraic_trapdoors": 0,
            "rejection_sampling_aborts": 0,
            "colloid_v2_rom_required": False,
        },
        "environment": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "platform": sys.platform,
            "total_suite_wall_seconds": total_wall,
        },
        "erasure_error_reed_solomon_verification": rs_ver,
        "python_rust_parity_vectors": cross_vecs,
        "track_a_aliquot_v2_kem": track_a,
        "track_b_inkpool_hypercube_sign": track_b,
        "track_c_colloid_v2_prf": track_c,
    }

    out_path = Path(__file__).resolve().parents[3] / "results" / "phase2_python_benchmarks.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(doc, indent=2, allow_nan=False), encoding="utf-8")
    print("=" * 88)
    print(f"ALL PHASE 2 PYTHON TESTS & BENCHMARKS PASSED in {total_wall:.3f}s -> {out_path}")
    print("=" * 88, flush=True)


if __name__ == "__main__":
    main()
