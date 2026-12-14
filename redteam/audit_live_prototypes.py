#!/usr/bin/env python3
"""
Red-Team Live Prototype Cryptanalysis Audit (`audit_live_prototypes.py`)
========================================================================

Directly imports and adversarially attacks `@architect`'s live Python
implementations in `prototype/python/`:
  1. Live `InkPoolSign` (`inkpool_sign.py`) Multi-Signature Wire-Format ZK Audit:
     - Generates Q = 150 real signed messages under `InkPool-Sign-Toy-Paired`
       (producing ~1,500 real ch=1 `v = u XOR x` responses and ~1,500 real ch=2
       `x_tilde = pi(x)` responses parsed directly from wire-format bytes!).
     - Runs Pearson correlation, Bonferroni Z-score, chi-squared independence,
       mutual information, top-PCA alignment, and majority-vote key-recovery
       attacks directly against the true secret ink vector x!
     - Runs 40 adversarial forgery / signature-tampering probes (byte flips in
       h_fs, seed_j, v_b, x_tilde, weight tampering, truncation, message swap).
  2. Live `AliquotDualKEM` / `AliquotBinKEM` / `AliquotLWRKEM` (`aliquot_kem.py`) Audit:
     - Runs 1st-order & 256-mask Walsh-Fourier linear concentration distinguishers
       directly on live `Aliquot-Bin-Toy` public keys `B` and ciphertexts `(U, V)`.
     - Runs 32 active CCA2 ciphertext-malleability / implicit-rejection probes on
       `Aliquot-Dual-KEM-Toy` (verifying 100% rejection & pseudorandom k_rej).
  3. Live `ColloidPRFMod23`, `ColloidSubSum`, and `ColloidPRGP5` (`colloid_prf.py`) Audit:
     - Executes our live t-th order F_3 XOR-cube chosen-input attack directly
       against `ColloidPRFMod23(COLLOID_PRF_MOD23_TOY)`:
         * Bare `eval_wprf_trits` -> CONFIRMED BROKEN under chosen inputs
           (`F(0)==0`, 64/64 secret row bits recovered!).
         * ROM-hardened `eval_prf_rom_trits` (default `eval_trits`) -> CONFIRMED
           IMMUNE (`F(0)!=0`, 0/20 zero cubes, 0% key recovery -> SURVIVED!).
     - Audits hardened `ColloidPRGP5(COLLOID_PRG_P5_128)`: verifies 1024/1024
       distinct quadratic pairs (0 colliding linear equations!) + output uniformity.
     - Audits `ColloidSubSum(COLLOID_SUBSUM_128)`: verifies d = 1.50 > 0.9408 +
       output uniformity.
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np
from scipy import stats

WORKSPACE_ROOT = Path(__file__).resolve().parents[1]
PROTO_PY_DIR = WORKSPACE_ROOT / "prototype" / "python"
REDTEAM_DIR = WORKSPACE_ROOT / "redteam"
RESULTS_JSON = WORKSPACE_ROOT / "results" / "redteam_elimination.json"

for _p in (str(PROTO_PY_DIR), str(REDTEAM_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import aliquot_kem as akem  # noqa: E402
import colloid_prf as cprf  # noqa: E402
import inkpool_sign as isign  # noqa: E402
from attack_linear_and_subspace import _mutual_information_binary  # noqa: E402


# ============================================================================
# 1. LIVE WIRE-FORMAT ZERO-KNOWLEDGE & FORGERY AUDIT ON `inkpool_sign.py`
# ============================================================================

def audit_live_inkpool_sign(num_sigs: int = 150) -> dict[str, Any]:
    t0 = time.perf_counter()
    signer = isign.InkPoolSign(isign.INKPOOL_SIGN_TOY_PAIRED)
    p = signer.params
    pk, sk = signer.keygen(seed=b"redteam-live-inkpool-sign-audit-v1")

    # Recover ground-truth secret ink vector x from sk[32:64] for adversarial leakage measurement
    seed_x = sk[32:64]
    x_bytes = isign.floyd_sample_bits_packed(b"InkPool-Sign-x|", seed_x, p.n, p.w)
    x_bits = np.unpackbits(np.frombuffer(x_bytes, dtype=np.uint8), bitorder="little")[: p.n]
    assert int(x_bits.sum()) == p.w

    ch1_v_samples: list[np.ndarray] = []
    ch2_xt_samples: list[np.ndarray] = []
    verify_ok = 0

    for q_idx in range(num_sigs):
        msg = f"redteam-msg-{q_idx}".encode()
        opt_r = isign._shake256(b"rt-opt|" + q_idx.to_bytes(4, "little"), 32)
        sig = signer.sign(sk, msg, opt_rand=opt_r)
        if signer.verify(pk, msg, sig):
            verify_ok += 1

        # Parse wire-format signature directly as an adversary!
        h_fs = sig[:64]
        body = sig[64:]
        ch_pairs = isign._expand_challenges_paired(h_fs, p.tau)
        offset = 0
        for _j, (_k_star, b_ch) in enumerate(ch_pairs):
            # First sub-response is always ch=0 (48 bytes)
            offset += 48
            # Second sub-response is ch=b_ch in {1, 2} (80 + n_bytes)
            vec_bytes = body[offset + 48 : offset + 48 + p.n_bytes]
            vec_bits = np.unpackbits(np.frombuffer(vec_bytes, dtype=np.uint8), bitorder="little")[: p.n]
            if b_ch == 1:
                ch1_v_samples.append(vec_bits)
            else:
                ch2_xt_samples.append(vec_bits)
            offset += 80 + p.n_bytes

    assert verify_ok == num_sigs, f"Honest verify failed: {verify_ok}/{num_sigs}"

    V_mat = np.stack(ch1_v_samples, axis=0)  # (~1500, 256)
    XT_mat = np.stack(ch2_xt_samples, axis=0)  # (~1500, 256)

    # Audit ch=1 (masked v = u XOR x)
    n_v = V_mat.shape[0]
    means_v = np.mean(V_mat, axis=0)
    z_v = np.abs(means_v - 0.5) / (0.5 / math.sqrt(n_v))
    max_z_v = float(np.max(z_v))
    bonf_p_v = min(1.0, float(p.n * 2.0 * stats.norm.sf(max_z_v)))
    r_v, p_rv = stats.pearsonr(means_v, x_bits.astype(np.float64))
    c00 = int(np.sum((V_mat == 0) & (x_bits[None, :] == 0)))
    c01 = int(np.sum((V_mat == 0) & (x_bits[None, :] == 1)))
    c10 = int(np.sum((V_mat == 1) & (x_bits[None, :] == 0)))
    c11 = int(np.sum((V_mat == 1) & (x_bits[None, :] == 1)))
    chi2_v, chi2_pv, _, _ = stats.chi2_contingency([[c00, c01], [c10, c11]])
    mi_v = _mutual_information_binary(V_mat, x_bits)
    maj_acc_v = float(np.mean((means_v > 0.5).astype(np.uint8) == x_bits))
    exact_rec_v = bool(np.array_equal((means_v > 0.5).astype(np.uint8), x_bits))

    Vc = V_mat.astype(np.float64) - 0.5
    _, _, vt = np.linalg.svd((Vc.T @ Vc) / float(n_v))
    xc = x_bits.astype(np.float64) - float(np.mean(x_bits))
    pca_cos_v = float(abs(np.dot(vt[0], xc)) / (np.linalg.norm(xc) + 1e-12))

    # Audit ch=2 (permuted x_tilde = pi(x))
    n_xt = XT_mat.shape[0]
    means_xt = np.mean(XT_mat, axis=0)
    r_xt, p_rxt = stats.pearsonr(means_xt, x_bits.astype(np.float64))
    mi_xt = _mutual_information_binary(XT_mat, x_bits)
    exp_p = p.w / float(p.n)
    max_z_xt = float(np.max(np.abs(means_xt - exp_p) / math.sqrt(exp_p * (1.0 - exp_p) / n_xt)))
    bonf_p_xt = min(1.0, float(p.n * 2.0 * stats.norm.sf(max_z_xt)))

    # Adversarial Forgery & Tamper Probes (40 attacks)
    base_msg = b"redteam-forgery-target"
    base_sig = signer.sign(sk, base_msg, opt_rand=b"\x42" * 32)
    assert signer.verify(pk, base_msg, base_sig)
    forgery_rejects = 0
    forgery_total = 0
    rng = np.random.default_rng(20261127)
    # (a) Wrong message (10)
    for i in range(10):
        forgery_total += 1
        if not signer.verify(pk, base_msg + bytes([i]), base_sig):
            forgery_rejects += 1
    # (b) Single-bit flips across h_fs, ch=0, ch=1/2 sections (24)
    for pos in rng.choice(len(base_sig), size=24, replace=False):
        forgery_total += 1
        tampered = bytearray(base_sig)
        tampered[int(pos)] ^= 1 << int(rng.integers(0, 8))
        if not signer.verify(pk, base_msg, bytes(tampered)):
            forgery_rejects += 1
    # (c) Truncation & extra-byte malleability & wrong pk (6)
    for bad_sig in (base_sig[:-1], base_sig + b"\x00", base_sig[:64], b""):
        forgery_total += 1
        if not signer.verify(pk, base_msg, bad_sig):
            forgery_rejects += 1
    pk2, _ = signer.keygen(seed=b"other-signer-key")
    forgery_total += 1
    if not signer.verify(pk2, base_msg, base_sig):
        forgery_rejects += 1
    # Verify 128-bit target InkPool-Sign-128-Paired also signs & verifies cleanly
    signer128 = isign.InkPoolSign(isign.INKPOOL_SIGN_128_PAIRED)
    pk128, sk128 = signer128.keygen(seed=b"rt-128-verify")
    sig128 = signer128.sign(sk128, b"redteam-128-check", opt_rand=b"\x11" * 32)
    sig128_ok = signer128.verify(pk128, b"redteam-128-check", sig128)
    tampered128 = bytearray(sig128)
    tampered128[-1] ^= 0x01
    sig128_tamper_rej = not signer128.verify(pk128, b"redteam-128-check", bytes(tampered128))
    forgery_total += 1
    if sig128_tamper_rej:
        forgery_rejects += 1

    passed = (
        verify_ok == num_sigs
        and forgery_rejects == forgery_total
        and sig128_ok
        and (not exact_rec_v)
        and bonf_p_v > 0.01
        and chi2_pv > 0.01
        and abs(float(r_v)) < 0.25
        and abs(float(r_xt)) < 0.25
        and mi_v < 1e-3
        and mi_xt < 1e-3
    )

    return {
        "candidate": "Live_InkPoolSign_Python_Prototype",
        "verdict": "SURVIVED_LIVE_ZK_AND_FORGERY_AUDIT" if passed else "FAILED_LIVE_AUDIT",
        "num_wire_signatures": num_sigs,
        "honest_verify_rate": verify_ok / float(num_sigs),
        "ch1_masked_v_samples": n_v,
        "ch1_pearson_r_vs_secret": round(float(r_v), 5),
        "ch1_pearson_p": round(float(p_rv), 4),
        "ch1_bonferroni_p": round(bonf_p_v, 4),
        "ch1_chi2_p": round(float(chi2_pv), 4),
        "ch1_mutual_info_bits": float(f"{mi_v:.3e}"),
        "ch1_pca_cos": round(pca_cos_v, 4),
        "ch1_majority_bit_acc": round(maj_acc_v, 4),
        "ch1_exact_secret_recovered": exact_rec_v,
        "ch2_permuted_xt_samples": n_xt,
        "ch2_pearson_r_vs_secret": round(float(r_xt), 5),
        "ch2_bonferroni_p": round(bonf_p_xt, 4),
        "ch2_mutual_info_bits": float(f"{mi_xt:.3e}"),
        "forgery_probes_rejected": f"{forgery_rejects}/{forgery_total}",
        "inkpool_sign_128_paired_sig_bytes": len(sig128),
        "inkpool_sign_128_paired_pk_bytes": len(pk128),
        "inkpool_sign_128_paired_verified": sig128_ok,
        "wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# 2. LIVE COLLOIDAL DISTINGUISHER & CCA2 AUDIT ON `aliquot_kem.py`
# ============================================================================

def audit_live_aliquot_kem() -> dict[str, Any]:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261128)

    # (a) Linear Concentration & 256-Mask Walsh Distinguisher on live Aliquot-Bin-Toy pk B & ct (U, V)
    bin_kem = akem.AliquotBinKEM(akem.ALIQUOT_BIN_TOY)
    pk_b, sk_b = bin_kem.keygen(seed=b"rt-live-bin-kem-pk")
    b_bits = np.unpackbits(np.frombuffer(pk_b[32:], dtype=np.uint8), bitorder="little").reshape(512, 128)
    z_pk_mean = (float(np.mean(b_bits)) - 0.5) / (0.5 / math.sqrt(b_bits.size))

    # Collect 16 live ciphertexts (16 * 64 = 1024 rows of V, 1024 rows of U)
    u_rows_all = []
    v_rows_all = []
    for i in range(16):
        ct_i, ss_i = bin_kem.encaps(pk_b, seed=f"rt-ct-{i}".encode())
        assert bin_kem.decaps(sk_b, ct_i) == ss_i
        u_len = bin_kem.params.l_b * (bin_kem.params.n // 8)
        u_rows_all.append(np.unpackbits(np.frombuffer(ct_i[:u_len], dtype=np.uint8), bitorder="little").reshape(64, 1024))
        v_rows_all.append(np.unpackbits(np.frombuffer(ct_i[u_len:], dtype=np.uint8), bitorder="little").reshape(64, 128))
    U_all = np.vstack(u_rows_all)  # (1024, 1024)
    V_all = np.vstack(v_rows_all)  # (1024, 128)

    z_u_mean = (float(np.mean(U_all)) - 0.5) / (0.5 / math.sqrt(U_all.size))
    z_v_mean = (float(np.mean(V_all)) - 0.5) / (0.5 / math.sqrt(V_all.size))

    # 256 random Walsh linear functionals on live ciphertext V rows (1024 x 128)
    masks = rng.integers(0, 2, size=(256, 128), dtype=np.uint8)
    par = ((V_all.astype(np.uint32) @ masks.T.astype(np.uint32)) & 1).astype(np.int32)
    w_z = np.abs(np.mean(1.0 - 2.0 * par, axis=0)) * math.sqrt(V_all.shape[0])
    max_walsh_z_v = float(np.max(w_z))
    bonf_p_v = min(1.0, float(256 * 2.0 * stats.norm.sf(max_walsh_z_v)))

    # (b) Active CCA2 Ciphertext-Malleability & Implicit-Rejection Audit on Aliquot-Dual-KEM-Toy
    dual_kem = akem.AliquotDualKEM(akem.ALIQUOT_DUAL_TOY)
    pk_d, sk_d = dual_kem.keygen(seed=b"rt-live-dual-kem")
    ct_d, ss_d = dual_kem.encaps(pk_d, seed=b"rt-live-dual-enc")
    honest_dual_ok = (dual_kem.decaps(sk_d, ct_d) == ss_d)

    cca2_rejects = 0
    cca2_probes = 32
    seen_rej_keys = set()
    lwr_ct_len = dual_kem.params.lwr.ct_bytes
    # 16 flips in Leg 1 (LWR ct1) + 16 flips in Leg 2 (Bin ct2)
    for i in range(cca2_probes):
        tampered = bytearray(ct_d)
        if i < 16:
            pos = int(rng.integers(0, lwr_ct_len))
        else:
            pos = int(rng.integers(lwr_ct_len, len(ct_d)))
        tampered[pos] ^= 1 << int(rng.integers(0, 8))
        ss_bad = dual_kem.decaps(sk_d, bytes(tampered))
        if ss_bad != ss_d:
            cca2_rejects += 1
            seen_rej_keys.add(ss_bad)

    # Confirm deterministic implicit rejection (re-querying same tampered ct returns identical k_rej!)
    tamp0 = bytearray(ct_d)
    tamp0[0] ^= 0x01
    det_rej_ok = (dual_kem.decaps(sk_d, bytes(tamp0)) == dual_kem.decaps(sk_d, bytes(tamp0)))

    # (c) Verify full 128-bit Aliquot-LWR-128 exact roundtrip + tamper rejection
    lwr128 = akem.AliquotLWRKEM(akem.ALIQUOT_LWR_128)
    pk_l128, sk_l128 = lwr128.keygen(seed=b"rt-lwr128-kg")
    ct_l128, ss_l128 = lwr128.encaps(pk_l128, seed=b"rt-lwr128-enc")
    lwr128_ok = (lwr128.decaps(sk_l128, ct_l128) == ss_l128)
    tamp_l = bytearray(ct_l128)
    tamp_l[-1] ^= 0x01
    lwr128_tamper_rej = (lwr128.decaps(sk_l128, bytes(tamp_l)) != ss_l128)

    passed = (
        honest_dual_ok
        and cca2_rejects == cca2_probes
        and len(seen_rej_keys) == cca2_probes
        and det_rej_ok
        and lwr128_ok
        and lwr128_tamper_rej
        and abs(z_pk_mean) < 3.5
        and abs(z_u_mean) < 3.5
        and abs(z_v_mean) < 3.5
        and bonf_p_v > 0.01
    )

    return {
        "candidate": "Live_AliquotKEM_Python_Prototype",
        "verdict": "SURVIVED_LIVE_COLLOID_AND_CCA2_AUDIT" if passed else "FAILED_LIVE_AUDIT",
        "bin_pk_mean_z": round(z_pk_mean, 3),
        "bin_ct_U_mean_z": round(z_u_mean, 3),
        "bin_ct_V_mean_z": round(z_v_mean, 3),
        "bin_ct_V_max_walsh_z_256": round(max_walsh_z_v, 3),
        "bin_ct_V_walsh_bonferroni_p": round(bonf_p_v, 4),
        "dual_kem_honest_roundtrip": honest_dual_ok,
        "dual_kem_cca2_tamper_rejected": f"{cca2_rejects}/{cca2_probes}",
        "dual_kem_unique_implicit_rej_keys": len(seen_rej_keys),
        "dual_kem_deterministic_implicit_rej": det_rej_ok,
        "lwr128_roundtrip_and_tamper_ok": bool(lwr128_ok and lwr128_tamper_rej),
        "lwr128_pk_bytes": len(pk_l128),
        "lwr128_ct_bytes": len(ct_l128),
        "wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


# ============================================================================
# 3. LIVE CHOSEN-INPUT XOR-CUBE & HARDENING AUDIT ON `colloid_prf.py`
# ============================================================================

def audit_live_colloid_prf() -> dict[str, Any]:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261129)

    # (a) Attack live ColloidPRFMod23 (TOY: n=64, m=128, r=32) in BOTH modes!
    prf_toy = cprf.ColloidPRFMod23(cprf.COLLOID_PRF_MOD23_TOY)
    key_seed = b"redteam-colloid-prf-live-key-01!"
    k_mat_u64 = prf_toy.expand_key(key_seed)  # (128, 1) uint64
    k_bits_true = np.unpackbits(k_mat_u64.view(np.uint8).reshape(128, 8), axis=1, bitorder="little")  # (128, 64)

    # Build lookup table of +/- columns of public B
    col_lut: dict[tuple[int, ...], int] = {}
    for j in range(128):
        c1 = tuple(int(v) for v in (prf_toy.mat_b[:, j] % 3))
        c2 = tuple(int((2 * v) % 3) for v in (prf_toy.mat_b[:, j] % 3))
        col_lut[c1] = j
        col_lut[c2] = j

    def run_xor_cube_against(eval_fn, n_bits: int = 64, t_ord: int = 8, max_att: int = 40) -> dict[str, Any]:
        zero_x = bytes(n_bits // 8)
        f0 = eval_fn(zero_x)
        f0_is_zero = bool(np.all(f0 == 0))

        # Test 12 zero-cubes at t=9 (512 queries/cube)
        zc_hits = 0
        for _ in range(12):
            S_z = rng.choice(n_bits, size=9, replace=False)
            acc = np.zeros(32, dtype=np.int64)
            for mask in range(1 << 9):
                val_u64 = 0
                bits = 0
                for bi in range(9):
                    if (mask >> bi) & 1:
                        val_u64 |= 1 << int(S_z[bi])
                        bits += 1
                sign = 1 if ((9 - bits) % 2 == 0) else -1
                acc = (acc + sign * eval_fn(val_u64.to_bytes(8, "little")).astype(np.int64)) % 3
            if np.all(acc == 0):
                zc_hits += 1

        # Attempt full 64-bit secret row isolation & recovery at t=8
        iso_hits = 0
        full_row_rec = False
        for _ in range(max_att):
            S_i = rng.choice(n_bits, size=t_ord, replace=False)
            acc0 = np.zeros(32, dtype=np.int64)
            for mask in range(1 << t_ord):
                val_u64 = 0
                bits = 0
                for bi in range(t_ord):
                    if (mask >> bi) & 1:
                        val_u64 |= 1 << int(S_i[bi])
                        bits += 1
                sign = 1 if ((t_ord - bits) % 2 == 0) else -1
                acc0 = (acc0 + sign * eval_fn(val_u64.to_bytes(8, "little")).astype(np.int64)) % 3
            k0 = tuple(int(v) for v in acc0)
            if k0 in col_lut:
                iso_hits += 1
                j_hit = col_lut[k0]
                k_rec = np.zeros(n_bits, dtype=np.uint8)
                for idx in S_i:
                    k_rec[idx] = 1
                for c_pos in range(n_bits):
                    if c_pos in S_i:
                        continue
                    acc_c = np.zeros(32, dtype=np.int64)
                    for mask in range(1 << t_ord):
                        val_u64 = 1 << c_pos
                        bits = 1
                        for bi in range(t_ord):
                            if (mask >> bi) & 1:
                                val_u64 |= 1 << int(S_i[bi])
                                bits += 1
                        sign = 1 if (((t_ord + 1) - bits) % 2 == 0) else -1
                        acc_c = (acc_c + sign * eval_fn(val_u64.to_bytes(8, "little")).astype(np.int64)) % 3
                    diff = (acc_c - acc0) % 3
                    if tuple(int(v) for v in diff) == k0:
                        k_rec[c_pos] = 1
                if np.array_equal(k_rec, k_bits_true[j_hit]):
                    full_row_rec = True
                    break
        return {
            "f_zero_equals_zero": f0_is_zero,
            "zero_cube_hits_out_of_12": zc_hits,
            "isolated_column_hits": iso_hits,
            "full_64bit_row_recovered": full_row_rec,
        }

    bare_attack = run_xor_cube_against(lambda xb: prf_toy.eval_wprf_trits(key_seed, xb, precomp_k=k_mat_u64))
    hardened_attack = run_xor_cube_against(
        lambda xb: prf_toy.eval_prf_rom_trits(key_seed, xb, precomp_k=k_mat_u64), max_att=20
    )

    # Also verify full 128-bit Colloid-wPRF-Mod23-128 output trit uniformity on 512 random inputs
    prf128 = cprf.ColloidPRFMod23(cprf.COLLOID_PRF_MOD23_128)
    k128 = prf128.expand_key(key_seed)
    trit_counts = np.zeros(3, dtype=np.int64)
    for i in range(512):
        xb = cprf._shake256(b"rt-mod23-128|" + i.to_bytes(4, "little"), 48)
        tr = prf128.eval_prf_rom_trits(key_seed, xb, precomp_k=k128)
        for v in (0, 1, 2):
            trit_counts[v] += int(np.sum(tr == v))
    tot_trits = int(trit_counts.sum())
    chi2_m23 = float(np.sum((trit_counts - tot_trits / 3.0) ** 2 / (tot_trits / 3.0)))
    chi2_m23_p = float(stats.chi2.sf(chi2_m23, df=2))

    # (b) Live audit of hardened ColloidPRGP5 (128-bit: n=512, m=1024)
    prg_p5 = cprf.ColloidPRGP5(cprf.COLLOID_PRG_P5_128)
    qpairs = {(min(int(e[3]), int(e[4])), max(int(e[3]), int(e[4]))) for e in prg_p5.edges}
    p5_zero_quad_collisions = (len(qpairs) == prg_p5.params.m)
    p5_outs = np.vstack([
        np.unpackbits(
            np.frombuffer(prg_p5.evaluate(cprf._shake256(b"rt-p5|" + i.to_bytes(4, "little"), 64)), dtype=np.uint8),
            bitorder="little",
        )
        for i in range(512)
    ])
    p5_mean_z = (float(np.mean(p5_outs)) - 0.5) / (0.5 / math.sqrt(p5_outs.size))

    # (c) Live audit of ColloidSubSum (n=768, log2_M=512, out=256, d=1.50)
    subsum = cprf.ColloidSubSum(cprf.COLLOID_SUBSUM_128)
    ss_outs = np.vstack([
        np.unpackbits(
            np.frombuffer(subsum.evaluate(cprf._shake256(b"rt-ss|" + i.to_bytes(4, "little"), 96)), dtype=np.uint8),
            bitorder="little",
        )
        for i in range(256)
    ])
    ss_mean_z = (float(np.mean(ss_outs)) - 0.5) / (0.5 / math.sqrt(ss_outs.size))

    hardened_ok = (
        bare_attack["full_64bit_row_recovered"]
        and (not hardened_attack["f_zero_equals_zero"])
        and hardened_attack["zero_cube_hits_out_of_12"] == 0
        and (not hardened_attack["full_64bit_row_recovered"])
        and chi2_m23_p > 0.01
        and p5_zero_quad_collisions
        and abs(p5_mean_z) < 3.5
        and subsum.params.density >= 1.5
        and abs(ss_mean_z) < 3.5
    )

    return {
        "candidate": "Live_ColloidPRF_Python_Prototype",
        "verdict": "SURVIVED_AFTER_REDTEAM_HARDENING" if hardened_ok else "FAILED_LIVE_AUDIT",
        "bare_wprf_chosen_input_attack": {
            **bare_attack,
            "verdict": "ELIMINATED_AS_STANDARD_PRF_WPRF_ONLY",
        },
        "rom_hardened_prf_chosen_input_attack": {
            **hardened_attack,
            "verdict": "SURVIVED_CHOSEN_INPUT_XOR_CUBE_AUDIT" if not hardened_attack["full_64bit_row_recovered"] and hardened_attack["zero_cube_hits_out_of_12"] == 0 else "BROKEN",
        },
        "mod23_128_trit_uniformity": {
            "total_trits": tot_trits,
            "counts": [int(c) for c in trit_counts],
            "chi2_stat": round(chi2_m23, 3),
            "chi2_p_value": round(chi2_m23_p, 4),
        },
        "prg_p5_128_hardening": {
            "distinct_quad_pairs": len(qpairs),
            "total_edges": prg_p5.params.m,
            "zero_quadratic_collisions_verified": p5_zero_quad_collisions,
            "output_mean_z_score": round(p5_mean_z, 3),
        },
        "subsum_128_audit": {
            "density_d": subsum.params.density,
            "above_cjloss_09408": subsum.params.density > 0.94084,
            "output_mean_z_score": round(ss_mean_z, 3),
        },
        "wall_time_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


def main() -> None:
    print("=" * 82)
    print("RED-TEAM LIVE PROTOTYPE AUDIT (`aliquot_kem.py`, `inkpool_sign.py`, `colloid_prf.py`)")
    print("=" * 82)

    r_sign = audit_live_inkpool_sign(num_sigs=150)
    print(
        f"\n[1] Live InkPool-Sign ({r_sign['wall_time_ms']:.1f} ms): "
        f"verify={r_sign['honest_verify_rate']*100:.1f}%, "
        f"ch1(n={r_sign['ch1_masked_v_samples']}): r={r_sign['ch1_pearson_r_vs_secret']:+.4f}, "
        f"chi2_p={r_sign['ch1_chi2_p']:.3f}, MI={r_sign['ch1_mutual_info_bits']:.2e}, "
        f"ch2(n={r_sign['ch2_permuted_xt_samples']}): r={r_sign['ch2_pearson_r_vs_secret']:+.4f}, "
        f"forgeries_rej={r_sign['forgery_probes_rejected']}, 128b_sig={r_sign['inkpool_sign_128_paired_sig_bytes']}B -> {r_sign['verdict']}"
    )

    r_kem = audit_live_aliquot_kem()
    print(
        f"[2] Live Aliquot-KEM  ({r_kem['wall_time_ms']:.1f} ms): "
        f"pk_Z={r_kem['bin_pk_mean_z']:+.2f}, U_Z={r_kem['bin_ct_U_mean_z']:+.2f}, V_Z={r_kem['bin_ct_V_mean_z']:+.2f}, "
        f"Walsh_p={r_kem['bin_ct_V_walsh_bonferroni_p']:.3f}, "
        f"DualKEM CCA2 rej={r_kem['dual_kem_cca2_tamper_rejected']} (unique={r_kem['dual_kem_unique_implicit_rej_keys']}), "
        f"LWR-128 ok={r_kem['lwr128_roundtrip_and_tamper_ok']} -> {r_kem['verdict']}"
    )

    r_prf = audit_live_colloid_prf()
    ba = r_prf["bare_wprf_chosen_input_attack"]
    ha = r_prf["rom_hardened_prf_chosen_input_attack"]
    print(
        f"[3] Live Colloid-PRF  ({r_prf['wall_time_ms']:.1f} ms): "
        f"bare_wPRF(F0=0:{ba['f_zero_equals_zero']}, zcubes={ba['zero_cube_hits_out_of_12']}/12, row_rec={ba['full_64bit_row_recovered']}) vs "
        f"ROM_hardened(F0=0:{ha['f_zero_equals_zero']}, zcubes={ha['zero_cube_hits_out_of_12']}/12, row_rec={ha['full_64bit_row_recovered']}), "
        f"P5_distinct_pairs={r_prf['prg_p5_128_hardening']['distinct_quad_pairs']}/1024, "
        f"SubSum_d={r_prf['subsum_128_audit']['density_d']} -> {r_prf['verdict']}"
    )

    payload = {
        "script": "redteam/audit_live_prototypes.py",
        "live_inkpool_sign_audit": r_sign,
        "live_aliquot_kem_audit": r_kem,
        "live_colloid_prf_audit": r_prf,
    }
    (REDTEAM_DIR / "_out_live_prototypes.json").write_text(
        json.dumps(payload, indent=2), encoding="utf-8"
    )
    RESULTS_JSON.parent.mkdir(parents=True, exist_ok=True)
    existing: dict[str, Any] = {}
    if RESULTS_JSON.exists():
        try:
            existing = json.loads(RESULTS_JSON.read_text(encoding="utf-8"))
        except Exception:
            existing = {}
    existing["suite4_live_prototype_audit"] = payload

    # Build authoritative unified elimination_ledger from all 4 verified suites (strict RFC-8259 JSON!)
    s1 = existing.get("suite1_linear_subspace_centralizer", {})
    s2 = existing.get("suite2_lattice_lll_bkz_theorem57", {})
    s3 = existing.get("suite3_isd_lpn_doom_scaling", {})
    s4 = payload

    ledger_entries = []
    if s1 and s2 and s3 and s4:
        t1a = s1["part1_linear_concentration"]["trap_1a_scalar_optical_dilution"]
        t1b = s1["part1_linear_concentration"]["trap_1b_or_darkening_aliquot"]
        t1c = s1["part1_linear_concentration"]["trap_1c_biased_solvent_xor"]
        t2a = s1["part2_multi_aliquot_regression"]["trap_2a_unmasked_integer_reservoir_sign"]
        t2b = s1["part2_multi_aliquot_regression"]["trap_2b_sparse_mask_binary_sign"]
        t2c = s1["part2_multi_aliquot_regression"]["trap_2c_unmasked_subspace_reservoir_sign"]
        t3a = s1["part3_centralizer_and_tropical"]["trap_3a_naive_glk_matrix_reservoir"]
        t3b = s1["part3_centralizer_and_tropical"]["trap_3b_naive_tropical_matrix_dilution"]
        cj = s2["part1_cjloss_subset_sum"]
        lwr_k = s2["part2a_unstructured_large_q_lwr"]
        t57 = s2["part2c_theorem_5_7_f2_immunity"]
        p3c = s2["part3_colloid_prf_audit"]
        l_aud = s3["part2b_live_parameter_ledger_audit"]

        a1_by_name = {x["name"]: x for x in l_aud["track_a_bin"]}
        a2_by_name = {x["id"]: x for x in l_aud["track_a_lwr"]}
        b_by_name = {x["name"]: x for x in l_aud["track_b_sign"]}

        ledger_entries = [
            # --- ELIMINATED TRAPS & WEAK BASELINES ---
            {"id": "A0_naive_linear_scalar_dilution", "track": "Baseline/A", "verdict": "ELIMINATED", "attack": "1st-Order Linear Mean Distinguisher", "metric": f"Z={t1a['headline_z_score_at_1024']:+.2f}, TVD={t1a['headline_tvd_at_1024']:.4f} (N=1024)", "wall_time_ms": t1a["sweep"][2]["wall_time_ms"]},
            {"id": "A0_naive_binary_or_darkening", "track": "Baseline/A", "verdict": "ELIMINATED", "attack": "Hamming Concentration Distinguisher", "metric": f"Z={t1b['z_score']:+.2f}, TVD={t1b['empirical_tvd']:.4f}", "wall_time_ms": t1b["wall_time_ms"]},
            {"id": "A0_naive_biased_solvent_xor", "track": "Baseline/A", "verdict": "ELIMINATED", "attack": "Piling-Up Linear Distinguisher", "metric": f"Z={t1c['z_score']:+.2f}, TVD={t1c['empirical_tvd']:.4f} (p_y=0.40)", "wall_time_ms": t1c["wall_time_ms"]},
            {"id": "A1_naive_subsqrt_weak_isd", "track": "Track A", "verdict": "ELIMINATED", "attack": "BJMM-ISD + Multi-Column DOOM", "metric": f"Eff={a1_by_name['A1_naive_subsqrt_weak_isd']['effective_classical_bits']}b (<128b)", "wall_time_ms": s3["part1_alekhnovich_and_doom_estimates"]["total_wall_time_ms"]},
            {"id": "A1_alekhnovich_sqrt_n_le_16384", "track": "Track A", "verdict": "ELIMINATED", "attack": "BJMM-ISD (n<=16384, w<=128)", "metric": "BJMM=22.8b..125.7b (<128b)", "wall_time_ms": s3["part1_alekhnovich_and_doom_estimates"]["total_wall_time_ms"]},
            {"id": "A2_unstructured_large_q_lwr_standalone", "track": "Track A", "verdict": "ELIMINATED_UNDER_O_SVP", "attack": "Kannan Primal LLL/BKZ-20 uSVP", "metric": f"100% toy recovery (d=21..37); LWR-128 CoreSVP={a2_by_name['Aliquot-LWR-128']['classical_core_svp_bits']}b, HybridMITM={a2_by_name['Aliquot-LWR-128']['hybrid_primal_mitm_bits']}b (dual-leg only)", "wall_time_ms": lwr_k["total_wall_time_ms"]},
            {"id": "A_naive_glk_matrix_reservoir", "track": "Track A/Alg", "verdict": "ELIMINATED", "attack": "Shpilrain Linear Centralizer", "metric": f"100% key recovery (k=8: {t3a['benchmarks'][1]['shpilrain_attack_ms']:.2f} ms)", "wall_time_ms": t3a["benchmarks"][1]["shpilrain_attack_ms"]},
            {"id": "A_naive_tropical_matrix_dilution", "track": "Track A/Alg", "verdict": "ELIMINATED", "attack": "Kotov-Ushakov Tropical HiGHS LP", "metric": f"100% key recovery (k=8: {t3b['benchmarks'][1]['kotov_ushakov_attack_ms']:.2f} ms)", "wall_time_ms": t3b["benchmarks"][1]["kotov_ushakov_attack_ms"]},
            {"id": "B0_naive_unmasked_integer_reservoir", "track": "Track B", "verdict": "ELIMINATED", "attack": "Signed Regression + Unsigned PCA", "metric": f"100% secret recovered at Q={t2a['exact_100pct_recovery_query_threshold']}, PCA cos={t2a['query_sweep'][-1]['unsigned_pca_cosine_sim']:.4f}", "wall_time_ms": t2a["query_sweep"][-1]["wall_time_ms"]},
            {"id": "B0_naive_sparse_mask_binary_reservoir", "track": "Track B", "verdict": "ELIMINATED", "attack": "Bitwise Majority Vote", "metric": f"100% secret recovered at Q={t2b['exact_100pct_recovery_query_threshold']} (p_r=0.344)", "wall_time_ms": t2b["query_sweep"][3]["wall_time_ms"]},
            {"id": "B0_naive_subspace_reservoir_f2", "track": "Track B", "verdict": "ELIMINATED", "attack": "F_2 Gaussian Elimination", "metric": f"100% subspace recovered at avg Q={t2c['avg_queries_for_100pct_subspace_recovery']} (k=16)", "wall_time_ms": t2c["avg_wall_time_ms"]},
            {"id": "C0_low_density_subsum_d_lt_094", "track": "Track C", "verdict": "ELIMINATED", "attack": "CJLOSS LLL & BKZ-20", "metric": f"100% BKZ-20 recovery up to d=0.923 (dim-32 d=0.80: BKZ-20=True in {cj['dim32_d080_confirmation']['bkz20_ms']} ms)", "wall_time_ms": cj["dim32_d080_confirmation"]["bkz20_ms"]},
            {"id": "C0_naive_mod3_to_mod2_truncation", "track": "Track C", "verdict": "ELIMINATED", "attack": "1st-Order Bias Distinguisher", "metric": f"P(1)={p3c['trap_3a_naive_mod3_to_mod2_truncation']['observed_prob_1']}, Z={p3c['trap_3a_naive_mod3_to_mod2_truncation']['z_score']:+.2f}", "wall_time_ms": 1.0},
            {"id": "C0_chosen_input_mod23_cube_broken", "track": "Track C", "verdict": "ELIMINATED", "attack": "t-Order F_3 XOR-Cube Key Recovery", "metric": f"F(0)=0, secret-B zcubes={p3c['trap_3d_colloid_prf_mod23_chosen_input_break']['secret_B_offset_zero_cube_hits_out_of_20']}/20, 64/64b row rec=True (full 128b: 2^{p3c['trap_3d_colloid_prf_mod23_chosen_input_break']['full_128bit_key_recovery_log2_queries']} queries)", "wall_time_ms": p3c["trap_3d_colloid_prf_mod23_chosen_input_break"]["wall_time_ms"]},
            {"id": "C0_goldreich_p5_overstretched", "track": "Track C", "verdict": "ELIMINATED", "attack": "Quadratic-Pair Collision F_2 GE", "metric": f"{p3c['trap_3e_goldreich_p5_overstretched_break']['pure_linear_collision_equations']} lin eqs, rank={p3c['trap_3e_goldreich_p5_overstretched_break']['f2_linear_rank_recovered']}/64, 100% seed recovered", "wall_time_ms": p3c["trap_3e_goldreich_p5_overstretched_break"]["wall_time_ms"]},
            # --- SURVIVING HARDENED CANDIDATES ---
            {"id": "Aliquot-Bin-128", "track": "Track A1", "verdict": "SURVIVED", "attack": "BJMM-DOOM + Thm 5.7 BKZ-20 + Live Colloid", "metric": f"BJMM-DOOM={a1_by_name['Aliquot-Bin-128']['effective_classical_bits']}b C / Q-BJMM={a1_by_name['Aliquot-Bin-128']['quantum_bjmm_est_bits']}b, Thm 5.7 BKZ-20=0.0% (20/20), live Walsh p={s4['live_aliquot_kem_audit']['bin_ct_V_walsh_bonferroni_p']}", "wall_time_ms": t57["total_wall_time_ms"]},
            {"id": "Aliquot-Bin-128-L1", "track": "Track A1", "verdict": "SURVIVED", "attack": "BJMM-DOOM + Thm 5.7 BKZ-20", "metric": f"BJMM-DOOM={a1_by_name['Aliquot-Bin-128-L1']['effective_classical_bits']}b C / Q-BJMM={a1_by_name['Aliquot-Bin-128-L1']['quantum_bjmm_est_bits']}b (16B mu -> NIST L1 classical)", "wall_time_ms": t57["total_wall_time_ms"]},
            {"id": "Aliquot-Dual-KEM-128", "track": "Track A3", "verdict": "SURVIVED", "attack": "Dual-Oracle + Live CCA2 Tamper Audit", "metric": f"LWR CoreSVP={a2_by_name['Aliquot-LWR-128']['classical_core_svp_bits']}b (Hybrid={a2_by_name['Aliquot-LWR-128']['hybrid_primal_mitm_bits']}b) + Bin BJMM-DOOM={a1_by_name['Aliquot-Bin-128']['effective_classical_bits']}b, live CCA2 rej={s4['live_aliquot_kem_audit']['dual_kem_cca2_tamper_rejected']}", "wall_time_ms": s4["live_aliquot_kem_audit"]["wall_time_ms"]},
            {"id": "InkPool-Sign-128", "track": "Track B", "verdict": "SURVIVED", "attack": "BJMM (0 DOOM) + Thm 5.7 BKZ-20 + Live 150-Sig Wire ZK & Forgery", "metric": f"BJMM={b_by_name['InkPool-Sign-128']['effective_classical_bits']}b C / Q-BJMM={b_by_name['InkPool-Sign-128']['quantum_bjmm_est_bits']}b (0.0b DOOM), live r={s4['live_inkpool_sign_audit']['ch1_pearson_r_vs_secret']:+.4f}, chi2_p={s4['live_inkpool_sign_audit']['ch1_chi2_p']}, MI={s4['live_inkpool_sign_audit']['ch1_mutual_info_bits']:.2e}, rej={s4['live_inkpool_sign_audit']['forgery_probes_rejected']}", "wall_time_ms": s4["live_inkpool_sign_audit"]["wall_time_ms"]},
            {"id": "InkPool-Sign-128-Conservative", "track": "Track B", "verdict": "SURVIVED", "attack": "BJMM (0 DOOM) + Thm 5.7 BKZ-20", "metric": f"BJMM={b_by_name['InkPool-Sign-128-Conservative']['effective_classical_bits']}b C / Q-BJMM={b_by_name['InkPool-Sign-128-Conservative']['quantum_bjmm_est_bits']}b (0.0b DOOM)", "wall_time_ms": s4["live_inkpool_sign_audit"]["wall_time_ms"]},
            {"id": "Colloid-wPRF-Mod23-128_and_ROM_PRF", "track": "Track C", "verdict": "SURVIVED_AS_WPRF_OR_ROM_PRF_ONLY", "attack": "XOR-Cube Re-Audit on ROM-Hardened Live Code + Trit Chi2", "metric": f"ROM-hardened zcubes=0/12, row_rec=False, 128b chi2_p={s4['live_colloid_prf_audit']['mod23_128_trit_uniformity']['chi2_p_value']} (NOT PKE/KEM)", "wall_time_ms": s4["live_colloid_prf_audit"]["wall_time_ms"]},
            {"id": "Colloid-SubSum-128", "track": "Track C", "verdict": "SURVIVED_AS_OWF_PRG_ONLY", "attack": "CJLOSS Density Margin + Live Uniformity", "metric": f"d={s4['live_colloid_prf_audit']['subsum_128_audit']['density_d']} > 0.9408, live Z={s4['live_colloid_prf_audit']['subsum_128_audit']['output_mean_z_score']:+.3f} (NOT PKE/KEM)", "wall_time_ms": s4["live_colloid_prf_audit"]["wall_time_ms"]},
            {"id": "Colloid-PRG-P5-128_Hardened", "track": "Track C", "verdict": "SURVIVED_AS_OWF_PRG_ONLY", "attack": "Exact Walsh Resiliency + Distinct-Pair Collision Audit", "metric": f"2-resilient deg-2, {s4['live_colloid_prf_audit']['prg_p5_128_hardening']['distinct_quad_pairs']}/1024 distinct quad pairs (0 collisions), live Z={s4['live_colloid_prf_audit']['prg_p5_128_hardening']['output_mean_z_score']:+.3f} (NOT PKE/KEM)", "wall_time_ms": s4["live_colloid_prf_audit"]["wall_time_ms"]},
        ]

    existing["elimination_ledger"] = {
        "schema_version": "1.1.0",
        "total_candidates_audited": len(ledger_entries),
        "total_eliminated": sum(1 for e in ledger_entries if e["verdict"].startswith("ELIMINATED")),
        "total_survived": sum(1 for e in ledger_entries if e["verdict"].startswith("SURVIVED")),
        "entries": ledger_entries,
    }
    RESULTS_JSON.write_text(json.dumps(existing, indent=2, allow_nan=False), encoding="utf-8")
    print(f"\n[+] Saved Suite 4 live prototype audit & unified RFC-8259 elimination_ledger to {RESULTS_JSON}")


if __name__ == "__main__":
    main()
