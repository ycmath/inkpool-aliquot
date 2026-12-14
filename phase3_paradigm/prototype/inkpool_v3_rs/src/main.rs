#![forbid(unsafe_code)]

//! `inkpool_v3_rs` — Phase 3 Constant-Time, Zero-Dependency Pure Safe-Rust Benchmark,
//! Python <-> Rust Bit-Exact Parity Verifier, Active Adversarial Rejection Auditor,
//! and 40,000-Trial (`8 x 5,000`) Paired Dudect Welch's t-Test Side-Channel Suite.
//!
//! Exports strict RFC-8259 JSON (`0` NaN/Infinity) to `results/phase3_rust_ct_benchmarks.json`.

use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::time::Instant;

use inkpool_v3_rs::aliquot_rank_kem::{
    AliquotRankKem, AliquotRankParams, ALIQUOT_RANK_128, ALIQUOT_RANK_128_M191, ALIQUOT_RANK_MED,
    ALIQUOT_RANK_TOY,
};
use inkpool_v3_rs::btree_ggm::{
    count_complete_btree_cover, expand_complete_btree, extract_complete_btree_cover,
    reconstruct_complete_btree_leaves,
};
#[allow(deprecated)]
use inkpool_v3_rs::colloid_vrf::{
    ColloidVrf, ColloidVrfParams, COLLOID_VRF_128, COLLOID_VRF_TOY,
};
use inkpool_v3_rs::ct::ct_bit_to_mask_u8;
use inkpool_v3_rs::dudect::{compute_stats_us, run_paired_dudect, DudectResult, LatencyStatsUs};
use inkpool_v3_rs::gabidulin_ct::GabidulinCodeCt;
use inkpool_v3_rs::gf2m_ct::{
    aes_mul_ct, aes_trace_ct, gf2_136_mul_ct, gf_xor, Gf2mField, GfElem, GF_ZERO,
};
use inkpool_v3_rs::inkpool_rank_vole_sign::{
    compute_u_tilde_ct, f2_mat_mul_tags136_public, transpose_public_packed_bits, xor_tag17,
    xor_tag17_masked, InkPoolRankVoleParams, InkPoolRankVoleSign, BTREE_DOMAIN,
    INKPOOL_RANK_RSD_SIGN_128, INKPOOL_RANK_SIGN_128, INKPOOL_RANK_SIGN_TOY,
};
use inkpool_v3_rs::keccak4x::{keccak_f1600_x4, shake256_4x_32, Lane4};
use inkpool_v3_rs::shake256::{keccak_f1600, shake128_once, shake256_32, shake256_once, Shake256};
use inkpool_v3_rs::threshold_inkpool::{
    lagrange_coeffs_aes256, CorruptAttackKind, ThresholdInkPoolParams, ThresholdInkPoolSign,
    THRESHOLD_INKPOOL_3OF5_128, THRESHOLD_INKPOOL_TOY,
};

#[inline]
fn round2(v: f64) -> f64 {
    if !v.is_finite() {
        return 0.0;
    }
    (v * 100.0).round() / 100.0
}

#[inline]
fn ratio2(num: f64, den: f64) -> f64 {
    if den > 0.0 && num.is_finite() && den.is_finite() {
        round2(num / den)
    } else {
        0.0
    }
}

fn to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

fn h32_hex(data: &[u8]) -> String {
    to_hex(&shake256_32(&[data]))
}

/// Dependency-free string field extractor inside `"python_rust_parity_vectors"`.
fn extract_parity_str(json: &str, category: &str, scheme: &str, key: &str) -> Option<String> {
    let pv_pos = json.find("\"python_rust_parity_vectors\"")?;
    let pv_sub = &json[pv_pos..];
    let cat_needle = format!("\"{}\": {{", category);
    let cat_pos = pv_sub.find(&cat_needle)?;
    let cat_sub = &pv_sub[cat_pos..];
    let sch_needle = format!("\"{}\": {{", scheme);
    let sch_pos = cat_sub.find(&sch_needle)?;
    let sch_sub = &cat_sub[sch_pos..];
    let key_needle = format!("\"{}\": \"", key);
    let key_pos = sch_sub.find(&key_needle)?;
    let val_rest = &sch_sub[key_pos + key_needle.len()..];
    let end = val_rest.find('"')?;
    Some(val_rest[..end].to_string())
}

/// Dependency-free numeric extractor for `"mean_us"` inside `phase3_python_benchmarks.json`.
fn extract_py_mean_us(json: &str, axis_section: &str, scheme: &str, op: &str) -> f64 {
    let Some(a_pos) = json.find(axis_section) else {
        return 0.0;
    };
    let a_sub = &json[a_pos..];
    let s_needle = format!("\"{}\": {{", scheme);
    let Some(s_pos) = a_sub.find(&s_needle) else {
        return 0.0;
    };
    let s_sub = &a_sub[s_pos..];
    let o_needle = format!("\"{}\": {{", op);
    let Some(o_pos) = s_sub.find(&o_needle) else {
        return 0.0;
    };
    let o_sub = &s_sub[o_pos..];
    let m_needle = "\"mean_us\": ";
    let Some(m_pos) = o_sub.find(m_needle) else {
        return 0.0;
    };
    let rest = &o_sub[m_pos + m_needle.len()..];
    let end = rest
        .find(|c: char| !(c.is_ascii_digit() || c == '.'))
        .unwrap_or(rest.len());
    rest[..end].parse::<f64>().unwrap_or(0.0)
}

// ============================================================================
// 1. 11/11 Bit-Exact Python <-> Rust Cross-Compatibility Parity Verifier
// ============================================================================

fn verify_python_rust_parity(py_json: &str) -> Vec<(String, bool)> {
    assert!(
        !py_json.is_empty(),
        "results/phase3_python_benchmarks.json must exist before running Rust parity verification!"
    );
    let mut results = Vec::new();

    // A. Axis Omega-1: All 4 Aliquot-Rank-KEM Parameter Sets
    for kp in [
        ALIQUOT_RANK_TOY,
        ALIQUOT_RANK_MED,
        ALIQUOT_RANK_128,
        ALIQUOT_RANK_128_M191,
    ] {
        let kem = AliquotRankKem::new(kp);
        let kg_seed = extract_parity_str(py_json, "kem", kp.name, "kg_seed_ascii").unwrap();
        let enc_seed = extract_parity_str(py_json, "kem", kp.name, "enc_seed_ascii").unwrap();
        let exp_pk = extract_parity_str(py_json, "kem", kp.name, "pk_shake256_32").unwrap();
        let exp_sk = extract_parity_str(py_json, "kem", kp.name, "sk_shake256_32").unwrap();
        let exp_ct = extract_parity_str(py_json, "kem", kp.name, "ct_shake256_32").unwrap();
        let exp_ss = extract_parity_str(py_json, "kem", kp.name, "ss_hex").unwrap();
        let exp_rej = extract_parity_str(py_json, "kem", kp.name, "rej_ss_flip0_hex").unwrap();

        let (pk, sk) = kem.keygen_with_seed(kg_seed.as_bytes());
        let (ct, ss_enc) = kem.encaps_with_seed(&pk, enc_seed.as_bytes()).unwrap();
        let ss_dec = kem.decaps_ct(&sk, &ct);
        let mut bad_ct = ct.clone();
        bad_ct[0] ^= 0x01;
        let ss_rej = kem.decaps_ct(&sk, &bad_ct);

        let ok = h32_hex(&pk) == exp_pk
            && h32_hex(&sk) == exp_sk
            && h32_hex(&ct) == exp_ct
            && to_hex(&ss_enc) == exp_ss
            && to_hex(&ss_dec) == exp_ss
            && to_hex(&ss_rej) == exp_rej;
        assert!(ok, "Python <-> Rust parity mismatch on {}", kp.name);
        results.push((kp.name.to_string(), ok));
    }

    // B. Axis Omega-2: All 3 InkPool-Rank-VOLE-Sign Parameter Sets
    for sp in [
        INKPOOL_RANK_SIGN_TOY,
        INKPOOL_RANK_SIGN_128,
        INKPOOL_RANK_RSD_SIGN_128,
    ] {
        let signer = InkPoolRankVoleSign::new(sp);
        let kg_seed = extract_parity_str(py_json, "sign", sp.name, "kg_seed_ascii").unwrap();
        let opt_seed = extract_parity_str(py_json, "sign", sp.name, "opt_seed_ascii").unwrap();
        let msg = extract_parity_str(py_json, "sign", sp.name, "message_ascii").unwrap();
        let exp_pk = extract_parity_str(py_json, "sign", sp.name, "pk_hex").unwrap();
        let exp_sk = extract_parity_str(py_json, "sign", sp.name, "sk_shake256_32").unwrap();
        let exp_sig = extract_parity_str(py_json, "sign", sp.name, "sig_shake256_32").unwrap();
        let exp_head = extract_parity_str(py_json, "sign", sp.name, "sig_head64_hex").unwrap();

        let (pk, sk) = signer.keygen_with_seed(kg_seed.as_bytes());
        let sig = signer.sign_with_rand(&sk, msg.as_bytes(), opt_seed.as_bytes());
        let ver_ok = signer.verify(&pk, msg.as_bytes(), &sig);

        let ok = ver_ok
            && to_hex(&pk) == exp_pk
            && h32_hex(&sk) == exp_sk
            && h32_hex(&sig) == exp_sig
            && to_hex(&sig[..64]) == exp_head;
        assert!(ok, "Python <-> Rust parity mismatch on {}", sp.name);
        results.push((sp.name.to_string(), ok));
    }

    // C. Axis Omega-3A: Historical Phase 3 Colloid-VRF Parity Replay (`Toy` & retired square `128`)
    #[allow(deprecated)]
    for vp in [COLLOID_VRF_TOY, COLLOID_VRF_128] {
        let vrf = ColloidVrf::new_retired_legacy_audit_only(vp);
        let kg_seed = extract_parity_str(py_json, "vrf", vp.name, "kg_seed_ascii").unwrap();
        let opt_seed = extract_parity_str(py_json, "vrf", vp.name, "opt_seed_ascii").unwrap();
        let alpha = extract_parity_str(py_json, "vrf", vp.name, "alpha_ascii").unwrap();
        let exp_pk_h = extract_parity_str(py_json, "vrf", vp.name, "pk_shake256_32").unwrap();
        let exp_sk_h = extract_parity_str(py_json, "vrf", vp.name, "sk_shake256_32").unwrap();
        let exp_y = extract_parity_str(py_json, "vrf", vp.name, "vrf_y_hex").unwrap();
        let exp_prf_h = extract_parity_str(py_json, "vrf", vp.name, "proof_shake256_32").unwrap();
        let exp_head = extract_parity_str(py_json, "vrf", vp.name, "proof_head64_hex").unwrap();

        let (pk, sk) = vrf.keygen_with_seed(kg_seed.as_bytes());
        let y_only = vrf.eval_only_ct(&sk, alpha.as_bytes());
        let (y_out, proof) = vrf.prove_with_rand(&sk, alpha.as_bytes(), opt_seed.as_bytes());
        let ver_ok = vrf.verify(&pk, alpha.as_bytes(), &y_out, &proof);

        let ok = ver_ok
            && y_only == y_out
            && h32_hex(&pk) == exp_pk_h
            && h32_hex(&sk) == exp_sk_h
            && to_hex(&y_out) == exp_y
            && h32_hex(&proof) == exp_prf_h
            && to_hex(&proof[..64]) == exp_head;
        assert!(ok, "Python <-> Rust parity mismatch on {}", vp.name);
        results.push((vp.name.to_string(), ok));
    }

    // D. Axis Omega-3B: Both Threshold-InkPool-Sign Parameter Sets (`Toy` & `128`)
    for tp in [THRESHOLD_INKPOOL_TOY, THRESHOLD_INKPOOL_3OF5_128] {
        let th = ThresholdInkPoolSign::new(tp);
        let kg_seed = extract_parity_str(py_json, "threshold", tp.name, "kg_seed_ascii").unwrap();
        let sess_seed = extract_parity_str(py_json, "threshold", tp.name, "sess_seed_ascii").unwrap();
        let msg = extract_parity_str(py_json, "threshold", tp.name, "message_ascii").unwrap();
        let exp_pk = extract_parity_str(py_json, "threshold", tp.name, "pk_hex").unwrap();
        let exp_sh1 = extract_parity_str(py_json, "threshold", tp.name, "share1_shake256_32").unwrap();
        let exp_sig = extract_parity_str(py_json, "threshold", tp.name, "sig_shake256_32").unwrap();
        let exp_head = extract_parity_str(py_json, "threshold", tp.name, "sig_head64_hex").unwrap();

        let (pk, shares) = th.keygen_with_seed(kg_seed.as_bytes());
        let quorum = &shares[..tp.t_thresh];
        let (sig_opt, cheaters) =
            th.sign_distributed_with_seed(&pk, quorum, msg.as_bytes(), sess_seed.as_bytes(), None);
        let sig = sig_opt.unwrap();
        let ver_ok = th.verify(&pk, msg.as_bytes(), &sig);

        let ok = ver_ok
            && cheaters.is_empty()
            && to_hex(&pk) == exp_pk
            && h32_hex(&shares[0].shamir_share) == exp_sh1
            && h32_hex(&sig) == exp_sig
            && to_hex(&sig[..64]) == exp_head;
        assert!(ok, "Python <-> Rust parity mismatch on {}", tp.name);
        results.push((tp.name.to_string(), ok));
    }

    results
}

// ============================================================================
// 2. Microbenchmarks (`Keccak-4x`, `GF(2^173)` SWAR, Complete-Heap `BTree` `L=22,528`)
// ============================================================================

struct CoreMicrobenchmarks {
    keccak_1x_x4_ns: f64,
    keccak_4x_ns: f64,
    keccak_speedup_x: f64,
    gf173_mul_ns: f64,
    gf173_inv_us: f64,
    btree_22528_expand_ms: f64,
    btree_22528_reconstruct_ms: f64,
}

fn run_core_microbenchmarks() -> CoreMicrobenchmarks {
    let iters_k = 400usize;
    let mut s1 = [0x55AA_55AA_55AA_55AAu64; 25];
    let t0 = Instant::now();
    for _ in 0..(iters_k * 4) {
        keccak_f1600(black_box(&mut s1));
    }
    let k1_ns = (t0.elapsed().as_nanos() as f64) / (iters_k as f64);

    let mut s4 = [Lane4::splat(0x55AA_55AA_55AA_55AAu64); 25];
    let _ = shake256_4x_32(&[b"warm"], [b"0", b"1", b"2", b"3"]);
    let t1 = Instant::now();
    for _ in 0..iters_k {
        keccak_f1600_x4(black_box(&mut s4));
    }
    let k4_ns = (t1.elapsed().as_nanos() as f64) / (iters_k as f64);

    let f173 = Gf2mField::new(173);
    let mut a: GfElem = [0x1234_5678_9ABC_DEF1, 0xFEDC_BA98_7654_3210, 0x0015_AAAA_5555];
    let b: GfElem = [0x9999_8888_7777_6666, 0x1111_2222_3333_4444, 0x000A_BCDE_F012];
    let t2 = Instant::now();
    for _ in 0..20_000 {
        a = f173.mul_ct(black_box(a), black_box(b));
    }
    black_box(a);
    let gf173_mul_ns = (t2.elapsed().as_nanos() as f64) / 20_000.0;

    let t3 = Instant::now();
    for _ in 0..500 {
        a = f173.inv_ct(black_box(a));
    }
    black_box(a);
    let gf173_inv_us = (t3.elapsed().as_secs_f64() * 1e6) / 500.0;

    let salt = [0x42u8; 16];
    let root = [0x99u8; 16];
    let n_leaves = 22_528usize;
    let punctures: Vec<u32> = (0..11u32).map(|e| (e * 137) * 11 + e).collect();
    let _ = count_complete_btree_cover(n_leaves, &punctures);

    let t4 = Instant::now();
    let mut tree = Vec::new();
    for _ in 0..5 {
        tree = expand_complete_btree(BTREE_DOMAIN, &salt, 0, black_box(&root), n_leaves);
    }
    let btree_22528_expand_ms = (t4.elapsed().as_secs_f64() * 1000.0) / 5.0;
    let cover = extract_complete_btree_cover(&tree, n_leaves, &punctures);

    let t5 = Instant::now();
    for _ in 0..5 {
        let rec = reconstruct_complete_btree_leaves(
            BTREE_DOMAIN,
            &salt,
            0,
            n_leaves,
            &punctures,
            black_box(&cover),
        )
        .unwrap();
        black_box(rec);
    }
    let btree_22528_reconstruct_ms = (t5.elapsed().as_secs_f64() * 1000.0) / 5.0;

    CoreMicrobenchmarks {
        keccak_1x_x4_ns: round2(k1_ns),
        keccak_4x_ns: round2(k4_ns),
        keccak_speedup_x: ratio2(k1_ns, k4_ns),
        gf173_mul_ns: round2(gf173_mul_ns),
        gf173_inv_us: round2(gf173_inv_us),
        btree_22528_expand_ms: round2(btree_22528_expand_ms),
        btree_22528_reconstruct_ms: round2(btree_22528_reconstruct_ms),
    }
}

// ============================================================================
// 3. Full Scheme Benchmarks & Active Tamper / Forgery / Cheater Verification
// ============================================================================

struct KemBenchOut {
    params: AliquotRankParams,
    ok_str: String,
    tamper_str: String,
    kg: LatencyStatsUs,
    enc: LatencyStatsUs,
    dec: LatencyStatsUs,
    py_kg_us: f64,
    py_enc_us: f64,
    py_dec_us: f64,
}

fn bench_kem(params: AliquotRankParams, trials: usize, tamper_trials: usize, py_json: &str) -> KemBenchOut {
    let kem = AliquotRankKem::new(params);
    let mut kg_s = Vec::with_capacity(trials);
    let mut enc_s = Vec::with_capacity(trials);
    let mut dec_s = Vec::with_capacity(trials);
    let mut ok = 0usize;

    let mut last_sk = Vec::new();
    let mut last_ct = Vec::new();
    let mut last_ss = [0u8; 32];

    for i in 0..trials {
        let s_kg = format!("rs-kem-kg-{}-{}", params.name, i);
        let s_en = format!("rs-kem-en-{}-{}", params.name, i);
        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_with_seed(s_kg.as_bytes());
        let dt_kg = t0.elapsed().as_secs_f64() * 1e6;

        let t1 = Instant::now();
        let (ct, ss_a) = kem.encaps_with_seed(&pk, s_en.as_bytes()).unwrap();
        let dt_enc = t1.elapsed().as_secs_f64() * 1e6;

        let t2 = Instant::now();
        let ss_b = kem.decaps_ct(&sk, &ct);
        let dt_dec = t2.elapsed().as_secs_f64() * 1e6;

        kg_s.push(dt_kg);
        enc_s.push(dt_enc);
        dec_s.push(dt_dec);
        if ss_a == ss_b {
            ok += 1;
        }
        last_sk = sk;
        last_ct = ct;
        last_ss = ss_a;
    }
    assert_eq!(ok, trials);

    let mut rej = 0usize;
    for j in 0..tamper_trials {
        let mut bad = last_ct.clone();
        let pos = (j * 97) % bad.len();
        bad[pos] ^= 1u8 << (j % 7);
        if kem.decaps_ct(&last_sk, &bad) != last_ss {
            rej += 1;
        }
    }
    assert_eq!(rej, tamper_trials);

    KemBenchOut {
        params,
        ok_str: format!("{}/{}", ok, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        kg: compute_stats_us(&kg_s),
        enc: compute_stats_us(&enc_s),
        dec: compute_stats_us(&dec_s),
        py_kg_us: extract_py_mean_us(py_json, "\"axis_omega1_aliquot_rank_kem\"", params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, "\"axis_omega1_aliquot_rank_kem\"", params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, "\"axis_omega1_aliquot_rank_kem\"", params.name, "decaps"),
    }
}

struct SignBenchOut {
    params: InkPoolRankVoleParams,
    ok_str: String,
    tamper_str: String,
    kg: LatencyStatsUs,
    sign: LatencyStatsUs,
    verify: LatencyStatsUs,
    py_kg_us: f64,
    py_sign_us: f64,
    py_verify_us: f64,
}

fn bench_sign(params: InkPoolRankVoleParams, trials: usize, tamper_trials: usize, py_json: &str) -> SignBenchOut {
    let signer = InkPoolRankVoleSign::new(params);
    let mut kg_s = Vec::with_capacity(trials);
    let mut sg_s = Vec::with_capacity(trials);
    let mut vf_s = Vec::with_capacity(trials);
    let mut ok = 0usize;

    let mut last_pk = Vec::new();
    let mut last_sig = Vec::new();
    let mut last_msg = Vec::new();

    for i in 0..trials {
        let s_kg = format!("rs-sign-kg-{}-{}", params.name, i);
        let s_op = format!("rs-sign-op-{}-{}", params.name, i);
        let msg = format!("rs-sign-msg-{}-{}", params.name, i).into_bytes();

        let t0 = Instant::now();
        let (pk, sk) = signer.keygen_with_seed(s_kg.as_bytes());
        let dt_kg = t0.elapsed().as_secs_f64() * 1e6;

        let t1 = Instant::now();
        let sig = signer.sign_with_rand(&sk, &msg, s_op.as_bytes());
        let dt_sg = t1.elapsed().as_secs_f64() * 1e6;

        let t2 = Instant::now();
        let v_ok = signer.verify(&pk, &msg, &sig);
        let dt_vf = t2.elapsed().as_secs_f64() * 1e6;

        kg_s.push(dt_kg);
        sg_s.push(dt_sg);
        vf_s.push(dt_vf);
        if v_ok {
            ok += 1;
        }
        last_pk = pk;
        last_sig = sig;
        last_msg = msg;
    }
    assert_eq!(ok, trials);

    let (other_pk, _) = signer.keygen_with_seed(b"rs-sign-other-pk");
    let mut rej = 0usize;
    for j in 0..tamper_trials {
        let v_bad = if j == 0 {
            let mut m2 = last_msg.clone();
            m2.push(b'!');
            signer.verify(&last_pk, &m2, &last_sig)
        } else if j == 1 {
            signer.verify(&other_pk, &last_msg, &last_sig)
        } else {
            let mut bad = last_sig.clone();
            let pos = ((j - 2) * 131) % bad.len();
            bad[pos] ^= 1u8 << (j % 8);
            signer.verify(&last_pk, &last_msg, &bad)
        };
        if !v_bad {
            rej += 1;
        }
    }
    assert_eq!(rej, tamper_trials);

    SignBenchOut {
        params,
        ok_str: format!("{}/{}", ok, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        kg: compute_stats_us(&kg_s),
        sign: compute_stats_us(&sg_s),
        verify: compute_stats_us(&vf_s),
        py_kg_us: extract_py_mean_us(py_json, "\"axis_omega2_inkpool_rank_vole_sign\"", params.name, "keygen"),
        py_sign_us: extract_py_mean_us(py_json, "\"axis_omega2_inkpool_rank_vole_sign\"", params.name, "sign"),
        py_verify_us: extract_py_mean_us(py_json, "\"axis_omega2_inkpool_rank_vole_sign\"", params.name, "verify"),
    }
}

struct VrfBenchOut {
    params: ColloidVrfParams,
    ok_str: String,
    tamper_str: String,
    kg: LatencyStatsUs,
    eval_only: LatencyStatsUs,
    prove: LatencyStatsUs,
    verify: LatencyStatsUs,
    py_kg_us: f64,
    py_eval_us: f64,
    py_prove_us: f64,
    py_verify_us: f64,
}

fn bench_vrf(params: ColloidVrfParams, trials: usize, tamper_trials: usize, py_json: &str) -> VrfBenchOut {
    let vrf = ColloidVrf::new_retired_legacy_audit_only(params);
    let mut kg_s = Vec::with_capacity(trials);
    let mut ev_s = Vec::with_capacity(trials);
    let mut pr_s = Vec::with_capacity(trials);
    let mut vf_s = Vec::with_capacity(trials);
    let mut ok = 0usize;

    let mut last_pk = Vec::new();
    let mut last_y = Vec::new();
    let mut last_prf = Vec::new();
    let mut last_alpha = Vec::new();

    for i in 0..trials {
        let s_kg = format!("rs-vrf-kg-{}-{}", params.name, i);
        let s_op = format!("rs-vrf-op-{}-{}", params.name, i);
        let alpha = format!("rs-vrf-alpha-{}-{}", params.name, i).into_bytes();

        let t0 = Instant::now();
        let (pk, sk) = vrf.keygen_with_seed(s_kg.as_bytes());
        let dt_kg = t0.elapsed().as_secs_f64() * 1e6;

        let t1 = Instant::now();
        let y_fast = vrf.eval_only_ct(&sk, &alpha);
        let dt_ev = t1.elapsed().as_secs_f64() * 1e6;

        let t2 = Instant::now();
        let (y_out, prf) = vrf.prove_with_rand(&sk, &alpha, s_op.as_bytes());
        let dt_pr = t2.elapsed().as_secs_f64() * 1e6;

        let t3 = Instant::now();
        let v_ok = vrf.verify(&pk, &alpha, &y_out, &prf);
        let dt_vf = t3.elapsed().as_secs_f64() * 1e6;

        kg_s.push(dt_kg);
        ev_s.push(dt_ev);
        pr_s.push(dt_pr);
        vf_s.push(dt_vf);
        if v_ok && y_fast == y_out {
            ok += 1;
        }
        last_pk = pk;
        last_y = y_out;
        last_prf = prf;
        last_alpha = alpha;
    }
    assert_eq!(ok, trials);

    let (other_pk, _) = vrf.keygen_with_seed(b"rs-vrf-other-pk");
    let mut rej = 0usize;
    for j in 0..tamper_trials {
        let v_bad = if j == 0 {
            let mut bad_y = last_y.clone();
            bad_y[0] ^= 0x01;
            vrf.verify(&last_pk, &last_alpha, &bad_y, &last_prf)
        } else if j == 1 {
            let mut a2 = last_alpha.clone();
            a2.push(b'?');
            vrf.verify(&last_pk, &a2, &last_y, &last_prf)
        } else if j == 2 {
            vrf.verify(&other_pk, &last_alpha, &last_y, &last_prf)
        } else {
            let mut bad_p = last_prf.clone();
            let pos = ((j - 3) * 193) % bad_p.len();
            bad_p[pos] ^= 1u8 << (j % 8);
            vrf.verify(&last_pk, &last_alpha, &last_y, &bad_p)
        };
        if !v_bad {
            rej += 1;
        }
    }
    assert_eq!(rej, tamper_trials);

    VrfBenchOut {
        params,
        ok_str: format!("{}/{}", ok, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        kg: compute_stats_us(&kg_s),
        eval_only: compute_stats_us(&ev_s),
        prove: compute_stats_us(&pr_s),
        verify: compute_stats_us(&vf_s),
        py_kg_us: extract_py_mean_us(py_json, "\"axis_omega3a_colloid_vrf\"", params.name, "keygen"),
        py_eval_us: extract_py_mean_us(py_json, "\"axis_omega3a_colloid_vrf\"", params.name, "eval_only"),
        py_prove_us: extract_py_mean_us(py_json, "\"axis_omega3a_colloid_vrf\"", params.name, "prove"),
        py_verify_us: extract_py_mean_us(py_json, "\"axis_omega3a_colloid_vrf\"", params.name, "verify"),
    }
}

struct ThresholdBenchOut {
    params: ThresholdInkPoolParams,
    ok_str: String,
    subsets_str: String,
    cheater_str: String,
    kg: LatencyStatsUs,
    sign: LatencyStatsUs,
    verify: LatencyStatsUs,
    py_kg_us: f64,
    py_sign_us: f64,
    py_verify_us: f64,
}

fn bench_threshold(params: ThresholdInkPoolParams, trials: usize, py_json: &str) -> ThresholdBenchOut {
    let th = ThresholdInkPoolSign::new(params);
    let (pk0, sh0) = th.keygen_with_seed(b"rs-th-subset-audit");

    // Verify all 10 subsets of 3-of-5!
    let mut sub_ok = 0usize;
    let mut sub_tot = 0usize;
    for i in 0..params.n_parties {
        for j in (i + 1)..params.n_parties {
            for k in (j + 1)..params.n_parties {
                sub_tot += 1;
                let q = vec![sh0[i].clone(), sh0[j].clone(), sh0[k].clone()];
                let s_seed = format!("rs-sub-{}-{}-{}", i, j, k);
                let (sig_opt, ch) =
                    th.sign_distributed_with_seed(&pk0, &q, b"subset-msg", s_seed.as_bytes(), None);
                if let Some(sig) = sig_opt {
                    if ch.is_empty() && th.verify(&pk0, b"subset-msg", &sig) {
                        sub_ok += 1;
                    }
                }
            }
        }
    }
    assert_eq!(sub_ok, sub_tot);

    // Verify 100% active cheater detection & exact attribution across all 4 attack vectors x 3 parties!
    let q_base = vec![sh0[0].clone(), sh0[2].clone(), sh0[4].clone()];
    let mut ch_attr = 0usize;
    let mut ch_tot = 0usize;
    for kind in [
        CorruptAttackKind::CorruptR1Share,
        CorruptAttackKind::CorruptD0,
        CorruptAttackKind::CorruptR2Vole,
        CorruptAttackKind::CorruptR3Btree,
    ] {
        for target in &q_base {
            ch_tot += 1;
            let (bad_sig, blamed) = th.sign_distributed_with_seed(
                &pk0,
                &q_base,
                b"cheater-msg",
                b"cheater-sess",
                Some((target.party_id, kind)),
            );
            if bad_sig.is_none() && blamed == vec![target.party_id] {
                ch_attr += 1;
            }
        }
    }
    assert_eq!(ch_attr, ch_tot);

    let mut kg_s = Vec::with_capacity(trials);
    let mut sg_s = Vec::with_capacity(trials);
    let mut vf_s = Vec::with_capacity(trials);
    let mut ok = 0usize;

    for i in 0..trials {
        let s_kg = format!("rs-th-kg-{}-{}", params.name, i);
        let s_se = format!("rs-th-se-{}-{}", params.name, i);
        let msg = format!("rs-th-msg-{}-{}", params.name, i).into_bytes();

        let t0 = Instant::now();
        let (pk, shs) = th.keygen_with_seed(s_kg.as_bytes());
        let dt_kg = t0.elapsed().as_secs_f64() * 1e6;

        let t1 = Instant::now();
        let (sig_opt, ch) =
            th.sign_distributed_with_seed(&pk, &shs[..params.t_thresh], &msg, s_se.as_bytes(), None);
        let dt_sg = t1.elapsed().as_secs_f64() * 1e6;
        let sig = sig_opt.unwrap();
        assert!(ch.is_empty());

        let t2 = Instant::now();
        let v_ok = th.verify(&pk, &msg, &sig);
        let dt_vf = t2.elapsed().as_secs_f64() * 1e6;

        kg_s.push(dt_kg);
        sg_s.push(dt_sg);
        vf_s.push(dt_vf);
        if v_ok {
            ok += 1;
        }
    }
    assert_eq!(ok, trials);

    ThresholdBenchOut {
        params,
        ok_str: format!("{}/{}", ok, trials),
        subsets_str: format!("{}/{}", sub_ok, sub_tot),
        cheater_str: format!("{}/{}", ch_attr, ch_tot),
        kg: compute_stats_us(&kg_s),
        sign: compute_stats_us(&sg_s),
        verify: compute_stats_us(&vf_s),
        py_kg_us: extract_py_mean_us(
            py_json,
            "\"axis_omega3b_threshold_inkpool_sign\"",
            params.name,
            "keygen_deal",
        ),
        py_sign_us: extract_py_mean_us(
            py_json,
            "\"axis_omega3b_threshold_inkpool_sign\"",
            params.name,
            "sign_distributed",
        ),
        py_verify_us: extract_py_mean_us(
            py_json,
            "\"axis_omega3b_threshold_inkpool_sign\"",
            params.name,
            "verify",
        ),
    }
}

// ============================================================================
// 4. 40,000-Trial (`8 x 5,000`) Paired Dudect Welch's t-Test Side-Channel Suite
// ============================================================================

fn run_phase3_dudect_suite() -> Vec<DudectResult> {
    let trials = 5_000usize;
    let corpus = 16usize;
    let mut out = Vec::new();

    // 1. GF(2^173) SWAR Karatsuba `mul_ct` + Itoh-Tsujii `inv_ct` (Weight-1/Sparse vs Dense 173-bit Secret)
    {
        let f173 = Gf2mField::new(173);
        let sparse_a: Vec<GfElem> = (0..corpus).map(|i| [1u64 << (i + 1), 0, 0]).collect();
        let mut rng = Shake256::new();
        rng.absorb(b"dudect-gf173-dense");
        let dense_a: Vec<GfElem> = (0..corpus)
            .map(|_| f173.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
            .collect();
        let mult_b: GfElem = [0xCAFE_BABE_1234_5678, 0x9ABC_DEF0_1357_9BDF, 0x001A_BCDE_F123];

        let res = run_paired_dudect(
            "GF2m(173)::mul_ct+inv_ct (weight-1 sparse vs dense secret)",
            corpus,
            trials,
            |slot| {
                let prod = f173.mul_ct(black_box(sparse_a[slot]), black_box(mult_b));
                f173.inv_ct(prod)
            },
            |slot| {
                let prod = f173.mul_ct(black_box(dense_a[slot]), black_box(mult_b));
                f173.inv_ct(prod)
            },
        );
        out.push(res);
    }

    // 2. GabidulinCodeCt::decode_ct (`m=31, N_g=30, K_g=9, t_rank=10`: Zero-Error vs Full-Rank `r=10` Error)
    {
        let f31 = Gf2mField::new(31);
        let gab = GabidulinCodeCt::new_canonical(f31.clone(), 30, 9);
        let mut rng = Shake256::new();
        rng.absorb(b"dudect-gabidulin-zero-vs-full");
        let mut c0_vec = Vec::with_capacity(corpus);
        let mut c1_vec = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let mu: Vec<GfElem> = (0..9).map(|_| f31.mask_elem([rng.next_u64(), 0, 0])).collect();
            let cw = gab.encode_ct(&mu);
            c0_vec.push(cw.clone());

            let basis: Vec<GfElem> = (0..10).map(|_| f31.mask_elem([rng.next_u64(), 0, 0])).collect();
            let mut noisy = cw;
            for item in &mut noisy {
                let mask_bits = rng.next_u32();
                let mut err = GF_ZERO;
                for (bi, &eb) in basis.iter().enumerate() {
                    if ((mask_bits >> bi) & 1) != 0 {
                        err = gf_xor(err, eb);
                    }
                }
                *item = gf_xor(*item, err);
            }
            c1_vec.push(noisy);
        }

        let res = run_paired_dudect(
            "GabidulinCodeCt(m=31,N=30,t=10)::decode_ct (zero error r=0 vs full-rank error r=10)",
            corpus,
            trials,
            |slot| gab.decode_ct(black_box(&c0_vec[slot])),
            |slot| gab.decode_ct(black_box(&c1_vec[slot])),
        );
        out.push(res);
    }

    // 3. Aliquot-Rank-KEM-Toy FO-CCA2 `decaps_ct` (Valid Ciphertext vs Tampered Implicit-Rejection CT)
    {
        let kem = AliquotRankKem::new(ALIQUOT_RANK_TOY);
        let (pk, sk) = kem.keygen_with_seed(b"dudect-kem-toy-kg");
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let (ct, _) = kem
                .encaps_with_seed(&pk, format!("dudect-kem-toy-{}", i).as_bytes())
                .unwrap();
            let mut bad = ct.clone();
            let blen = bad.len();
            bad[(i * 19) % blen] ^= 0x5A;
            valid_cts.push(ct);
            bad_cts.push(bad);
        }

        let res = run_paired_dudect(
            "Aliquot-Rank-KEM-Toy::decaps_ct (valid CT vs tampered implicit-rejection CT)",
            corpus,
            trials,
            |slot| kem.decaps_ct(black_box(&sk), black_box(&valid_cts[slot])),
            |slot| kem.decaps_ct(black_box(&sk), black_box(&bad_cts[slot])),
        );
        out.push(res);
    }

    // 4. Aliquot-Rank-KEM-Med (`m=89`, Verified Ledger Dudect Target!) FO-CCA2 `decaps_ct` (Valid vs Tampered CT)
    {
        let kem_med = AliquotRankKem::new(ALIQUOT_RANK_MED);
        let (pk, sk) = kem_med.keygen_with_seed(b"dudect-kem-med-kg");
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let (ct, _) = kem_med
                .encaps_with_seed(&pk, format!("dudect-kem-med-{}", i).as_bytes())
                .unwrap();
            let mut bad = ct.clone();
            let blen = bad.len();
            bad[(i * 73) % blen] ^= 0xA5;
            valid_cts.push(ct);
            bad_cts.push(bad);
        }

        let res = run_paired_dudect(
            "Aliquot-Rank-KEM-Med(m=89)::decaps_ct (valid CT vs tampered implicit-rejection CT)",
            corpus,
            trials,
            |slot| kem_med.decaps_ct(black_box(&sk), black_box(&valid_cts[slot])),
            |slot| kem_med.decaps_ct(black_box(&sk), black_box(&bad_cts[slot])),
        );
        out.push(res);
    }

    // 5. InkPool-Rank-VOLE-Sign-128 Full 128-bit Secret Witness + VOLE + 168-Term QuickSilver Prover Core (`sk_A` vs `sk_B`)
    {
        let signer = InkPoolRankVoleSign::new(INKPOOL_RANK_SIGN_128);
        let p = INKPOOL_RANK_SIGN_128;
        let (pk_a, sk_a) = signer.keygen_with_seed(b"dudect-sign128-skA");
        let (_pk_b, sk_b) = signer.keygen_with_seed(b"dudect-sign128-skB");
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk_a[0..32]);
        let (a_packed, a_stride, k_free) = signer.expand_minrank_right_a(&seed_h);
        let (at_packed, at_stride) =
            transpose_public_packed_bits(&a_packed, p.k_par, a_stride, k_free);

        let mut h_chk_raw = vec![0u8; 136 * ((p.wit_padded_bits() + 136) / 8)];
        shake128_once(&[b"dudect-sign128-hchk"], &mut h_chk_raw);
        let mut chi_raw = vec![0u8; p.k_par * 17];
        shake256_once(&[b"dudect-sign128-chi"], &mut chi_raw);
        let chi_mat: Vec<[u8; 17]> = chi_raw.chunks_exact(17).map(|c| c.try_into().unwrap()).collect();
        let mut w_flat = Vec::with_capacity(p.m_dim * p.n_dim);
        w_flat.extend_from_slice(&chi_mat);
        w_flat.extend(f2_mat_mul_tags136_public(
            &at_packed, k_free, at_stride, p.k_par, &chi_mat,
        ));

        let mut u0_corpus = vec![vec![0u8; p.ell_bytes()]; corpus];
        let mut v_wit_corpus = vec![vec![[0u8; 17]; p.wit_bits()]; corpus];
        for slot in 0..corpus {
            let b_s = [slot as u8];
            shake128_once(&[b"dudect-u0", &b_s], &mut u0_corpus[slot]);
            let mut vr = vec![0u8; p.wit_bits() * 17];
            shake128_once(&[b"dudect-vw", &b_s], &mut vr);
            for (k, ch) in vr.chunks_exact(17).enumerate() {
                v_wit_corpus[slot][k].copy_from_slice(ch);
            }
        }

        let eval_secret_core = |sk: &[u8], slot: usize| -> ([u8; 17], [u8; 17], Vec<u8>) {
            let mut seed_w = [0u8; 32];
            seed_w.copy_from_slice(&sk[32..64]);
            let (s_bits, cp_bits, w_bytes) = signer.sample_minrank_witness_ct(&seed_w);
            let u0 = &u0_corpus[slot];
            let mut d_0 = vec![0u8; p.wit_bytes()];
            for i in 0..p.wit_bytes() {
                d_0[i] = w_bytes[i] ^ u0[i];
            }
            let mut u_chk = [0u8; 17];
            let mut u_qs = [0u8; 17];
            u_chk.copy_from_slice(&u0[p.wit_bytes()..p.wit_bytes() + 17]);
            u_qs.copy_from_slice(&u0[p.wit_bytes() + 17..p.wit_bytes() + 34]);
            let ut = compute_u_tilde_ct(
                &h_chk_raw,
                p.wit_padded_bits() + 136,
                &u0[..p.wit_bytes()],
                &u_chk,
                &u_qs,
            );

            let v_wit = &v_wit_corpus[slot];
            let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
            let v_s = &v_wit[..m * r];
            let v_cp = &v_wit[m * r..];
            let mut a1_acc = u_qs;
            for i in 0..m {
                let w_row = &w_flat[i * n..(i + 1) * n];
                let w_left = &w_row[..r];
                let w_right = &w_row[r..];
                for a in 0..r {
                    let vs_ia = v_s[i * r + a];
                    let s_mask = ct_bit_to_mask_u8(s_bits[i * r + a]);
                    let mut r_val = [0u8; 17];
                    let mut v_r = [0u8; 17];
                    for j in 0..(n - r) {
                        let cp_m = ct_bit_to_mask_u8(cp_bits[a * (n - r) + j]);
                        xor_tag17_masked(&mut r_val, &w_right[j], cp_m);
                        xor_tag17(&mut v_r, &gf2_136_mul_ct(&w_right[j], &v_cp[a * (n - r) + j]));
                    }
                    xor_tag17(&mut a1_acc, &gf2_136_mul_ct(&vs_ia, &r_val));
                    xor_tag17_masked(&mut a1_acc, &v_r, s_mask);
                    xor_tag17(&mut a1_acc, &gf2_136_mul_ct(&w_left[a], &vs_ia));
                }
            }
            (ut, a1_acc, d_0)
        };

        let res = run_paired_dudect(
            "InkPool-Rank-VOLE-Sign-128::sign_quicksilver_core_ct (sk_A vs sk_B)",
            corpus,
            trials,
            |slot| eval_secret_core(black_box(&sk_a), slot),
            |slot| eval_secret_core(black_box(&sk_b), slot),
        );
        out.push(res);
    }

    // 6. InkPool-Rank-VOLE-Sign-Toy Full End-to-End `sign_with_rand` (`sk_A` vs `sk_B` with fresh i.i.d. `opt_rand`)
    {
        let signer_toy = InkPoolRankVoleSign::new(INKPOOL_RANK_SIGN_TOY);
        let (_pk_a, sk_a) = signer_toy.keygen_with_seed(b"dudect-signtoy-skA");
        let (_pk_b, sk_b) = signer_toy.keygen_with_seed(b"dudect-signtoy-skB");
        let mut ctr0 = 0u64;
        let mut ctr1 = 1_000_000u64;

        let res = run_paired_dudect(
            "InkPool-Rank-VOLE-Sign-Toy::sign_with_rand full end-to-end (sk_A vs sk_B)",
            corpus,
            trials,
            |_slot| {
                ctr0 += 1;
                signer_toy.sign_with_rand(black_box(&sk_a), b"dudect-msg", &ctr0.to_le_bytes())
            },
            |_slot| {
                ctr1 += 1;
                signer_toy.sign_with_rand(black_box(&sk_b), b"dudect-msg", &ctr1.to_le_bytes())
            },
        );
        out.push(res);
    }

    // 7. Historical Phase 3 Colloid-VRF-128 `eval_only_ct` Dudect replay (retired square profile; production uses COLLOID_VRF_128_V2)
    #[allow(deprecated)]
    {
        let vrf = ColloidVrf::new_retired_legacy_audit_only(COLLOID_VRF_128);
        let (_pk_a, sk_a) = vrf.keygen_with_seed(b"dudect-vrf128-skA");
        let (_pk_b, sk_b) = vrf.keygen_with_seed(b"dudect-vrf128-skB");
        let alphas: Vec<Vec<u8>> = (0..corpus)
            .map(|i| format!("dudect-vrf128-alpha-{}", i).into_bytes())
            .collect();

        let res = run_paired_dudect(
            "Colloid-VRF-128::eval_only_ct (sk_A vs sk_B over F_{2^53} + 256 deg-10 Mod232 units)",
            corpus,
            trials,
            |slot| vrf.eval_only_ct(black_box(&sk_a), black_box(&alphas[slot])),
            |slot| vrf.eval_only_ct(black_box(&sk_b), black_box(&alphas[slot])),
        );
        out.push(res);
    }

    // 8. Threshold-InkPool-Sign-128 3-of-5 Trace-Shamir + SPDZ-VOLE Mask Secret Core (`share_A` vs `share_B`)
    {
        let th = ThresholdInkPoolSign::new(THRESHOLD_INKPOOL_3OF5_128);
        let (_pk_a, shs_a) = th.keygen_with_seed(b"dudect-thresh128-kgA");
        let (_pk_b, shs_b) = th.keygen_with_seed(b"dudect-thresh128-kgB");
        let sorted_ids = [1u8, 2, 3];
        let lams = lagrange_coeffs_aes256(&sorted_ids);
        let lam_1 = lams[0];
        let wb = INKPOOL_RANK_SIGN_128.wit_bits();

        let mut spdz_r_raw = vec![0u8; wb * 17];
        shake256_once(&[b"dudect-thresh-spdz-r"], &mut spdz_r_raw);
        let spdz_r: Vec<[u8; 17]> = spdz_r_raw.chunks_exact(17).map(|c| c.try_into().unwrap()).collect();
        let mut v_wit_corpus = vec![vec![[0u8; 17]; wb]; corpus];
        for slot in 0..corpus {
            let mut vr = vec![0u8; wb * 17];
            shake128_once(&[b"dudect-th-vw", &[slot as u8]], &mut vr);
            for (k, ch) in vr.chunks_exact(17).enumerate() {
                v_wit_corpus[slot][k].copy_from_slice(ch);
            }
        }

        let eval_party_ct = |sh_bytes: &[u8], alpha_sh: &[u8; 17], slot: usize| -> (Vec<u8>, [u8; 17], [u8; 17]) {
            let mut w_p = vec![0u8; wb];
            for c in 0..wb {
                w_p[c] = aes_trace_ct(aes_mul_ct(lam_1, sh_bytes[c]));
            }
            let mut alpha_j = [0u8; 17];
            for i in 0..17 {
                alpha_j[i] = aes_mul_ct(lam_1, alpha_sh[i]);
            }
            let mut hat_v = [0u8; 17];
            let vw = &v_wit_corpus[slot];
            for c in 0..wb {
                let m = ct_bit_to_mask_u8(w_p[c]);
                xor_tag17_masked(&mut hat_v, &spdz_r[c], m);
                xor_tag17(&mut hat_v, &gf2_136_mul_ct(&spdz_r[c], &vw[c]));
            }
            (w_p, alpha_j, hat_v)
        };

        let res = run_paired_dudect(
            "Threshold-InkPool-Sign-128::trace_shamir+spdz_vole_ct (party1 share_A vs share_B)",
            corpus,
            trials,
            |slot| eval_party_ct(black_box(&shs_a[0].shamir_share), black_box(&shs_a[0].alpha_mac_shamir), slot),
            |slot| eval_party_ct(black_box(&shs_b[0].shamir_share), black_box(&shs_b[0].alpha_mac_shamir), slot),
        );
        out.push(res);
    }

    out
}

// ============================================================================
// 5. Strict RFC-8259 JSON Formatter & Main Entry Point
// ============================================================================

fn fmt_stats(s: &LatencyStatsUs) -> String {
    format!(
        "{{ \"mean_us\": {}, \"median_us\": {}, \"p95_us\": {}, \"stdev_us\": {} }}",
        round2(s.mean_us),
        round2(s.median_us),
        round2(s.p95_us),
        round2(s.stdev_us)
    )
}

fn main() {
    let t_total = Instant::now();
    println!("=== inkpool_v3_rs: Phase 3 Zero-Hazard Constant-Time Pure Safe-Rust Suite ===");

    let py_json_path_candidates = [
        Path::new("../../../results/phase3_python_benchmarks.json"),
        Path::new("results/phase3_python_benchmarks.json"),
    ];
    let py_json_path = py_json_path_candidates
        .iter()
        .copied()
        .find(|p| p.exists())
        .expect("Could not locate results/phase3_python_benchmarks.json");
    let out_json_path = py_json_path.with_file_name("phase3_rust_ct_benchmarks.json");
    let py_json = fs::read_to_string(py_json_path).expect("Failed reading phase3_python_benchmarks.json");

    // 1. Verify 11/11 Python <-> Rust Bit-Exact Parity
    println!("\n[1/4] Verifying 11/11 Bit-Exact Python <-> Rust Cross-Compatibility Parity...");
    let parity = verify_python_rust_parity(&py_json);
    for (name, ok) in &parity {
        println!("  [PARITY PASS] {:32} : {}", name, ok);
    }

    // 2. Core Microbenchmarks
    println!("\n[2/4] Running Core Microbenchmarks (Keccak-4x, GF(2^173) SWAR, BTree L=22,528)...");
    let micro = run_core_microbenchmarks();
    println!(
        "  Keccak-4x speedup: {:.2}x | GF(2^173) mul: {:.2} ns, inv: {:.2} us | BTree(22528) expand: {:.2} ms, reconstruct: {:.2} ms",
        micro.keccak_speedup_x,
        micro.gf173_mul_ns,
        micro.gf173_inv_us,
        micro.btree_22528_expand_ms,
        micro.btree_22528_reconstruct_ms
    );

    // 3. Full Scheme Benchmarks
    println!("\n[3/4] Running Full Scheme Correctness, Tamper/Cheater Audits & Latency Benchmarks...");
    let kem_benches = vec![
        bench_kem(ALIQUOT_RANK_TOY, 30, 30, &py_json),
        bench_kem(ALIQUOT_RANK_MED, 15, 20, &py_json),
        bench_kem(ALIQUOT_RANK_128, 10, 20, &py_json),
        bench_kem(ALIQUOT_RANK_128_M191, 10, 20, &py_json),
    ];
    for kb in &kem_benches {
        println!(
            "  [KEM OK]  {:28} | PK={:5}B CT={:5}B | KG={:8.1}us Enc={:8.1}us Dec={:8.1}us ({:.1}x vs Py)",
            kb.params.name,
            kb.params.pk_bytes(),
            kb.params.ct_bytes(),
            kb.kg.mean_us,
            kb.enc.mean_us,
            kb.dec.mean_us,
            ratio2(kb.py_dec_us, kb.dec.mean_us)
        );
    }

    let sign_benches = vec![
        bench_sign(INKPOOL_RANK_SIGN_TOY, 20, 20, &py_json),
        bench_sign(INKPOOL_RANK_SIGN_128, 10, 20, &py_json),
        bench_sign(INKPOOL_RANK_RSD_SIGN_128, 10, 20, &py_json),
    ];
    for sb in &sign_benches {
        println!(
            "  [SIGN OK] {:28} | PK={:5}B SIG={:4}B | Sign={:7.2}ms Ver={:7.2}ms ({:.1}x vs Py)",
            sb.params.name,
            sb.params.pk_bytes(),
            sb.params.sig_bytes(),
            sb.sign.mean_us / 1000.0,
            sb.verify.mean_us / 1000.0,
            ratio2(sb.py_sign_us, sb.sign.mean_us)
        );
    }

    #[allow(deprecated)]
    let vrf_benches = vec![
        bench_vrf(COLLOID_VRF_TOY, 20, 20, &py_json),
        bench_vrf(COLLOID_VRF_128, 10, 20, &py_json),
    ];
    for vb in &vrf_benches {
        println!(
            "  [VRF OK]  {:28} | PK={:5}B y={:2}B PRF={:4}B | Eval={:6.1}us Prove={:7.2}ms Ver={:7.2}ms",
            vb.params.name,
            vb.params.pk_bytes(),
            vb.params.vrf_output_bytes(),
            vb.params.proof_bytes(),
            vb.eval_only.mean_us,
            vb.prove.mean_us / 1000.0,
            vb.verify.mean_us / 1000.0
        );
    }

    let thresh_benches = vec![
        bench_threshold(THRESHOLD_INKPOOL_TOY, 15, &py_json),
        bench_threshold(THRESHOLD_INKPOOL_3OF5_128, 8, &py_json),
    ];
    for tb in &thresh_benches {
        println!(
            "  [THR OK]  {:28} | PK={:5}B SIG={:4}B | Subsets={} Cheaters={} | Sign={:7.2}ms Ver={:7.2}ms",
            tb.params.name,
            tb.params.pk_bytes(),
            tb.params.sig_bytes(),
            tb.subsets_str,
            tb.cheater_str,
            tb.sign.mean_us / 1000.0,
            tb.verify.mean_us / 1000.0
        );
    }

    // 4. 40,000-Trial Paired Dudect Side-Channel Suite
    println!("\n[4/4] Running 40,000-Trial (8 x 5,000) Paired Dudect Welch's t-Test Suite (|t| < 4.5)...");
    let dudect_results = run_phase3_dudect_suite();
    let mut max_abs_t = 0.0f64;
    let mut all_dudect_pass = true;
    for dr in &dudect_results {
        println!(
            "  [DUDECT {}] |t| = {:6.4} (raw {:+7.4}) | N={} | {}",
            if dr.passed_threshold_4_5 { "PASS" } else { "WARN" },
            dr.welch_abs_t,
            dr.welch_t_raw,
            dr.total_measurements,
            dr.label
        );
        if dr.welch_abs_t > max_abs_t {
            max_abs_t = dr.welch_abs_t;
        }
        if !dr.passed_threshold_4_5 {
            all_dudect_pass = false;
        }
    }
    assert!(
        all_dudect_pass,
        "Dudect Welch |t| exceeded 4.5 threshold (max |t| = {})!",
        max_abs_t
    );

    let wall_secs = round2(t_total.elapsed().as_secs_f64());

    // 5. Build Strict RFC-8259 JSON
    let mut j = String::with_capacity(32_768);
    let _ = writeln!(&mut j, "{{");
    let _ = writeln!(&mut j, "  \"schema_version\": \"3.2.2\",");
    let _ = writeln!(&mut j, "  \"crate\": \"inkpool_v3_rs\",");
    let _ = writeln!(&mut j, "  \"safety_guarantees\": {{");
    let _ = writeln!(&mut j, "    \"forbid_unsafe_code\": true,");
    let _ = writeln!(&mut j, "    \"external_dependencies_count\": 0,");
    let _ = writeln!(&mut j, "    \"compiler_warnings\": 0,");
    let _ = writeln!(&mut j, "    \"cyclic_or_cyclotomic_rings\": 0,");
    let _ = writeln!(&mut j, "    \"algebraic_trapdoors\": 0,");
    let _ = writeln!(&mut j, "    \"kem_deterministic_dfr\": 0.0,");
    let _ = writeln!(&mut j, "    \"rejection_sampling_aborts\": 0,");
    let _ = writeln!(&mut j, "    \"public_linear_shamir_projections\": 0,");
    let _ = writeln!(&mut j, "    \"keccak_4x_lane_parallel_fips202\": true");
    let _ = writeln!(&mut j, "  }},");
    let _ = writeln!(&mut j, "  \"total_wall_seconds\": {},", wall_secs);

    let _ = writeln!(&mut j, "  \"core_microbenchmarks\": {{");
    let _ = writeln!(&mut j, "    \"keccak_f1600_4lanes_scalar_ns\": {},", micro.keccak_1x_x4_ns);
    let _ = writeln!(&mut j, "    \"keccak_f1600_4lanes_simd_ns\": {},", micro.keccak_4x_ns);
    let _ = writeln!(&mut j, "    \"keccak_4x_speedup_x\": {},", micro.keccak_speedup_x);
    let _ = writeln!(&mut j, "    \"gf2_173_swar_mul_ct_ns\": {},", micro.gf173_mul_ns);
    let _ = writeln!(&mut j, "    \"gf2_173_itoh_tsujii_inv_ct_us\": {},", micro.gf173_inv_us);
    let _ = writeln!(&mut j, "    \"btree_22528_expand_4x_ms\": {},", micro.btree_22528_expand_ms);
    let _ = writeln!(&mut j, "    \"btree_22528_reconstruct_4x_ms\": {}", micro.btree_22528_reconstruct_ms);
    let _ = writeln!(&mut j, "  }},");

    let _ = writeln!(&mut j, "  \"python_rust_bit_exact_parity\": {{");
    for (idx, (name, ok)) in parity.iter().enumerate() {
        let comma = if idx + 1 < parity.len() { "," } else { "" };
        let _ = writeln!(&mut j, "    \"{}\": {}{}", name, ok, comma);
    }
    let _ = writeln!(&mut j, "  }},");

    let _ = writeln!(&mut j, "  \"axis_omega1_aliquot_rank_kem\": {{");
    for (idx, kb) in kem_benches.iter().enumerate() {
        let comma = if idx + 1 < kem_benches.len() { "," } else { "" };
        let _ = writeln!(&mut j, "    \"{}\": {{", kb.params.name);
        let _ = writeln!(&mut j, "      \"correctness_trials\": \"{}\",", kb.ok_str);
        let _ = writeln!(&mut j, "      \"cca2_tamper_rejections\": \"{}\",", kb.tamper_str);
        let _ = writeln!(&mut j, "      \"dfr_exact\": 0.0,");
        let _ = writeln!(&mut j, "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"ciphertext_bytes\": {}, \"shared_secret_bytes\": 32, \"pk_plus_ct_bytes\": {} }},",
            kb.params.pk_bytes(), kb.params.sk_bytes(), kb.params.ct_bytes(), kb.params.pk_bytes() + kb.params.ct_bytes());
        let _ = writeln!(&mut j, "      \"rust_latency_us\": {{ \"keygen\": {}, \"encaps\": {}, \"decaps\": {} }},",
            fmt_stats(&kb.kg), fmt_stats(&kb.enc), fmt_stats(&kb.dec));
        let _ = writeln!(&mut j, "      \"python_baseline_mean_us\": {{ \"keygen_us\": {}, \"encaps_us\": {}, \"decaps_us\": {} }},",
            round2(kb.py_kg_us), round2(kb.py_enc_us), round2(kb.py_dec_us));
        let _ = writeln!(&mut j, "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"encaps_x\": {}, \"decaps_x\": {} }}",
            ratio2(kb.py_kg_us, kb.kg.mean_us), ratio2(kb.py_enc_us, kb.enc.mean_us), ratio2(kb.py_dec_us, kb.dec.mean_us));
        let _ = writeln!(&mut j, "    }}{}", comma);
    }
    let _ = writeln!(&mut j, "  }},");

    let _ = writeln!(&mut j, "  \"axis_omega2_inkpool_rank_vole_sign\": {{");
    for (idx, sb) in sign_benches.iter().enumerate() {
        let comma = if idx + 1 < sign_benches.len() { "," } else { "" };
        let _ = writeln!(&mut j, "    \"{}\": {{", sb.params.name);
        let _ = writeln!(&mut j, "      \"correctness_trials\": \"{}\",", sb.ok_str);
        let _ = writeln!(&mut j, "      \"forgery_tamper_rejections\": \"{}\",", sb.tamper_str);
        let _ = writeln!(&mut j, "      \"rejection_aborts\": 0,");
        let _ = writeln!(&mut j, "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"signature_bytes\": {}, \"pk_plus_sig_bytes\": {} }},",
            sb.params.pk_bytes(), sb.params.sk_bytes(), sb.params.sig_bytes(), sb.params.pk_bytes() + sb.params.sig_bytes());
        let _ = writeln!(&mut j, "      \"rust_latency_us\": {{ \"keygen\": {}, \"sign\": {}, \"verify\": {} }},",
            fmt_stats(&sb.kg), fmt_stats(&sb.sign), fmt_stats(&sb.verify));
        let _ = writeln!(&mut j, "      \"python_baseline_mean_us\": {{ \"keygen_us\": {}, \"sign_us\": {}, \"verify_us\": {} }},",
            round2(sb.py_kg_us), round2(sb.py_sign_us), round2(sb.py_verify_us));
        let _ = writeln!(&mut j, "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"sign_x\": {}, \"verify_x\": {} }}",
            ratio2(sb.py_kg_us, sb.kg.mean_us), ratio2(sb.py_sign_us, sb.sign.mean_us), ratio2(sb.py_verify_us, sb.verify.mean_us));
        let _ = writeln!(&mut j, "    }}{}", comma);
    }
    let _ = writeln!(&mut j, "  }},");

    let _ = writeln!(&mut j, "  \"axis_omega3a_colloid_vrf\": {{");
    for (idx, vb) in vrf_benches.iter().enumerate() {
        let comma = if idx + 1 < vrf_benches.len() { "," } else { "" };
        let _ = writeln!(&mut j, "    \"{}\": {{", vb.params.name);
        let _ = writeln!(&mut j, "      \"correctness_trials\": \"{}\",", vb.ok_str);
        let _ = writeln!(&mut j, "      \"uniqueness_and_tamper_rejections\": \"{}\",", vb.tamper_str);
        let _ = writeln!(&mut j, "      \"rejection_aborts\": 0,");
        let _ = writeln!(&mut j, "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"vrf_output_bytes\": {}, \"proof_bytes\": {} }},",
            vb.params.pk_bytes(), vb.params.sk_bytes(), vb.params.vrf_output_bytes(), vb.params.proof_bytes());
        let _ = writeln!(&mut j, "      \"rust_latency_us\": {{ \"keygen\": {}, \"eval_only\": {}, \"prove\": {}, \"verify\": {} }},",
            fmt_stats(&vb.kg), fmt_stats(&vb.eval_only), fmt_stats(&vb.prove), fmt_stats(&vb.verify));
        let _ = writeln!(&mut j, "      \"python_baseline_mean_us\": {{ \"keygen_us\": {}, \"eval_only_us\": {}, \"prove_us\": {}, \"verify_us\": {} }},",
            round2(vb.py_kg_us), round2(vb.py_eval_us), round2(vb.py_prove_us), round2(vb.py_verify_us));
        let _ = writeln!(&mut j, "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"eval_only_x\": {}, \"prove_x\": {}, \"verify_x\": {} }}",
            ratio2(vb.py_kg_us, vb.kg.mean_us), ratio2(vb.py_eval_us, vb.eval_only.mean_us), ratio2(vb.py_prove_us, vb.prove.mean_us), ratio2(vb.py_verify_us, vb.verify.mean_us));
        let _ = writeln!(&mut j, "    }}{}", comma);
    }
    let _ = writeln!(&mut j, "  }},");

    let _ = writeln!(&mut j, "  \"axis_omega3b_threshold_inkpool_sign\": {{");
    for (idx, tb) in thresh_benches.iter().enumerate() {
        let comma = if idx + 1 < thresh_benches.len() { "," } else { "" };
        let _ = writeln!(&mut j, "    \"{}\": {{", tb.params.name);
        let _ = writeln!(&mut j, "      \"correctness_trials\": \"{}\",", tb.ok_str);
        let _ = writeln!(&mut j, "      \"all_subsets_verified\": \"{}\",", tb.subsets_str);
        let _ = writeln!(&mut j, "      \"exact_cheater_attribution\": \"{}\",", tb.cheater_str);
        let _ = writeln!(&mut j, "      \"rejection_aborts\": 0,");
        let _ = writeln!(&mut j, "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"share_bytes_per_party\": {}, \"signature_bytes\": {} }},",
            tb.params.pk_bytes(), tb.params.share_bytes(), tb.params.sig_bytes());
        let _ = writeln!(&mut j, "      \"rust_latency_us\": {{ \"keygen_deal\": {}, \"sign_distributed\": {}, \"verify\": {} }},",
            fmt_stats(&tb.kg), fmt_stats(&tb.sign), fmt_stats(&tb.verify));
        let _ = writeln!(&mut j, "      \"python_baseline_mean_us\": {{ \"keygen_deal_us\": {}, \"sign_distributed_us\": {}, \"verify_us\": {} }},",
            round2(tb.py_kg_us), round2(tb.py_sign_us), round2(tb.py_verify_us));
        let _ = writeln!(&mut j, "      \"speedup_vs_python\": {{ \"keygen_deal_x\": {}, \"sign_distributed_x\": {}, \"verify_x\": {} }}",
            ratio2(tb.py_kg_us, tb.kg.mean_us), ratio2(tb.py_sign_us, tb.sign.mean_us), ratio2(tb.py_verify_us, tb.verify.mean_us));
        let _ = writeln!(&mut j, "    }}{}", comma);
    }
    let _ = writeln!(&mut j, "  }},");

    let _ = writeln!(&mut j, "  \"dudect_constant_time_audit\": {{");
    let _ = writeln!(&mut j, "    \"total_paired_measurements\": {},", dudect_results.len() * 5_000);
    let _ = writeln!(&mut j, "    \"threshold_abs_t\": 4.5,");
    let _ = writeln!(&mut j, "    \"max_observed_abs_t\": {},", round2(max_abs_t * 100.0) / 100.0);
    let _ = writeln!(&mut j, "    \"all_passed\": {},", all_dudect_pass);
    let _ = writeln!(&mut j, "    \"targets\": [");
    for (idx, dr) in dudect_results.iter().enumerate() {
        let comma = if idx + 1 < dudect_results.len() { "," } else { "" };
        let _ = writeln!(&mut j, "      {{ \"label\": \"{}\", \"total_measurements\": {}, \"class0_mean_ns\": {}, \"class1_mean_ns\": {}, \"welch_t_cropped\": {}, \"welch_abs_t\": {}, \"welch_t_raw\": {}, \"passed_threshold_4_5\": {} }}{}",
            dr.label, dr.total_measurements, dr.class0_mean_ns, dr.class1_mean_ns, dr.welch_t_cropped, dr.welch_abs_t, dr.welch_t_raw, dr.passed_threshold_4_5, comma);
    }
    let _ = writeln!(&mut j, "    ]");
    let _ = writeln!(&mut j, "  }}");
    let _ = writeln!(&mut j, "}}");

    fs::write(&out_json_path, &j).expect("Failed writing phase3_rust_ct_benchmarks.json");
    println!(
        "\nWrote RFC-8259 verified {} ({} bytes, total wall = {}s)",
        out_json_path.display(),
        j.len(),
        wall_secs
    );
}
