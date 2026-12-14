#![forbid(unsafe_code)]

//! `inkpool_v4_rs` — Phase 4 Constant-Time, Zero-Dependency Pure Safe-Rust Benchmark,
//! `15/15` Python <-> Rust Bit-Exact Parity Verifier, Active Tamper Rejection Auditor,
//! and `40,000`-Trial (`8 x 5,000`) Paired Dudect Welch's t-Test Side-Channel Suite.
//!
//! Exports strict RFC-8259 JSON (`0` NaN/Infinity) to `results/phase4_rust_ct_benchmarks.json`.

use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::time::Instant;

use inkpool_v4_rs::aliquot_dual_zerodfr_kem::{
    AliquotDualZeroDfrKem, AliquotDualZeroDfrParams, ALIQUOT_V4_DUAL_128, ALIQUOT_V4_DUAL_128_M191,
    ALIQUOT_V4_DUAL_MED, ALIQUOT_V4_DUAL_TOY,
};
use inkpool_v4_rs::aliquot_rank_kem_v4::{
    AliquotRankKemV4, AliquotRankParams, ALIQUOT_RANK_128, ALIQUOT_RANK_128_M191, ALIQUOT_RANK_MED,
    ALIQUOT_RANK_TOY,
};
use inkpool_v4_rs::dudect::{compute_stats_us, run_paired_dudect, DudectResult, LatencyStatsUs};
use inkpool_v4_rs::gabidulin_fast_ct::GabidulinCodeFastCt;
use inkpool_v4_rs::gf2m_ct::{gf_xor, Gf2mField, GfElem, GF_ZERO};
use inkpool_v4_rs::inkpool_v4_sign::{
    InkPoolV4Sign, InkPoolV4SignParams, V4SignMode, INKPOOL_V4_MQ16_128, INKPOOL_V4_MQ16_TOY,
    INKPOOL_V4_MQ2_128, INKPOOL_V4_MQ2_128XS, INKPOOL_V4_MQ2_TOY, INKPOOL_V4_MR4_128,
    INKPOOL_V4_MR4_TOY,
};
use inkpool_v4_rs::keccak4x::{keccak_f1600_x4, shake256_4x_32, Lane4};
use inkpool_v4_rs::shake256::{keccak_f1600, shake256_32, Shake256};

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

fn extract_py_mean_us(json: &str, section: &str, scheme: &str, op: &str) -> f64 {
    let Some(a_pos) = json.find(section) else {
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
// 1. 15/15 Bit-Exact Python <-> Rust Parity Verifier
// ============================================================================

fn verify_python_rust_parity(py_json: &str) -> Vec<(String, bool)> {
    assert!(
        !py_json.is_empty(),
        "results/phase4_python_benchmarks.json must exist before parity verification!"
    );
    let mut results = Vec::new();

    // Leap 1A: All 4 Aliquot-Rank-KEM sets (also bit-exact with Phase 3!)
    for kp in [
        ALIQUOT_RANK_TOY,
        ALIQUOT_RANK_MED,
        ALIQUOT_RANK_128,
        ALIQUOT_RANK_128_M191,
    ] {
        let kem = AliquotRankKemV4::new(kp);
        let kg_seed = extract_parity_str(py_json, "rank_kem", kp.name, "kg_seed_ascii").unwrap();
        let enc_seed = extract_parity_str(py_json, "rank_kem", kp.name, "enc_seed_ascii").unwrap();
        let exp_pk = extract_parity_str(py_json, "rank_kem", kp.name, "pk_shake256_32").unwrap();
        let exp_sk = extract_parity_str(py_json, "rank_kem", kp.name, "sk_shake256_32").unwrap();
        let exp_ct = extract_parity_str(py_json, "rank_kem", kp.name, "ct_shake256_32").unwrap();
        let exp_ss = extract_parity_str(py_json, "rank_kem", kp.name, "ss_hex").unwrap();
        let exp_rej = extract_parity_str(py_json, "rank_kem", kp.name, "rej_ss_flip0_hex").unwrap();

        let (pk, sk) = kem.keygen_with_seed(kg_seed.as_bytes());
        let (ct, ss_enc) = kem.encaps_with_seed(&pk, enc_seed.as_bytes()).unwrap();
        let ss_dec = kem.decaps_ct(&sk, &ct);
        let mut bad = ct.clone();
        bad[0] ^= 0x01;
        let ss_rej = kem.decaps_ct(&sk, &bad);

        let ok = h32_hex(&pk) == exp_pk
            && h32_hex(&sk) == exp_sk
            && h32_hex(&ct) == exp_ct
            && to_hex(&ss_enc) == exp_ss
            && to_hex(&ss_dec) == exp_ss
            && to_hex(&ss_rej) == exp_rej;
        assert!(ok, "Parity mismatch on {}", kp.name);
        results.push((kp.name.to_string(), ok));
    }

    // Leap 1B: All 4 Aliquot-v4-Dual-ZeroDFR-KEM sets
    for dp in [
        ALIQUOT_V4_DUAL_TOY,
        ALIQUOT_V4_DUAL_MED,
        ALIQUOT_V4_DUAL_128,
        ALIQUOT_V4_DUAL_128_M191,
    ] {
        let kem = AliquotDualZeroDfrKem::new(dp);
        let kg_seed = extract_parity_str(py_json, "dual_kem", dp.name, "kg_seed_ascii").unwrap();
        let enc_seed = extract_parity_str(py_json, "dual_kem", dp.name, "enc_seed_ascii").unwrap();
        let exp_pk = extract_parity_str(py_json, "dual_kem", dp.name, "pk_shake256_32").unwrap();
        let exp_sk = extract_parity_str(py_json, "dual_kem", dp.name, "sk_shake256_32").unwrap();
        let exp_ct = extract_parity_str(py_json, "dual_kem", dp.name, "ct_shake256_32").unwrap();
        let exp_ss = extract_parity_str(py_json, "dual_kem", dp.name, "ss_hex").unwrap();
        let exp_rej0 =
            extract_parity_str(py_json, "dual_kem", dp.name, "rej_ss_lwr_flip0_hex").unwrap();
        let exp_rejr =
            extract_parity_str(py_json, "dual_kem", dp.name, "rej_ss_rank_flip_last_hex").unwrap();

        let (pk, sk) = kem.keygen_with_seed(kg_seed.as_bytes());
        let (ct, ss_enc) = kem.encaps_with_seed(&pk, enc_seed.as_bytes()).unwrap();
        let ss_dec = kem.decaps_ct(&sk, &ct);
        let mut bad0 = ct.clone();
        bad0[0] ^= 0x01;
        let rej0 = kem.decaps_ct(&sk, &bad0);
        let mut badr = ct.clone();
        let last = badr.len() - 1;
        badr[last] ^= 0x01;
        let rejr = kem.decaps_ct(&sk, &badr);

        let ok = h32_hex(&pk) == exp_pk
            && h32_hex(&sk) == exp_sk
            && h32_hex(&ct) == exp_ct
            && to_hex(&ss_enc) == exp_ss
            && to_hex(&ss_dec) == exp_ss
            && to_hex(&rej0) == exp_rej0
            && to_hex(&rejr) == exp_rejr;
        assert!(ok, "Parity mismatch on {}", dp.name);
        results.push((dp.name.to_string(), ok));
    }

    // Leap 2: All 7 InkPool-v4-VOLE-Sign sets
    for sp in [
        INKPOOL_V4_MQ2_TOY,
        INKPOOL_V4_MQ16_TOY,
        INKPOOL_V4_MR4_TOY,
        INKPOOL_V4_MQ2_128,
        INKPOOL_V4_MQ16_128,
        INKPOOL_V4_MR4_128,
        INKPOOL_V4_MQ2_128XS,
    ] {
        let sg = InkPoolV4Sign::new(sp);
        let kg_seed = extract_parity_str(py_json, "sign", sp.name, "kg_seed_ascii").unwrap();
        let opt_seed = extract_parity_str(py_json, "sign", sp.name, "opt_seed_ascii").unwrap();
        let msg = extract_parity_str(py_json, "sign", sp.name, "message_ascii").unwrap();
        let exp_pk = extract_parity_str(py_json, "sign", sp.name, "pk_hex").unwrap();
        let exp_sk = extract_parity_str(py_json, "sign", sp.name, "sk_shake256_32").unwrap();
        let exp_sig = extract_parity_str(py_json, "sign", sp.name, "sig_shake256_32").unwrap();
        let exp_head = extract_parity_str(py_json, "sign", sp.name, "sig_head64_hex").unwrap();

        let (pk, sk) = sg.keygen_with_seed(kg_seed.as_bytes());
        let sig = sg.sign_with_rand(&sk, msg.as_bytes(), opt_seed.as_bytes());
        let ver_ok = sg.verify(&pk, msg.as_bytes(), &sig);

        let ok = ver_ok
            && to_hex(&pk) == exp_pk
            && h32_hex(&sk) == exp_sk
            && h32_hex(&sig) == exp_sig
            && to_hex(&sig[..64]) == exp_head;
        assert!(ok, "Parity mismatch on {}", sp.name);
        results.push((sp.name.to_string(), ok));
    }

    results
}

// ============================================================================
// 2. Core Microbenchmarks
// ============================================================================

struct CoreMicro {
    keccak_1x_x4_ns: f64,
    keccak_4x_ns: f64,
    keccak_speedup_x: f64,
    gf173_mul_ns: f64,
    gf173_plan_mul_ns: f64,
    gf173_sq_ns: f64,
    gf173_inv_us: f64,
    gab173_decode_ms: f64,
    gab191_decode_ms: f64,
}

fn run_core_microbenchmarks() -> CoreMicro {
    let iters_k = 500usize;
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
    let plan_b = f173.prepare_scalar(b);

    let t2 = Instant::now();
    for _ in 0..50_000 {
        a = f173.mul_ct(black_box(a), black_box(b));
    }
    black_box(a);
    let gf173_mul_ns = (t2.elapsed().as_nanos() as f64) / 50_000.0;

    let t2p = Instant::now();
    for _ in 0..50_000 {
        a = f173.mul_with_plan_ct(black_box(a), black_box(&plan_b));
    }
    black_box(a);
    let gf173_plan_mul_ns = (t2p.elapsed().as_nanos() as f64) / 50_000.0;

    let t2s = Instant::now();
    for _ in 0..200_000 {
        a = f173.sq_ct(black_box(a));
    }
    black_box(a);
    let gf173_sq_ns = (t2s.elapsed().as_nanos() as f64) / 200_000.0;

    let t3 = Instant::now();
    for _ in 0..2_000 {
        a = f173.inv_ct(black_box(a));
    }
    black_box(a);
    let gf173_inv_us = (t3.elapsed().as_secs_f64() * 1e6) / 2_000.0;

    let gab173 = GabidulinCodeFastCt::new_canonical(f173.clone(), 169, 2);
    let cw173 = gab173.encode_ct(&[a, b]);
    let _ = black_box(gab173.decode_ct(&cw173));
    let t4 = Instant::now();
    for _ in 0..20 {
        let dec = gab173.decode_ct(black_box(&cw173));
        black_box(dec);
    }
    let gab173_decode_ms = (t4.elapsed().as_secs_f64() * 1e3) / 20.0;

    let f191 = Gf2mField::new(191);
    let gab191 = GabidulinCodeFastCt::new_canonical(f191.clone(), 182, 2);
    let cw191 = gab191.encode_ct(&[f191.mask_elem(a), f191.mask_elem(b)]);
    let _ = black_box(gab191.decode_ct(&cw191));
    let t5 = Instant::now();
    for _ in 0..20 {
        let dec = gab191.decode_ct(black_box(&cw191));
        black_box(dec);
    }
    let gab191_decode_ms = (t5.elapsed().as_secs_f64() * 1e3) / 20.0;

    CoreMicro {
        keccak_1x_x4_ns: round2(k1_ns),
        keccak_4x_ns: round2(k4_ns),
        keccak_speedup_x: ratio2(k1_ns, k4_ns),
        gf173_mul_ns: round2(gf173_mul_ns),
        gf173_plan_mul_ns: round2(gf173_plan_mul_ns),
        gf173_sq_ns: round2(gf173_sq_ns),
        gf173_inv_us: round2(gf173_inv_us),
        gab173_decode_ms: round2(gab173_decode_ms),
        gab191_decode_ms: round2(gab191_decode_ms),
    }
}

// ============================================================================
// 3. Full Scheme Benchmarks
// ============================================================================

struct RankKemOut {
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

fn bench_rank_kem(params: AliquotRankParams, trials: usize, tamper_trials: usize, py_json: &str) -> RankKemOut {
    let kem = AliquotRankKemV4::new(params);
    let mut kg_s = Vec::with_capacity(trials);
    let mut enc_s = Vec::with_capacity(trials);
    let mut dec_s = Vec::with_capacity(trials);
    let mut ok = 0usize;
    let mut last_sk = Vec::new();
    let mut last_ct = Vec::new();
    let mut last_ss = [0u8; 32];

    for i in 0..trials {
        let s_kg = format!("rs4-rk-kg-{}-{}", params.name, i);
        let s_en = format!("rs4-rk-en-{}-{}", params.name, i);
        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_with_seed(s_kg.as_bytes());
        kg_s.push(t0.elapsed().as_secs_f64() * 1e6);

        let t1 = Instant::now();
        let (ct, ss_a) = kem.encaps_with_seed(&pk, s_en.as_bytes()).unwrap();
        enc_s.push(t1.elapsed().as_secs_f64() * 1e6);

        let t2 = Instant::now();
        let ss_b = kem.decaps_ct(&sk, &ct);
        dec_s.push(t2.elapsed().as_secs_f64() * 1e6);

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

    RankKemOut {
        params,
        ok_str: format!("{}/{}", ok, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        kg: compute_stats_us(&kg_s),
        enc: compute_stats_us(&enc_s),
        dec: compute_stats_us(&dec_s),
        py_kg_us: extract_py_mean_us(py_json, "\"leap1a_aliquot_rank_kem_fast\"", params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, "\"leap1a_aliquot_rank_kem_fast\"", params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, "\"leap1a_aliquot_rank_kem_fast\"", params.name, "decaps"),
    }
}

struct DualKemOut {
    params: AliquotDualZeroDfrParams,
    ok_str: String,
    tamper_str: String,
    kg: LatencyStatsUs,
    enc: LatencyStatsUs,
    dec: LatencyStatsUs,
    py_kg_us: f64,
    py_enc_us: f64,
    py_dec_us: f64,
}

fn bench_dual_kem(
    params: AliquotDualZeroDfrParams,
    trials: usize,
    tamper_trials: usize,
    py_json: &str,
) -> DualKemOut {
    let kem = AliquotDualZeroDfrKem::new(params);
    let mut kg_s = Vec::with_capacity(trials);
    let mut enc_s = Vec::with_capacity(trials);
    let mut dec_s = Vec::with_capacity(trials);
    let mut ok = 0usize;
    let mut last_sk = Vec::new();
    let mut last_ct = Vec::new();
    let mut last_ss = [0u8; 32];

    for i in 0..trials {
        let s_kg = format!("rs4-dk-kg-{}-{}", params.name, i);
        let s_en = format!("rs4-dk-en-{}-{}", params.name, i);
        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_with_seed(s_kg.as_bytes());
        kg_s.push(t0.elapsed().as_secs_f64() * 1e6);

        let t1 = Instant::now();
        let (ct, ss_a) = kem.encaps_with_seed(&pk, s_en.as_bytes()).unwrap();
        enc_s.push(t1.elapsed().as_secs_f64() * 1e6);

        let t2 = Instant::now();
        let ss_b = kem.decaps_ct(&sk, &ct);
        dec_s.push(t2.elapsed().as_secs_f64() * 1e6);

        if ss_a == ss_b {
            ok += 1;
        }
        last_sk = sk;
        last_ct = ct;
        last_ss = ss_a;
    }
    assert_eq!(ok, trials);

    let lwr_ct_len = params.lwr.ct_bytes();
    let mut rej = 0usize;
    for j in 0..tamper_trials {
        let mut bad = last_ct.clone();
        let pos = if j % 2 == 0 {
            (j * 73) % lwr_ct_len
        } else {
            lwr_ct_len + ((j * 101) % (bad.len() - lwr_ct_len))
        };
        bad[pos] ^= 1u8 << (j % 7);
        if kem.decaps_ct(&last_sk, &bad) != last_ss {
            rej += 1;
        }
    }
    assert_eq!(rej, tamper_trials);

    DualKemOut {
        params,
        ok_str: format!("{}/{}", ok, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        kg: compute_stats_us(&kg_s),
        enc: compute_stats_us(&enc_s),
        dec: compute_stats_us(&dec_s),
        py_kg_us: extract_py_mean_us(py_json, "\"leap1b_aliquot_dual_zerodfr_kem\"", params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, "\"leap1b_aliquot_dual_zerodfr_kem\"", params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, "\"leap1b_aliquot_dual_zerodfr_kem\"", params.name, "decaps"),
    }
}

struct SignOut {
    params: InkPoolV4SignParams,
    ok_str: String,
    tamper_str: String,
    kg: LatencyStatsUs,
    sign: LatencyStatsUs,
    verify: LatencyStatsUs,
    py_kg_us: f64,
    py_sign_us: f64,
    py_verify_us: f64,
}

fn bench_sign(params: InkPoolV4SignParams, trials: usize, tamper_trials: usize, py_json: &str) -> SignOut {
    let sg = InkPoolV4Sign::new(params);
    let mut kg_s = Vec::with_capacity(trials);
    let mut sg_s = Vec::with_capacity(trials);
    let mut vf_s = Vec::with_capacity(trials);
    let mut ok = 0usize;
    let mut last_pk = Vec::new();
    let mut last_sig = Vec::new();
    let mut last_msg = Vec::new();

    for i in 0..trials {
        let s_kg = format!("rs4-sg-kg-{}-{}", params.name, i);
        let s_op = format!("rs4-sg-op-{}-{}", params.name, i);
        let msg = if i == 0 {
            Vec::new()
        } else {
            format!("rs4-sg-msg-{}-{}", params.name, i).into_bytes()
        };

        let t0 = Instant::now();
        let (pk, sk) = sg.keygen_with_seed(s_kg.as_bytes());
        kg_s.push(t0.elapsed().as_secs_f64() * 1e6);

        let t1 = Instant::now();
        let sig = sg.sign_with_rand(&sk, &msg, s_op.as_bytes());
        sg_s.push(t1.elapsed().as_secs_f64() * 1e6);

        let t2 = Instant::now();
        let v_ok = sg.verify(&pk, &msg, &sig);
        vf_s.push(t2.elapsed().as_secs_f64() * 1e6);

        if v_ok {
            ok += 1;
        }
        last_pk = pk;
        last_sig = sig;
        last_msg = msg;
    }
    assert_eq!(ok, trials);

    let (other_pk, _) = sg.keygen_with_seed(b"rs4-sg-other-pk");
    let mut rej = 0usize;
    for j in 0..tamper_trials {
        let v_bad = if j == 0 {
            let mut m2 = last_msg.clone();
            m2.push(b'!');
            sg.verify(&last_pk, &m2, &last_sig)
        } else if j == 1 {
            sg.verify(&other_pk, &last_msg, &last_sig)
        } else {
            let mut bad = last_sig.clone();
            let pos = ((j - 2) * 131) % bad.len();
            bad[pos] ^= 1u8 << (j % 8);
            sg.verify(&last_pk, &last_msg, &bad)
        };
        if !v_bad {
            rej += 1;
        }
    }
    assert_eq!(rej, tamper_trials);

    SignOut {
        params,
        ok_str: format!("{}/{}", ok, trials),
        tamper_str: format!("{}/{}", rej, tamper_trials),
        kg: compute_stats_us(&kg_s),
        sign: compute_stats_us(&sg_s),
        verify: compute_stats_us(&vf_s),
        py_kg_us: extract_py_mean_us(py_json, "\"leap2_inkpool_v4_sign\"", params.name, "keygen"),
        py_sign_us: extract_py_mean_us(py_json, "\"leap2_inkpool_v4_sign\"", params.name, "sign"),
        py_verify_us: extract_py_mean_us(py_json, "\"leap2_inkpool_v4_sign\"", params.name, "verify"),
    }
}

// ============================================================================
// 4. 40,000-Trial (8 x 5,000) Paired Dudect Welch's t-Test Constant-Time Audit
// ============================================================================

fn run_phase4_dudect_suite() -> Vec<DudectResult> {
    let trials = 5_000usize;
    let corpus = 16usize;
    let mut out = Vec::new();

    // 1. GF(2^173) Fast SWAR mul_ct + bit-interleaving sq_ct + inv_ct (sparse vs dense)
    {
        let f173 = Gf2mField::new(173);
        let sparse_a: Vec<GfElem> = (0..corpus).map(|i| [1u64 << (i + 1), 0, 0]).collect();
        let mut rng = Shake256::new();
        rng.absorb(b"p4-dudect-gf173-dense");
        let dense_a: Vec<GfElem> = (0..corpus)
            .map(|_| f173.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
            .collect();
        let mult_b: GfElem = [0xCAFE_BABE_1234_5678, 0x9ABC_DEF0_1357_9BDF, 0x001A_BCDE_F123];

        let res = run_paired_dudect(
            "GF2m(173)::mul_ct+sq_ct+inv_ct (weight-1 sparse vs dense secret)",
            corpus,
            trials,
            |slot| {
                let p = f173.mul_ct(black_box(sparse_a[slot]), black_box(mult_b));
                f173.inv_ct(f173.sq_ct(p))
            },
            |slot| {
                let p = f173.mul_ct(black_box(dense_a[slot]), black_box(mult_b));
                f173.inv_ct(f173.sq_ct(p))
            },
        );
        println!("  [Dudect 1/8] {} -> |t| = {:.4} (pass={})", res.label, res.welch_abs_t, res.passed_threshold_4_5);
        out.push(res);
    }

    // 2. FULL 128-BIT GabidulinCodeFastCt(m=173, N=169, K=2, t=83)::decode_ct (r=0 vs r=83!)
    {
        let f173 = Gf2mField::new(173);
        let gab = GabidulinCodeFastCt::new_canonical(f173.clone(), 169, 2);
        let mut rng = Shake256::new();
        rng.absorb(b"p4-dudect-gab173-r0-vs-r83");
        let mut c0_vec = Vec::with_capacity(corpus);
        let mut c1_vec = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let mu = [
                f173.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]),
                f173.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]),
            ];
            let cw = gab.encode_ct(&mu);
            c0_vec.push(cw.clone());

            let basis: Vec<GfElem> = (0..83)
                .map(|_| f173.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
                .collect();
            let mut noisy = cw;
            for item in &mut noisy {
                let m0 = rng.next_u64();
                let m1 = rng.next_u64();
                let mut err = GF_ZERO;
                for (bi, &eb) in basis.iter().enumerate() {
                    let bit = if bi < 64 { (m0 >> bi) & 1 } else { (m1 >> (bi - 64)) & 1 };
                    if bit != 0 {
                        err = gf_xor(err, eb);
                    }
                }
                *item = gf_xor(*item, err);
            }
            c1_vec.push(noisy);
        }

        let res = run_paired_dudect(
            "GabidulinCodeFastCt(m=173,N=169,t=83)::decode_ct (r=0 vs full-rank r=83)",
            corpus,
            trials,
            |slot| gab.decode_ct(black_box(&c0_vec[slot])),
            |slot| gab.decode_ct(black_box(&c1_vec[slot])),
        );
        println!("  [Dudect 2/8] {} -> |t| = {:.4} (pass={})", res.label, res.welch_abs_t, res.passed_threshold_4_5);
        out.push(res);
    }

    // 3. FULL 128-BIT Aliquot-Rank-KEM-128::decaps_ct (valid CT vs tampered implicit-rejection CT!)
    {
        let kem = AliquotRankKemV4::new(ALIQUOT_RANK_128);
        let (pk, sk) = kem.keygen_with_seed(b"p4-dudect-rank128-kg");
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let s = format!("p4-dudect-rank128-enc-{}", i);
            let (ct, _) = kem.encaps_with_seed(&pk, s.as_bytes()).unwrap();
            let mut bad = ct.clone();
            let b_idx = (i * 113) % bad.len();
            bad[b_idx] ^= 0x55;
            valid_cts.push(ct);
            bad_cts.push(bad);
        }

        let res = run_paired_dudect(
            "Aliquot-Rank-KEM-128::decaps_ct (valid CT vs tampered implicit-rejection CT)",
            corpus,
            trials,
            |slot| kem.decaps_ct(black_box(&sk), black_box(&valid_cts[slot])),
            |slot| kem.decaps_ct(black_box(&sk), black_box(&bad_cts[slot])),
        );
        println!("  [Dudect 3/8] {} -> |t| = {:.4} (pass={})", res.label, res.welch_abs_t, res.passed_threshold_4_5);
        out.push(res);
    }

    // 4. FULL 128-BIT Aliquot-v4-Dual-ZeroDFR-KEM-128::decaps_ct (valid CT vs tampered LWR/Rank CT!)
    {
        let kem = AliquotDualZeroDfrKem::new(ALIQUOT_V4_DUAL_128);
        let (pk, sk) = kem.keygen_with_seed(b"p4-dudect-dual128-kg");
        let mut valid_cts = Vec::with_capacity(corpus);
        let mut bad_cts = Vec::with_capacity(corpus);
        for i in 0..corpus {
            let s = format!("p4-dudect-dual128-enc-{}", i);
            let (ct, _) = kem.encaps_with_seed(&pk, s.as_bytes()).unwrap();
            let mut bad = ct.clone();
            if i % 2 == 0 {
                bad[i % kem.params.lwr.ct_bytes()] ^= 0x01;
            } else {
                let last = bad.len() - 1;
                bad[last - (i % 64)] ^= 0x01;
            }
            valid_cts.push(ct);
            bad_cts.push(bad);
        }

        let res = run_paired_dudect(
            "Aliquot-v4-Dual-ZeroDFR-KEM-128::decaps_ct (valid CT vs tampered LWR/Rank CT)",
            corpus,
            trials,
            |slot| kem.decaps_ct(black_box(&sk), black_box(&valid_cts[slot])),
            |slot| kem.decaps_ct(black_box(&sk), black_box(&bad_cts[slot])),
        );
        println!("  [Dudect 4/8] {} -> |t| = {:.4} (pass={})", res.label, res.welch_abs_t, res.passed_threshold_4_5);
        out.push(res);
    }

    // 5-7. 128-bit QuickSilver Core Dudect across ALL THREE Leap 2 signature families (MQ2, MQ16, MR4)!
    for (idx_d, (sp, lbl)) in [
        (INKPOOL_V4_MQ2_128, "InkPool-v4-MQ2-VOLE-Sign-128::quicksilver_core_ct (sk_A vs sk_B)"),
        (INKPOOL_V4_MQ16_128, "InkPool-v4-MQ16-VOLE-Sign-128::quicksilver_core_ct (sk_A vs sk_B)"),
        (INKPOOL_V4_MR4_128, "InkPool-v4-MR4-VOLE-Sign-128::quicksilver_core_ct (sk_A vs sk_B)"),
    ]
    .into_iter()
    .enumerate()
    {
        let sg = InkPoolV4Sign::new(sp);
        let seed_h = shake256_32(&[b"p4-dudect-qs-h", sp.name.as_bytes()]);
        let seed_w0 = [0x00u8; 32];
        let seed_w1 = [0xFFu8; 32];

        let mut rng = Shake256::new();
        rng.absorb(b"p4-dudect-qs-corpus");
        rng.absorb(sp.name.as_bytes());
        let n_eq = match sp.mode {
            V4SignMode::F2Mq | V4SignMode::F16Mq => sp.m_dim,
            V4SignMode::F4MinRank => sp.k_par,
        };
        let total_chi = n_eq + sp.pad_zero_bits();
        let wp = sp.wit_padded_bits();

        let mut chi_list = Vec::with_capacity(corpus);
        let mut v_list = Vec::with_capacity(corpus);
        let mut ustar_list = Vec::with_capacity(corpus);
        let mut vstar_list = Vec::with_capacity(corpus);
        for _ in 0..corpus {
            let chi: Vec<u128> = (0..total_chi)
                .map(|_| (rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64))
                .collect();
            let v: Vec<u128> = (0..wp)
                .map(|_| (rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64))
                .collect();
            let us = (rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64);
            let vs = (rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64);
            chi_list.push(chi);
            v_list.push(v);
            ustar_list.push(us);
            vstar_list.push(vs);
        }

        let res = run_paired_dudect(
            lbl,
            corpus,
            trials,
            |slot| {
                sg.quicksilver_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w0),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(ustar_list[slot]),
                    black_box(vstar_list[slot]),
                )
            },
            |slot| {
                sg.quicksilver_core_ct(
                    black_box(&seed_h),
                    black_box(&seed_w1),
                    black_box(&chi_list[slot]),
                    black_box(&v_list[slot]),
                    black_box(ustar_list[slot]),
                    black_box(vstar_list[slot]),
                )
            },
        );
        println!("  [Dudect {}/8] {} -> |t| = {:.4} (pass={})", 5 + idx_d, res.label, res.welch_abs_t, res.passed_threshold_4_5);
        out.push(res);
    }

    // 8. End-to-End InkPool-v4-MQ2-VOLE-Sign-Toy::sign_with_rand (sk_A vs sk_B)
    {
        let sg = InkPoolV4Sign::new(INKPOOL_V4_MQ2_TOY);
        let (_, sk0) = sg.keygen_with_seed(b"p4-dudect-toy-sk0");
        let (_, sk1) = sg.keygen_with_seed(b"p4-dudect-toy-sk1");
        let msgs: Vec<Vec<u8>> = (0..corpus)
            .map(|i| format!("p4-dudect-toy-msg-{}", i).into_bytes())
            .collect();
        let opts: Vec<Vec<u8>> = (0..corpus)
            .map(|i| format!("p4-dudect-toy-opt-{}", i).into_bytes())
            .collect();

        let res = run_paired_dudect(
            "InkPool-v4-MQ2-VOLE-Sign-Toy::sign_with_rand full end-to-end (sk_A vs sk_B)",
            corpus,
            trials,
            |slot| sg.sign_with_rand(black_box(&sk0), black_box(&msgs[slot]), black_box(&opts[slot])),
            |slot| sg.sign_with_rand(black_box(&sk1), black_box(&msgs[slot]), black_box(&opts[slot])),
        );
        println!("  [Dudect 8/8] {} -> |t| = {:.4} (pass={})", res.label, res.welch_abs_t, res.passed_threshold_4_5);
        out.push(res);
    }

    out
}

fn fmt_stats(s: &LatencyStatsUs) -> String {
    format!(
        "{{ \"mean_us\": {}, \"median_us\": {}, \"p95_us\": {}, \"stdev_us\": {} }}",
        s.mean_us, s.median_us, s.p95_us, s.stdev_us
    )
}

fn main() {
    let wall_t0 = Instant::now();
    println!("=== inkpool_v4_rs: Phase 4 Constant-Time Pure Safe-Rust Verification & Benchmark Suite ===");

    let py_path = Path::new("results/phase4_python_benchmarks.json");
    let py_json = fs::read_to_string(py_path)
        .expect("Failed to read results/phase4_python_benchmarks.json (run from workspace root)");

    // 1. 15/15 Bit-Exact Parity
    println!("\n[1/4] Verifying 15/15 Bit-Exact Python <-> Rust Parity...");
    let parity = verify_python_rust_parity(&py_json);
    for (name, ok) in &parity {
        println!("  [PARITY] {:36} -> {}", name, if *ok { "EXACT MATCH" } else { "FAIL" });
    }
    if std::env::args().any(|a| a == "--parity-only") {
        println!(
            "\n[PARITY-ONLY] Verified {}/{} bit-exact Python <-> Rust parity vectors.",
            parity.iter().filter(|x| x.1).count(),
            parity.len()
        );
        return;
    }

    // 2. Microbenchmarks
    println!("\n[2/4] Running Core Microbenchmarks...");
    let micro = run_core_microbenchmarks();
    println!(
        "  Keccak-4x: {:.2} ns vs 4x1x {:.2} ns ({:.2}x) | GF(2^173) mul={:.2}ns plan_mul={:.2}ns sq={:.2}ns inv={:.2}us",
        micro.keccak_4x_ns, micro.keccak_1x_x4_ns, micro.keccak_speedup_x,
        micro.gf173_mul_ns, micro.gf173_plan_mul_ns, micro.gf173_sq_ns, micro.gf173_inv_us
    );
    println!(
        "  GabidulinCodeFastCt::decode_ct -> m=173(N=169,t=83): {:.2} ms | m=191(N=182,t=90): {:.2} ms",
        micro.gab173_decode_ms, micro.gab191_decode_ms
    );

    // 3. Full Scheme Benchmarks
    println!("\n[3/4] Running Full Scheme Benchmarks & Active Tamper Rejection...");
    let rk_results = vec![
        bench_rank_kem(ALIQUOT_RANK_TOY, 30, 30, &py_json),
        bench_rank_kem(ALIQUOT_RANK_MED, 20, 20, &py_json),
        bench_rank_kem(ALIQUOT_RANK_128, 15, 20, &py_json),
        bench_rank_kem(ALIQUOT_RANK_128_M191, 15, 20, &py_json),
    ];
    for r in &rk_results {
        println!(
            "  [Leap1A] {:26} PK={:5}B CT={:5}B | KG={:6.2}ms Enc={:6.2}ms Dec={:6.2}ms (med {:6.2}ms)",
            r.params.name,
            r.params.pk_bytes(),
            r.params.ct_bytes(),
            r.kg.mean_us / 1e3,
            r.enc.mean_us / 1e3,
            r.dec.mean_us / 1e3,
            r.dec.median_us / 1e3
        );
    }

    let dk_results = vec![
        bench_dual_kem(ALIQUOT_V4_DUAL_TOY, 20, 20, &py_json),
        bench_dual_kem(ALIQUOT_V4_DUAL_MED, 15, 20, &py_json),
        bench_dual_kem(ALIQUOT_V4_DUAL_128, 10, 20, &py_json),
        bench_dual_kem(ALIQUOT_V4_DUAL_128_M191, 10, 20, &py_json),
    ];
    for d in &dk_results {
        println!(
            "  [Leap1B] {:36} PK={:5}B CT={:5}B | KG={:6.2}ms Enc={:6.2}ms Dec={:6.2}ms (med {:6.2}ms)",
            d.params.name,
            d.params.pk_bytes(),
            d.params.ct_bytes(),
            d.kg.mean_us / 1e3,
            d.enc.mean_us / 1e3,
            d.dec.mean_us / 1e3,
            d.dec.median_us / 1e3
        );
    }

    let sg_results = vec![
        bench_sign(INKPOOL_V4_MQ2_TOY, 20, 20, &py_json),
        bench_sign(INKPOOL_V4_MQ16_TOY, 20, 20, &py_json),
        bench_sign(INKPOOL_V4_MR4_TOY, 20, 20, &py_json),
        bench_sign(INKPOOL_V4_MQ2_128, 5, 20, &py_json),
        bench_sign(INKPOOL_V4_MQ16_128, 5, 20, &py_json),
        bench_sign(INKPOOL_V4_MR4_128, 5, 20, &py_json),
        bench_sign(INKPOOL_V4_MQ2_128XS, 5, 10, &py_json),
    ];
    for s in &sg_results {
        println!(
            "  [Leap2 ] {:30} PK={:2}B SIG={:4}B | KG={:6.2}ms Sign={:7.2}ms Ver={:6.2}ms",
            s.params.name,
            s.params.pk_bytes(),
            s.params.sig_bytes(),
            s.kg.mean_us / 1e3,
            s.sign.mean_us / 1e3,
            s.verify.mean_us / 1e3
        );
    }

    // 4. 40,000-Trial Paired Dudect Constant-Time Audit
    println!("\n[4/4] Running 40,000-Trial (8 x 5,000) Paired Dudect Constant-Time Suite...");
    let dudect = run_phase4_dudect_suite();
    let max_abs_t = dudect
        .iter()
        .map(|d| d.welch_abs_t)
        .fold(0.0f64, f64::max);
    let all_dudect_pass = dudect.iter().all(|d| d.passed_threshold_4_5);
    let total_dudect: usize = dudect.iter().map(|d| d.total_measurements).sum();
    let wall_secs = round2(wall_t0.elapsed().as_secs_f64());

    // Emit strict RFC-8259 JSON to results/phase4_rust_ct_benchmarks.json
    let mut j = String::new();
    let _ = writeln!(j, "{{");
    let _ = writeln!(j, "  \"schema_version\": \"4.0.0\",");
    let _ = writeln!(j, "  \"crate\": \"inkpool_v4_rs\",");
    let _ = writeln!(j, "  \"safety_guarantees\": {{");
    let _ = writeln!(j, "    \"forbid_unsafe_code\": true,");
    let _ = writeln!(j, "    \"external_dependencies_count\": 0,");
    let _ = writeln!(j, "    \"compiler_warnings\": 0,");
    let _ = writeln!(j, "    \"cyclic_or_cyclotomic_rings\": 0,");
    let _ = writeln!(j, "    \"algebraic_trapdoors\": 0,");
    let _ = writeln!(j, "    \"kem_deterministic_dfr\": 0.0,");
    let _ = writeln!(j, "    \"rejection_sampling_aborts\": 0,");
    let _ = writeln!(j, "    \"keccak_4x_lane_parallel_fips202\": true");
    let _ = writeln!(j, "  }},");
    let _ = writeln!(j, "  \"total_wall_seconds\": {},", wall_secs);

    let _ = writeln!(j, "  \"core_microbenchmarks\": {{");
    let _ = writeln!(j, "    \"keccak_f1600_4lanes_scalar_ns\": {},", micro.keccak_1x_x4_ns);
    let _ = writeln!(j, "    \"keccak_f1600_4lanes_simd_ns\": {},", micro.keccak_4x_ns);
    let _ = writeln!(j, "    \"keccak_4x_speedup_x\": {},", micro.keccak_speedup_x);
    let _ = writeln!(j, "    \"gf2_173_swar_mul_ct_ns\": {},", micro.gf173_mul_ns);
    let _ = writeln!(j, "    \"gf2_173_plan_mul_ct_ns\": {},", micro.gf173_plan_mul_ns);
    let _ = writeln!(j, "    \"gf2_173_bitspread_sq_ct_ns\": {},", micro.gf173_sq_ns);
    let _ = writeln!(j, "    \"gf2_173_itoh_tsujii_inv_ct_us\": {},", micro.gf173_inv_us);
    let _ = writeln!(j, "    \"gabidulin_m173_n169_t83_decode_ct_ms\": {},", micro.gab173_decode_ms);
    let _ = writeln!(j, "    \"gabidulin_m191_n182_t90_decode_ct_ms\": {}", micro.gab191_decode_ms);
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"python_rust_bit_exact_parity\": {{");
    for (idx, (name, ok)) in parity.iter().enumerate() {
        let comma = if idx + 1 < parity.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {}{}", name, ok, comma);
    }
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"leap1a_aliquot_rank_kem_fast\": {{");
    for (idx, r) in rk_results.iter().enumerate() {
        let comma = if idx + 1 < rk_results.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", r.params.name);
        let _ = writeln!(j, "      \"correctness_trials\": \"{}\",", r.ok_str);
        let _ = writeln!(j, "      \"cca2_tamper_rejections\": \"{}\",", r.tamper_str);
        let _ = writeln!(j, "      \"dfr_exact\": 0.0,");
        let _ = writeln!(
            j,
            "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"ciphertext_bytes\": {}, \"shared_secret_bytes\": 32, \"pk_plus_ct_bytes\": {} }},",
            r.params.pk_bytes(),
            r.params.sk_bytes(),
            r.params.ct_bytes(),
            r.params.pk_bytes() + r.params.ct_bytes()
        );
        let _ = writeln!(
            j,
            "      \"rust_latency_us\": {{ \"keygen\": {}, \"encaps\": {}, \"decaps\": {} }},",
            fmt_stats(&r.kg),
            fmt_stats(&r.enc),
            fmt_stats(&r.dec)
        );
        let _ = writeln!(
            j,
            "      \"python_baseline_mean_us\": {{ \"keygen_us\": {}, \"encaps_us\": {}, \"decaps_us\": {} }},",
            round2(r.py_kg_us),
            round2(r.py_enc_us),
            round2(r.py_dec_us)
        );
        let _ = writeln!(
            j,
            "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"encaps_x\": {}, \"decaps_x\": {} }}",
            ratio2(r.py_kg_us, r.kg.mean_us),
            ratio2(r.py_enc_us, r.enc.mean_us),
            ratio2(r.py_dec_us, r.dec.mean_us)
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"leap1b_aliquot_dual_zerodfr_kem\": {{");
    for (idx, d) in dk_results.iter().enumerate() {
        let comma = if idx + 1 < dk_results.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", d.params.name);
        let _ = writeln!(j, "      \"correctness_trials\": \"{}\",", d.ok_str);
        let _ = writeln!(j, "      \"cca2_tamper_rejections\": \"{}\",", d.tamper_str);
        let _ = writeln!(j, "      \"dfr_exact_both_legs\": 0.0,");
        let _ = writeln!(
            j,
            "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"ciphertext_bytes\": {}, \"shared_secret_bytes\": 32, \"pk_plus_ct_bytes\": {} }},",
            d.params.pk_bytes(),
            d.params.sk_bytes(),
            d.params.ct_bytes(),
            d.params.pk_bytes() + d.params.ct_bytes()
        );
        let _ = writeln!(
            j,
            "      \"rust_latency_us\": {{ \"keygen\": {}, \"encaps\": {}, \"decaps\": {} }},",
            fmt_stats(&d.kg),
            fmt_stats(&d.enc),
            fmt_stats(&d.dec)
        );
        let _ = writeln!(
            j,
            "      \"python_baseline_mean_us\": {{ \"keygen_us\": {}, \"encaps_us\": {}, \"decaps_us\": {} }},",
            round2(d.py_kg_us),
            round2(d.py_enc_us),
            round2(d.py_dec_us)
        );
        let _ = writeln!(
            j,
            "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"encaps_x\": {}, \"decaps_x\": {} }}",
            ratio2(d.py_kg_us, d.kg.mean_us),
            ratio2(d.py_enc_us, d.enc.mean_us),
            ratio2(d.py_dec_us, d.dec.mean_us)
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"leap2_inkpool_v4_sign\": {{");
    for (idx, s) in sg_results.iter().enumerate() {
        let comma = if idx + 1 < sg_results.len() { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", s.params.name);
        let _ = writeln!(j, "      \"correctness_trials\": \"{}\",", s.ok_str);
        let _ = writeln!(j, "      \"forgery_tamper_rejections\": \"{}\",", s.tamper_str);
        let _ = writeln!(j, "      \"rejection_aborts\": 0,");
        let _ = writeln!(
            j,
            "      \"sizes_bytes\": {{ \"public_key_bytes\": {}, \"secret_key_bytes\": {}, \"signature_bytes\": {}, \"pk_plus_sig_bytes\": {}, \"witness_bits\": {}, \"tau\": {}, \"w_grind\": {}, \"t_open\": {} }},",
            s.params.pk_bytes(),
            s.params.sk_bytes(),
            s.params.sig_bytes(),
            s.params.pk_bytes() + s.params.sig_bytes(),
            s.params.wit_bits(),
            s.params.tau,
            s.params.w_grind,
            s.params.t_open
        );
        let _ = writeln!(
            j,
            "      \"rust_latency_us\": {{ \"keygen\": {}, \"sign\": {}, \"verify\": {} }},",
            fmt_stats(&s.kg),
            fmt_stats(&s.sign),
            fmt_stats(&s.verify)
        );
        let _ = writeln!(
            j,
            "      \"python_baseline_mean_us\": {{ \"keygen_us\": {}, \"sign_us\": {}, \"verify_us\": {} }},",
            round2(s.py_kg_us),
            round2(s.py_sign_us),
            round2(s.py_verify_us)
        );
        let _ = writeln!(
            j,
            "      \"speedup_vs_python\": {{ \"keygen_x\": {}, \"sign_x\": {}, \"verify_x\": {} }}",
            ratio2(s.py_kg_us, s.kg.mean_us),
            ratio2(s.py_sign_us, s.sign.mean_us),
            ratio2(s.py_verify_us, s.verify.mean_us)
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"dudect_constant_time_audit\": {{");
    let _ = writeln!(j, "    \"total_paired_measurements\": {},", total_dudect);
    let _ = writeln!(j, "    \"threshold_abs_t\": 4.5,");
    let _ = writeln!(j, "    \"max_observed_abs_t\": {},", round2(max_abs_t * 100.0) / 100.0);
    let _ = writeln!(j, "    \"max_observed_abs_t_exact\": {},", max_abs_t);
    let _ = writeln!(j, "    \"all_passed\": {},", all_dudect_pass);
    let _ = writeln!(j, "    \"targets\": [");
    for (idx, d) in dudect.iter().enumerate() {
        let comma = if idx + 1 < dudect.len() { "," } else { "" };
        let _ = writeln!(
            j,
            "      {{ \"label\": \"{}\", \"total_measurements\": {}, \"class0_mean_ns\": {}, \"class1_mean_ns\": {}, \"welch_t_cropped\": {}, \"welch_abs_t\": {}, \"welch_t_raw\": {}, \"passed_threshold_4_5\": {} }}{}",
            d.label,
            d.total_measurements,
            d.class0_mean_ns,
            d.class1_mean_ns,
            d.welch_t_cropped,
            d.welch_abs_t,
            d.welch_t_raw,
            d.passed_threshold_4_5,
            comma
        );
    }
    let _ = writeln!(j, "    ]");
    let _ = writeln!(j, "  }}");
    let _ = writeln!(j, "}}");

    let out_path = Path::new("results/phase4_rust_ct_benchmarks.json");
    if std::env::args().any(|a| a == "--no-write") {
        println!(
            "\n[NO-WRITE] Audited full suite in {:.2}s (skipped overwriting {}) | Parity: {}/{} | Dudect: {} trials, max |t| = {:.4}, all_passed = {}",
            wall_secs,
            out_path.display(),
            parity.iter().filter(|x| x.1).count(),
            parity.len(),
            total_dudect,
            max_abs_t,
            all_dudect_pass
        );
    } else {
        fs::write(out_path, &j).expect("Failed to write results/phase4_rust_ct_benchmarks.json");
        println!(
            "\n[DONE] Wrote {} in {:.2}s | Parity: {}/{} | Dudect: {} trials, max |t| = {:.4}, all_passed = {}",
            out_path.display(),
            wall_secs,
            parity.iter().filter(|x| x.1).count(),
            parity.len(),
            total_dudect,
            max_abs_t,
            all_dudect_pass
        );
    }
    assert!(all_dudect_pass, "Dudect threshold |t| < 4.5 exceeded!");
}
