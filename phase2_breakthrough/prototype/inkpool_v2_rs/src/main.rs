#![forbid(unsafe_code)]

//! `inkpool_v2_rs` — Phase 2 Zero-Unsafe, Zero-Dependency, Constant-Time Rust Suite:
//!   1. 9/9 Bit-Exact Python <-> Rust Cross-Compatibility Parity Verifier
//!   2. Breakthrough 3A (`Keccak-4x` 4-way SWAR/AVX2 FIPS-202 & CT GGM Seed Tree) Microbenchmarks
//!   3. Full Integrity, Active CCA2/Forgery Rejection & Microsecond Latency Suite across:
//!        - Track A: `Aliquot-v2-Expander-KEM`, `Aliquot-LWR-KEM`, `Aliquot-v2-Dual-KEM`
//!        - Track B: `InkPool-Hypercube-Sign` (`4,941 B` constant-length VOLEitH over `F_{2^136}`)
//!        - Track C: `Colloid-v2-PRF` (Standard-Model 0-ROM `Mod232` & `Mod235`)
//!   4. 35,000-Measurement (`7 x 5,000`) Paired Dudect Welch's t-Test Side-Channel Audit (`|t| < 4.5`)
//!   5. Strict RFC-8259 JSON export to `results/phase2_rust_ct_benchmarks.json`

use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::time::Instant;

use inkpool_v2_rs::aliquot_v2_kem::{
    AliquotExpanderKem, AliquotExpanderParams, AliquotLwrKem, AliquotLwrParams, AliquotV2DualKem,
    AliquotV2DualParams, ALIQUOT_EXP_128, ALIQUOT_EXP_128_RS74, ALIQUOT_EXP_MED, ALIQUOT_EXP_TOY,
    ALIQUOT_LWR_128, ALIQUOT_LWR_TOY, ALIQUOT_V2_DUAL_128, ALIQUOT_V2_DUAL_MED,
    ALIQUOT_V2_DUAL_TOY,
};
use inkpool_v2_rs::colloid_v2_prf::{
    ColloidV2Params, ColloidV2Prf, COLLOID_V2_MOD232_128, COLLOID_V2_MOD232_TOY,
    COLLOID_V2_MOD235_128, COLLOID_V2_MOD235_TOY,
};
use inkpool_v2_rs::dudect::{compute_stats_us, run_paired_dudect, DudectResult, LatencyStatsUs};
use inkpool_v2_rs::ggm_tree::{expand_ggm_tree, extract_ggm_copath_ct, reconstruct_ggm_leaves};
use inkpool_v2_rs::inkpool_hypercube_sign::{
    InkPoolHypercubeParams, InkPoolHypercubeSign, INKPOOL_HC_128, INKPOOL_HC_128_COMPACT_PK128,
    INKPOOL_HC_TOY,
};
use inkpool_v2_rs::keccak4x::{keccak_f1600_x4, shake256_4x_32, shake256_4x_once, Lane4};
use inkpool_v2_rs::shake256::{keccak_f1600, shake256_32, shake256_once, Shake256};

#[inline]
fn round2(v: f64) -> f64 {
    (v * 100.0).round() / 100.0
}

#[inline]
fn ratio2(num: f64, den: f64) -> f64 {
    if den > 0.0 {
        round2(num / den)
    } else {
        0.0
    }
}

fn to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

fn h16_hex(data: &[u8]) -> String {
    let mut out = [0u8; 16];
    shake256_once(&[data], &mut out);
    to_hex(&out)
}

/// Minimal dependency-free extractor for `"key": "value"` inside `"python_rust_parity_vectors"`.
fn extract_parity_str(json: &str, block_name: &str, key: &str) -> Option<String> {
    let vec_start = json.find("\"python_rust_parity_vectors\"").unwrap_or(0);
    let vec_body = &json[vec_start..];
    let b_needle = format!("\"{}\"", block_name);
    let b_pos = vec_body.find(&b_needle)?;
    let sub = &vec_body[b_pos..];
    let k_needle = format!("\"{}\": \"", key);
    let k_pos = sub.find(&k_needle)?;
    let rest = &sub[k_pos + k_needle.len()..];
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

/// Minimal dependency-free extractor for `"mean_ms"` converted to microseconds inside a named track section.
fn extract_py_mean_us(json: &str, track_section: &str, scheme: &str, op: &str) -> f64 {
    let start = json.find(track_section).unwrap_or(0);
    let body = &json[start..];
    let s_needle = format!("\"{}\": {{", scheme);
    let Some(s_pos) = body.find(&s_needle) else {
        return 0.0;
    };
    let sub = &body[s_pos..];
    let o_needle = format!("\"{}\": {{", op);
    let Some(o_pos) = sub.find(&o_needle) else {
        return 0.0;
    };
    let sub2 = &sub[o_pos..];
    let m_needle = "\"mean_ms\": ";
    let Some(m_pos) = sub2.find(m_needle) else {
        return 0.0;
    };
    let rest = &sub2[m_pos + m_needle.len()..];
    let end = rest
        .find(|c: char| !(c.is_ascii_digit() || c == '.'))
        .unwrap_or(rest.len());
    let ms: f64 = rest[..end].parse().unwrap_or(0.0);
    round2(ms * 1000.0)
}

// ============================================================================
// Stage 1: Bit-Exact Python <-> Rust Cross-Compatibility Parity (9/9 Vectors)
// ============================================================================

fn verify_python_rust_parity(py_json: &str) -> Vec<(String, bool)> {
    assert!(
        !py_json.is_empty(),
        "results/phase2_python_benchmarks.json is missing or empty!"
    );
    let s_kg = [0x11u8; 32];
    let s_enc = [0x22u8; 32];
    let s_opt = [0x33u8; 32];
    let msg = b"InkPool-Phase2-CrossCompat-v1";
    let mut results = Vec::new();

    // 1-2. Aliquot-v2-Expander-Toy & Med
    for params in [ALIQUOT_EXP_TOY, ALIQUOT_EXP_MED] {
        let kem = AliquotExpanderKem::new(params);
        let (pk, sk) = kem.keygen_deterministic(&s_kg);
        let (ct, ss) = kem.encaps_deterministic(&pk, &s_enc);
        assert_eq!(kem.decaps(&sk, &ct), ss);
        let ok = extract_parity_str(py_json, params.name, "pk_hash").as_deref()
            == Some(h16_hex(&pk).as_str())
            && extract_parity_str(py_json, params.name, "ct_hash").as_deref()
                == Some(h16_hex(&ct).as_str())
            && extract_parity_str(py_json, params.name, "ss_hex").as_deref()
                == Some(to_hex(&ss).as_str());
        assert!(ok, "Python <-> Rust parity MISMATCH on {}!", params.name);
        results.push((params.name.to_string(), ok));
    }

    // 3. Aliquot-LWR-Toy
    {
        let kem = AliquotLwrKem::new(ALIQUOT_LWR_TOY);
        let (pk, sk) = kem.keygen_deterministic(&s_kg);
        let (ct, ss) = kem.encaps_deterministic(&pk, &s_enc);
        assert_eq!(kem.decaps(&sk, &ct), ss);
        let ok = extract_parity_str(py_json, "Aliquot-LWR-Toy", "pk_hash").as_deref()
            == Some(h16_hex(&pk).as_str())
            && extract_parity_str(py_json, "Aliquot-LWR-Toy", "ct_hash").as_deref()
                == Some(h16_hex(&ct).as_str())
            && extract_parity_str(py_json, "Aliquot-LWR-Toy", "ss_hex").as_deref()
                == Some(to_hex(&ss).as_str());
        assert!(ok, "Python <-> Rust parity MISMATCH on Aliquot-LWR-Toy!");
        results.push(("Aliquot-LWR-Toy".to_string(), ok));
    }

    // 4. Aliquot-v2-Dual-KEM-Toy
    {
        let kem = AliquotV2DualKem::new(ALIQUOT_V2_DUAL_TOY);
        let (pk, sk) = kem.keygen_deterministic(&s_kg);
        let (ct, ss) = kem.encaps_deterministic(&pk, &s_enc);
        assert_eq!(kem.decaps(&sk, &ct), ss);
        let ok = extract_parity_str(py_json, "Aliquot-v2-Dual-KEM-Toy", "pk_hash").as_deref()
            == Some(h16_hex(&pk).as_str())
            && extract_parity_str(py_json, "Aliquot-v2-Dual-KEM-Toy", "ct_hash").as_deref()
                == Some(h16_hex(&ct).as_str())
            && extract_parity_str(py_json, "Aliquot-v2-Dual-KEM-Toy", "ss_hex").as_deref()
                == Some(to_hex(&ss).as_str());
        assert!(
            ok,
            "Python <-> Rust parity MISMATCH on Aliquot-v2-Dual-KEM-Toy!"
        );
        results.push(("Aliquot-v2-Dual-KEM-Toy".to_string(), ok));
    }

    // 5-6. InkPool-Hypercube-Sign-Toy (2,544 B) & InkPool-Hypercube-Sign-128 (4,941 B)
    for params in [INKPOOL_HC_TOY, INKPOOL_HC_128] {
        let sch = InkPoolHypercubeSign::new(params);
        let (pk, sk) = sch.keygen_deterministic(&s_kg);
        let sig = sch.sign_hedged(&sk, msg, &s_opt);
        assert!(sch.verify(&pk, msg, &sig));
        let ok = extract_parity_str(py_json, params.name, "pk_hash").as_deref()
            == Some(h16_hex(&pk).as_str())
            && extract_parity_str(py_json, params.name, "sig_hash").as_deref()
                == Some(h16_hex(&sig).as_str())
            && extract_parity_str(py_json, params.name, "sig_len").as_deref()
                == Some(sig.len().to_string().as_str());
        assert!(ok, "Python <-> Rust parity MISMATCH on {}!", params.name);
        results.push((params.name.to_string(), ok));
    }

    // 7-9. Standard-Model (0-ROM) Colloid-v2-PRF variants
    let k_seed = [0x42u8; 32];
    for params in [
        COLLOID_V2_MOD232_TOY,
        COLLOID_V2_MOD232_128,
        COLLOID_V2_MOD235_128,
    ] {
        let prf = ColloidV2Prf::new(params);
        let ek = prf.expand_key(&k_seed);
        let x_in = vec![0x55u8; params.input_bytes()];
        let z_in = vec![0x00u8; params.input_bytes()];
        let out_x = prf.eval_bytes_ct(&ek, &x_in);
        let out_z = prf.eval_bytes_ct(&ek, &z_in);
        let ok = extract_parity_str(py_json, params.name, "out_x55_hash").as_deref()
            == Some(h16_hex(&out_x).as_str())
            && extract_parity_str(py_json, params.name, "out_zero_hash").as_deref()
                == Some(h16_hex(&out_z).as_str());
        assert!(ok, "Python <-> Rust parity MISMATCH on {}!", params.name);
        results.push((params.name.to_string(), ok));
    }

    results
}

// ============================================================================
// Stage 2: Breakthrough 3A (`Keccak-4x` & CT GGM Seed Tree) Microbenchmarks
// ============================================================================

struct Keccak4xMicroBench {
    perm_1x_ns: f64,
    perm_4x_ns: f64,
    hash32_1x_ns: f64,
    hash32_4x_ns: f64,
    xof4k_1x_us: f64,
    xof4k_4x_us: f64,
    ggm_prover_us: f64,
    ggm_verifier_us: f64,
}

fn bench_keccak4x_and_ggm() -> Keccak4xMicroBench {
    let perm_iters = 50_000usize;
    let mut s1 = [[1u64; 25]; 4];
    let tp0 = Instant::now();
    for _ in 0..perm_iters {
        keccak_f1600(&mut s1[0]);
        keccak_f1600(&mut s1[1]);
        keccak_f1600(&mut s1[2]);
        keccak_f1600(&mut s1[3]);
    }
    let perm_1x_ns = round2(tp0.elapsed().as_nanos() as f64 / (perm_iters as f64));
    black_box(&s1);

    let mut s4 = [Lane4::splat(1); 25];
    let tp1 = Instant::now();
    for _ in 0..perm_iters {
        keccak_f1600_x4(&mut s4);
    }
    let perm_4x_ns = round2(tp1.elapsed().as_nanos() as f64 / (perm_iters as f64));
    assert_eq!(s1[0][0], s4[0].0[0]);

    let hash_iters = 25_000usize;
    let prefix = [0x42u8; 48];
    let th0 = Instant::now();
    let mut acc0 = 0u8;
    for i in 0..hash_iters {
        let b0 = (4 * i as u32).to_le_bytes();
        let b1 = (4 * i as u32 + 1).to_le_bytes();
        let b2 = (4 * i as u32 + 2).to_le_bytes();
        let b3 = (4 * i as u32 + 3).to_le_bytes();
        let d0 = shake256_32(&[black_box(&prefix), &b0]);
        let d1 = shake256_32(&[black_box(&prefix), &b1]);
        let d2 = shake256_32(&[black_box(&prefix), &b2]);
        let d3 = shake256_32(&[black_box(&prefix), &b3]);
        acc0 ^= d0[0] ^ d1[0] ^ d2[0] ^ d3[0];
    }
    let hash32_1x_ns = round2(th0.elapsed().as_nanos() as f64 / (hash_iters as f64));
    black_box(acc0);

    let th1 = Instant::now();
    let mut acc4 = 0u8;
    for i in 0..hash_iters {
        let b0 = (4 * i as u32).to_le_bytes();
        let b1 = (4 * i as u32 + 1).to_le_bytes();
        let b2 = (4 * i as u32 + 2).to_le_bytes();
        let b3 = (4 * i as u32 + 3).to_le_bytes();
        let d = shake256_4x_32(&[black_box(&prefix)], [&b0, &b1, &b2, &b3]);
        acc4 ^= d[0][0] ^ d[1][0] ^ d[2][0] ^ d[3][0];
    }
    let hash32_4x_ns = round2(th1.elapsed().as_nanos() as f64 / (hash_iters as f64));
    assert_eq!(acc0, acc4);

    let xof_iters = 2_000usize;
    let strip_len = 4096usize;
    let stride = 4160usize; // +64B pad prevents 4K L1d set aliasing
    let seed = [0x5Au8; 32];
    let mut slab_1x = vec![0u8; 4 * stride];
    let tx0 = Instant::now();
    for i in 0..xof_iters {
        let (l0, rest) = slab_1x.split_at_mut(stride);
        let (l1, rest) = rest.split_at_mut(stride);
        let (l2, l3) = rest.split_at_mut(stride);
        let i0 = (4 * i as u32).to_le_bytes();
        let i1 = (4 * i as u32 + 1).to_le_bytes();
        let i2 = (4 * i as u32 + 2).to_le_bytes();
        let i3 = (4 * i as u32 + 3).to_le_bytes();
        shake256_once(&[b"bench|", black_box(&seed), &i0], &mut l0[..strip_len]);
        shake256_once(&[b"bench|", black_box(&seed), &i1], &mut l1[..strip_len]);
        shake256_once(&[b"bench|", black_box(&seed), &i2], &mut l2[..strip_len]);
        shake256_once(&[b"bench|", black_box(&seed), &i3], &mut l3[..strip_len]);
    }
    let xof4k_1x_us = round2(tx0.elapsed().as_nanos() as f64 / 1000.0 / (xof_iters as f64));

    let mut slab_4x = vec![0u8; 4 * stride];
    let tx1 = Instant::now();
    for i in 0..xof_iters {
        let (l0, rest) = slab_4x.split_at_mut(stride);
        let (l1, rest) = rest.split_at_mut(stride);
        let (l2, l3) = rest.split_at_mut(stride);
        let i0 = (4 * i as u32).to_le_bytes();
        let i1 = (4 * i as u32 + 1).to_le_bytes();
        let i2 = (4 * i as u32 + 2).to_le_bytes();
        let i3 = (4 * i as u32 + 3).to_le_bytes();
        shake256_4x_once(
            &[b"bench|", black_box(&seed)],
            [&i0, &i1, &i2, &i3],
            [
                &mut l0[..strip_len],
                &mut l1[..strip_len],
                &mut l2[..strip_len],
                &mut l3[..strip_len],
            ],
        );
    }
    let xof4k_4x_us = round2(tx1.elapsed().as_nanos() as f64 / 1000.0 / (xof_iters as f64));
    assert_eq!(slab_1x, slab_4x);

    let salt = [0x33u8; 16];
    let root = [0x77u8; 16];
    let ggm_iters = 1_000usize;
    let tg0 = Instant::now();
    for r in 0..ggm_iters {
        let tree = expand_ggm_tree(b"GGM|", black_box(&salt), r as u16, black_box(&root), 8);
        let copath = extract_ggm_copath_ct(&tree, 8, r & 255);
        black_box(copath);
    }
    let ggm_prover_us = round2(tg0.elapsed().as_nanos() as f64 / 1000.0 / (ggm_iters as f64));

    let tree_ref = expand_ggm_tree(b"GGM|", &salt, 0, &root, 8);
    let copath_ref = extract_ggm_copath_ct(&tree_ref, 8, 42);
    let tg1 = Instant::now();
    for r in 0..ggm_iters {
        let rec = reconstruct_ggm_leaves(b"GGM|", black_box(&salt), 0, 8, 42, black_box(&copath_ref));
        black_box(&rec[r & 255]);
    }
    let ggm_verifier_us = round2(tg1.elapsed().as_nanos() as f64 / 1000.0 / (ggm_iters as f64));

    Keccak4xMicroBench {
        perm_1x_ns,
        perm_4x_ns,
        hash32_1x_ns,
        hash32_4x_ns,
        xof4k_1x_us,
        xof4k_4x_us,
        ggm_prover_us,
        ggm_verifier_us,
    }
}

// ============================================================================
// Stage 3: Full Scheme Benchmarks + Active CCA2/Forgery Rejection
// ============================================================================

struct KemBenchResult {
    name: &'static str,
    pk_bytes: usize,
    sk_bytes: usize,
    ct_bytes: usize,
    valid_matches: usize,
    trials: usize,
    cca2_rej: usize,
    cca2_tot: usize,
    kg: LatencyStatsUs,
    enc: LatencyStatsUs,
    dec: LatencyStatsUs,
    py_kg_us: f64,
    py_enc_us: f64,
    py_dec_us: f64,
}

fn bench_expander_kem(
    params: AliquotExpanderParams,
    trials: usize,
    cca_iters: usize,
    py_json: &str,
) -> KemBenchResult {
    let kem = AliquotExpanderKem::new(params);
    let mut rng = Shake256::new();
    rng.absorb(b"Bench-ExpV2|");
    rng.absorb(params.name.as_bytes());

    // Warm-up
    let (pk_w, sk_w) = kem.keygen_deterministic(&[0x71u8; 32]);
    let (ct_w, ss_w) = kem.encaps_deterministic(&pk_w, &[0x72u8; 32]);
    assert_eq!(kem.decaps(&sk_w, &ct_w), ss_w);

    let mut kg_us = Vec::with_capacity(trials);
    let mut enc_us = Vec::with_capacity(trials);
    let mut dec_us = Vec::with_capacity(trials);
    let mut matches = 0usize;

    for _ in 0..trials {
        let mut s_kg = [0u8; 32];
        let mut s_enc = [0u8; 32];
        rng.squeeze(&mut s_kg);
        rng.squeeze(&mut s_enc);

        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_deterministic(black_box(&s_kg));
        kg_us.push(t0.elapsed().as_nanos() as f64 / 1_000.0);

        let t1 = Instant::now();
        let (ct, ss_e) = kem.encaps_deterministic(black_box(&pk), black_box(&s_enc));
        enc_us.push(t1.elapsed().as_nanos() as f64 / 1_000.0);

        let t2 = Instant::now();
        let ss_d = kem.decaps(black_box(&sk), black_box(&ct));
        dec_us.push(t2.elapsed().as_nanos() as f64 / 1_000.0);

        if ss_e == ss_d {
            matches += 1;
        }
    }
    assert_eq!(matches, trials);

    let (pk, sk) = kem.keygen_deterministic(&[0xA5u8; 32]);
    let (_, sk_other) = kem.keygen_deterministic(&[0x5Au8; 32]);
    let mut rej = 0usize;
    for _ in 0..cca_iters {
        let mut s = [0u8; 32];
        rng.squeeze(&mut s);
        let (ct, ss) = kem.encaps_deterministic(&pk, &s);
        let mut bad = ct.clone();
        let pos = (rng.next_u32() as usize) % bad.len();
        bad[pos] ^= 1u8 << (rng.next_u32() & 7);
        if kem.decaps(&sk, &bad) != ss {
            rej += 1;
        }
        if kem.decaps(&sk_other, &ct) != ss {
            rej += 1;
        }
    }
    assert_eq!(rej, cca_iters * 2);

    KemBenchResult {
        name: params.name,
        pk_bytes: params.pk_bytes(),
        sk_bytes: params.sk_bytes(),
        ct_bytes: params.ct_bytes(),
        valid_matches: matches,
        trials,
        cca2_rej: rej,
        cca2_tot: cca_iters * 2,
        kg: compute_stats_us(&kg_us),
        enc: compute_stats_us(&enc_us),
        dec: compute_stats_us(&dec_us),
        py_kg_us: extract_py_mean_us(py_json, "\"track_a_aliquot_v2_kem\"", params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, "\"track_a_aliquot_v2_kem\"", params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, "\"track_a_aliquot_v2_kem\"", params.name, "decaps"),
    }
}

fn bench_lwr_kem(
    params: AliquotLwrParams,
    trials: usize,
    cca_iters: usize,
    py_json: &str,
) -> KemBenchResult {
    let kem = AliquotLwrKem::new(params);
    let mut rng = Shake256::new();
    rng.absorb(b"Bench-LwrV2|");
    rng.absorb(params.name.as_bytes());

    let mut kg_us = Vec::with_capacity(trials);
    let mut enc_us = Vec::with_capacity(trials);
    let mut dec_us = Vec::with_capacity(trials);
    let mut matches = 0usize;

    for _ in 0..trials {
        let mut s_kg = [0u8; 32];
        let mut s_enc = [0u8; 32];
        rng.squeeze(&mut s_kg);
        rng.squeeze(&mut s_enc);

        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_deterministic(black_box(&s_kg));
        kg_us.push(t0.elapsed().as_nanos() as f64 / 1_000.0);

        let t1 = Instant::now();
        let (ct, ss_e) = kem.encaps_deterministic(black_box(&pk), black_box(&s_enc));
        enc_us.push(t1.elapsed().as_nanos() as f64 / 1_000.0);

        let t2 = Instant::now();
        let ss_d = kem.decaps(black_box(&sk), black_box(&ct));
        dec_us.push(t2.elapsed().as_nanos() as f64 / 1_000.0);

        if ss_e == ss_d {
            matches += 1;
        }
    }
    assert_eq!(matches, trials);

    let (pk, sk) = kem.keygen_deterministic(&[0xB1u8; 32]);
    let (_, sk_other) = kem.keygen_deterministic(&[0x1Bu8; 32]);
    let mut rej = 0usize;
    for _ in 0..cca_iters {
        let mut s = [0u8; 32];
        rng.squeeze(&mut s);
        let (ct, ss) = kem.encaps_deterministic(&pk, &s);
        let mut bad = ct.clone();
        let pos = (rng.next_u32() as usize) % bad.len();
        bad[pos] ^= 1u8 << (rng.next_u32() & 7);
        if kem.decaps(&sk, &bad) != ss {
            rej += 1;
        }
        if kem.decaps(&sk_other, &ct) != ss {
            rej += 1;
        }
    }
    assert_eq!(rej, cca_iters * 2);

    KemBenchResult {
        name: params.name,
        pk_bytes: params.pk_bytes(),
        sk_bytes: params.sk_bytes(),
        ct_bytes: params.ct_bytes(),
        valid_matches: matches,
        trials,
        cca2_rej: rej,
        cca2_tot: cca_iters * 2,
        kg: compute_stats_us(&kg_us),
        enc: compute_stats_us(&enc_us),
        dec: compute_stats_us(&dec_us),
        py_kg_us: extract_py_mean_us(py_json, "\"track_a_aliquot_v2_kem\"", params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, "\"track_a_aliquot_v2_kem\"", params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, "\"track_a_aliquot_v2_kem\"", params.name, "decaps"),
    }
}

fn bench_dual_kem(
    params: AliquotV2DualParams,
    trials: usize,
    cca_iters: usize,
    py_json: &str,
) -> KemBenchResult {
    let kem = AliquotV2DualKem::new(params);
    let mut rng = Shake256::new();
    rng.absorb(b"Bench-DualV2|");
    rng.absorb(params.name.as_bytes());

    let (pk_w, sk_w) = kem.keygen_deterministic(&[0x73u8; 32]);
    let (ct_w, ss_w) = kem.encaps_deterministic(&pk_w, &[0x74u8; 32]);
    assert_eq!(kem.decaps(&sk_w, &ct_w), ss_w);

    let mut kg_us = Vec::with_capacity(trials);
    let mut enc_us = Vec::with_capacity(trials);
    let mut dec_us = Vec::with_capacity(trials);
    let mut matches = 0usize;

    for _ in 0..trials {
        let mut s_kg = [0u8; 32];
        let mut s_enc = [0u8; 32];
        rng.squeeze(&mut s_kg);
        rng.squeeze(&mut s_enc);

        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_deterministic(black_box(&s_kg));
        kg_us.push(t0.elapsed().as_nanos() as f64 / 1_000.0);

        let t1 = Instant::now();
        let (ct, ss_e) = kem.encaps_deterministic(black_box(&pk), black_box(&s_enc));
        enc_us.push(t1.elapsed().as_nanos() as f64 / 1_000.0);

        let t2 = Instant::now();
        let ss_d = kem.decaps(black_box(&sk), black_box(&ct));
        dec_us.push(t2.elapsed().as_nanos() as f64 / 1_000.0);

        if ss_e == ss_d {
            matches += 1;
        }
    }
    assert_eq!(matches, trials);

    let (pk, sk) = kem.keygen_deterministic(&[0xC3u8; 32]);
    let (_, sk_other) = kem.keygen_deterministic(&[0x3Cu8; 32]);
    let mut rej = 0usize;
    let split = params.lwr.ct_bytes();
    for _ in 0..cca_iters {
        let mut s_a = [0u8; 32];
        let mut s_b = [0u8; 32];
        rng.squeeze(&mut s_a);
        rng.squeeze(&mut s_b);
        let (ct_a, ss_a) = kem.encaps_deterministic(&pk, &s_a);
        let (ct_b, ss_b) = kem.encaps_deterministic(&pk, &s_b);

        // 1. Leg-1 tamper
        let mut b1 = ct_a.clone();
        b1[(rng.next_u32() as usize) % split] ^= 0x04;
        if kem.decaps(&sk, &b1) != ss_a {
            rej += 1;
        }
        // 2. Leg-2 tamper
        let mut b2 = ct_a.clone();
        let pos2 = split + ((rng.next_u32() as usize) % (ct_a.len() - split));
        b2[pos2] ^= 0x08;
        if kem.decaps(&sk, &b2) != ss_a {
            rej += 1;
        }
        // 3. Cross-leg splice
        let mut sp = Vec::with_capacity(ct_a.len());
        sp.extend_from_slice(&ct_a[..split]);
        sp.extend_from_slice(&ct_b[split..]);
        let ss_sp = kem.decaps(&sk, &sp);
        if ss_sp != ss_a && ss_sp != ss_b {
            rej += 1;
        }
        // 4. Wrong secret key
        if kem.decaps(&sk_other, &ct_a) != ss_a {
            rej += 1;
        }
    }
    assert_eq!(rej, cca_iters * 4);

    KemBenchResult {
        name: params.name,
        pk_bytes: params.pk_bytes(),
        sk_bytes: params.sk_bytes(),
        ct_bytes: params.ct_bytes(),
        valid_matches: matches,
        trials,
        cca2_rej: rej,
        cca2_tot: cca_iters * 4,
        kg: compute_stats_us(&kg_us),
        enc: compute_stats_us(&enc_us),
        dec: compute_stats_us(&dec_us),
        py_kg_us: extract_py_mean_us(py_json, "\"track_a_aliquot_v2_kem\"", params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, "\"track_a_aliquot_v2_kem\"", params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, "\"track_a_aliquot_v2_kem\"", params.name, "decaps"),
    }
}

struct SignBenchResult {
    params: InkPoolHypercubeParams,
    valid_matches: usize,
    trials: usize,
    forgery_rej: usize,
    forgery_tot: usize,
    kg: LatencyStatsUs,
    sign: LatencyStatsUs,
    verify: LatencyStatsUs,
    py_kg_us: f64,
    py_sign_us: f64,
    py_ver_us: f64,
}

fn bench_hypercube_sign(
    params: InkPoolHypercubeParams,
    trials: usize,
    forg_iters: usize,
    py_json: &str,
) -> SignBenchResult {
    let sch = InkPoolHypercubeSign::new(params);
    let mut rng = Shake256::new();
    rng.absorb(b"Bench-HC-Sign|");
    rng.absorb(params.name.as_bytes());

    // Warm-up + deterministic/hedged check
    let (pk_w, sk_w) = sch.keygen_deterministic(&[0x61u8; 32]);
    let sig_w = sch.sign_hedged(&sk_w, b"warmup", &[0u8; 32]);
    assert_eq!(sig_w.len(), params.sig_bytes());
    assert!(sch.verify(&pk_w, b"warmup", &sig_w));
    assert_eq!(sig_w, sch.sign_hedged(&sk_w, b"warmup", &[0u8; 32]));

    let mut kg_us = Vec::with_capacity(trials);
    let mut sign_us = Vec::with_capacity(trials);
    let mut ver_us = Vec::with_capacity(trials);
    let mut matches = 0usize;

    for i in 0..trials {
        let mut s_kg = [0u8; 32];
        let mut opt = [0u8; 32];
        rng.squeeze(&mut s_kg);
        rng.squeeze(&mut opt);
        let msg = format!("InkPool-Hypercube Rust CT bench msg #{}", i);

        let t0 = Instant::now();
        let (pk, sk) = sch.keygen_deterministic(black_box(&s_kg));
        kg_us.push(t0.elapsed().as_nanos() as f64 / 1_000.0);

        let t1 = Instant::now();
        let sig = sch.sign_hedged(black_box(&sk), black_box(msg.as_bytes()), black_box(&opt));
        sign_us.push(t1.elapsed().as_nanos() as f64 / 1_000.0);

        let t2 = Instant::now();
        let ok = sch.verify(black_box(&pk), black_box(msg.as_bytes()), black_box(&sig));
        ver_us.push(t2.elapsed().as_nanos() as f64 / 1_000.0);

        assert_eq!(sig.len(), params.sig_bytes());
        if ok {
            matches += 1;
        }
    }
    assert_eq!(matches, trials);

    let (pk, sk) = sch.keygen_deterministic(&[0xD4u8; 32]);
    let (pk_other, _) = sch.keygen_deterministic(&[0x4Du8; 32]);
    let mut rej = 0usize;
    for i in 0..forg_iters {
        let mut opt = [0u8; 32];
        rng.squeeze(&mut opt);
        let msg = format!("Forgery check payload #{}", i);
        let sig = sch.sign_hedged(&sk, msg.as_bytes(), &opt);

        let mut bad_msg = msg.as_bytes().to_vec();
        bad_msg.push(b'!');
        if !sch.verify(&pk, &bad_msg, &sig) {
            rej += 1;
        }
        let mut bad_sig = sig.clone();
        let pos = (rng.next_u32() as usize) % bad_sig.len();
        bad_sig[pos] ^= 1u8 << (rng.next_u32() & 7);
        if !sch.verify(&pk, msg.as_bytes(), &bad_sig) {
            rej += 1;
        }
        if !sch.verify(&pk_other, msg.as_bytes(), &sig) {
            rej += 1;
        }
        if !sch.verify(&pk, msg.as_bytes(), &sig[..sig.len() - 1]) {
            rej += 1;
        }
    }
    assert_eq!(rej, forg_iters * 4);

    SignBenchResult {
        params,
        valid_matches: matches,
        trials,
        forgery_rej: rej,
        forgery_tot: forg_iters * 4,
        kg: compute_stats_us(&kg_us),
        sign: compute_stats_us(&sign_us),
        verify: compute_stats_us(&ver_us),
        py_kg_us: extract_py_mean_us(
            py_json,
            "\"track_b_inkpool_hypercube_sign\"",
            params.name,
            "keygen",
        ),
        py_sign_us: extract_py_mean_us(
            py_json,
            "\"track_b_inkpool_hypercube_sign\"",
            params.name,
            "sign",
        ),
        py_ver_us: extract_py_mean_us(
            py_json,
            "\"track_b_inkpool_hypercube_sign\"",
            params.name,
            "verify",
        ),
    }
}

struct PrfBenchResult {
    params: ColloidV2Params,
    trials: usize,
    eval: LatencyStatsUs,
    py_eval_us: f64,
}

fn bench_colloid_v2(params: ColloidV2Params, trials: usize, py_json: &str) -> PrfBenchResult {
    let prf = ColloidV2Prf::new(params);
    let ek = prf.expand_key(&[0x42u8; 32]);
    let zero_in = vec![0u8; params.input_bytes()];
    let z_out = prf.eval_bytes_ct(&ek, &zero_in);
    assert!(
        z_out.iter().any(|&b| b != 0),
        "{} mapped zero input to all-zero output!",
        params.name
    );

    let mut rng = Shake256::new();
    rng.absorb(b"Bench-ColloidV2|");
    rng.absorb(params.name.as_bytes());
    let mut samples_us = Vec::with_capacity(trials);
    let mut x_buf = vec![0u8; params.input_bytes()];
    for _ in 0..trials {
        rng.squeeze(&mut x_buf);
        let t0 = Instant::now();
        let out = prf.eval_bytes_ct(black_box(&ek), black_box(&x_buf));
        samples_us.push(t0.elapsed().as_nanos() as f64 / 1_000.0);
        black_box(out);
    }

    PrfBenchResult {
        params,
        trials,
        eval: compute_stats_us(&samples_us),
        py_eval_us: extract_py_mean_us(
            py_json,
            "\"track_c_colloid_v2_prf\"",
            params.name,
            "eval_latency_ms",
        ),
    }
}

// ============================================================================
// JSON Formatters (Strict RFC-8259, 0 external crates)
// ============================================================================

fn format_kem_json(b: &KemBenchResult) -> String {
    let sp_kg = ratio2(b.py_kg_us, b.kg.mean_us);
    let sp_enc = ratio2(b.py_enc_us, b.enc.mean_us);
    let sp_dec = ratio2(b.py_dec_us, b.dec.mean_us);
    format!(
        r#"    "{name}": {{
      "correctness_trials": "{vm}/{tr}",
      "cca2_tamper_rejections": "{cr}/{ct_tot}",
      "sizes_bytes": {{
        "public_key_bytes": {pk},
        "secret_key_bytes": {sk},
        "ciphertext_bytes": {ct},
        "shared_secret_bytes": 32
      }},
      "rust_latency_us": {{
        "keygen": {{ "mean_us": {kg_m}, "median_us": {kg_med}, "p95_us": {kg_p95}, "stdev_us": {kg_sd} }},
        "encaps": {{ "mean_us": {enc_m}, "median_us": {enc_med}, "p95_us": {enc_p95}, "stdev_us": {enc_sd} }},
        "decaps": {{ "mean_us": {dec_m}, "median_us": {dec_med}, "p95_us": {dec_p95}, "stdev_us": {dec_sd} }}
      }},
      "python_baseline_mean_us": {{
        "keygen_us": {py_kg},
        "encaps_us": {py_enc},
        "decaps_us": {py_dec}
      }},
      "speedup_vs_python": {{
        "keygen_x": {sp_kg},
        "encaps_x": {sp_enc},
        "decaps_x": {sp_dec}
      }}
    }}"#,
        name = b.name,
        vm = b.valid_matches,
        tr = b.trials,
        cr = b.cca2_rej,
        ct_tot = b.cca2_tot,
        pk = b.pk_bytes,
        sk = b.sk_bytes,
        ct = b.ct_bytes,
        kg_m = b.kg.mean_us,
        kg_med = b.kg.median_us,
        kg_p95 = b.kg.p95_us,
        kg_sd = b.kg.stdev_us,
        enc_m = b.enc.mean_us,
        enc_med = b.enc.median_us,
        enc_p95 = b.enc.p95_us,
        enc_sd = b.enc.stdev_us,
        dec_m = b.dec.mean_us,
        dec_med = b.dec.median_us,
        dec_p95 = b.dec.p95_us,
        dec_sd = b.dec.stdev_us,
        py_kg = b.py_kg_us,
        py_enc = b.py_enc_us,
        py_dec = b.py_dec_us,
        sp_kg = sp_kg,
        sp_enc = sp_enc,
        sp_dec = sp_dec,
    )
}

fn format_sign_json(b: &SignBenchResult) -> String {
    let sp_kg = ratio2(b.py_kg_us, b.kg.mean_us);
    let sp_sn = ratio2(b.py_sign_us, b.sign.mean_us);
    let sp_vr = ratio2(b.py_ver_us, b.verify.mean_us);
    let sig_len = b.params.sig_bytes();
    format!(
        r#"    "{name}": {{
      "protocol": "All-in-One VOLEitH over F_{{2^136}} + 1-Hot Regular Binary Syndrome",
      "correctness_trials": "{vm}/{tr}",
      "forgery_rejections": "{fr}/{ft}",
      "sizes_bytes": {{
        "public_key_bytes": {pk},
        "secret_key_bytes": {sk},
        "signature_bytes": {sig},
        "signature_mean_bytes": {sig},
        "signature_min_bytes": {sig},
        "signature_max_bytes": {sig},
        "constant_signature_length": true
      }},
      "rust_latency_us": {{
        "keygen": {{ "mean_us": {kg_m}, "median_us": {kg_med}, "p95_us": {kg_p95}, "stdev_us": {kg_sd} }},
        "sign": {{ "mean_us": {sn_m}, "median_us": {sn_med}, "p95_us": {sn_p95}, "stdev_us": {sn_sd} }},
        "verify": {{ "mean_us": {vr_m}, "median_us": {vr_med}, "p95_us": {vr_p95}, "stdev_us": {vr_sd} }}
      }},
      "python_baseline_mean_us": {{
        "keygen_us": {py_kg},
        "sign_us": {py_sn},
        "verify_us": {py_vr}
      }},
      "speedup_vs_python": {{
        "keygen_x": {sp_kg},
        "sign_x": {sp_sn},
        "verify_x": {sp_vr}
      }}
    }}"#,
        name = b.params.name,
        vm = b.valid_matches,
        tr = b.trials,
        fr = b.forgery_rej,
        ft = b.forgery_tot,
        pk = b.params.pk_bytes(),
        sk = b.params.sk_bytes(),
        sig = sig_len,
        kg_m = b.kg.mean_us,
        kg_med = b.kg.median_us,
        kg_p95 = b.kg.p95_us,
        kg_sd = b.kg.stdev_us,
        sn_m = b.sign.mean_us,
        sn_med = b.sign.median_us,
        sn_p95 = b.sign.p95_us,
        sn_sd = b.sign.stdev_us,
        vr_m = b.verify.mean_us,
        vr_med = b.verify.median_us,
        vr_p95 = b.verify.p95_us,
        vr_sd = b.verify.stdev_us,
        py_kg = b.py_kg_us,
        py_sn = b.py_sign_us,
        py_vr = b.py_ver_us,
        sp_kg = sp_kg,
        sp_sn = sp_sn,
        sp_vr = sp_vr,
    )
}

fn format_prf_json(b: &PrfBenchResult) -> String {
    let sp = ratio2(b.py_eval_us, b.eval.mean_us);
    format!(
        r#"    "{name}": {{
      "model": "Standard Model (0 ROM pre-hash!)",
      "trials": {tr},
      "input_bytes": {in_b},
      "output_bytes": {out_b},
      "rust_latency_us": {{ "mean_us": {m}, "median_us": {med}, "p95_us": {p95}, "stdev_us": {sd} }},
      "python_baseline_mean_us": {py},
      "speedup_vs_python_x": {sp}
    }}"#,
        name = b.params.name,
        tr = b.trials,
        in_b = b.params.input_bytes(),
        out_b = b.params.output_bytes(),
        m = b.eval.mean_us,
        med = b.eval.median_us,
        p95 = b.eval.p95_us,
        sd = b.eval.stdev_us,
        py = b.py_eval_us,
        sp = sp,
    )
}

fn format_dudect_json(d: &DudectResult) -> String {
    format!(
        r#"    "{name}": {{
      "total_measurements": {tot},
      "class0_mean_ns": {c0},
      "class1_mean_ns": {c1},
      "welch_t_statistic": {tc},
      "welch_abs_t": {at},
      "welch_t_uncropped_raw": {tr},
      "threshold_limit": 4.5,
      "constant_time_pass": {pass}
    }}"#,
        name = d.label,
        tot = d.total_measurements,
        c0 = d.class0_mean_ns,
        c1 = d.class1_mean_ns,
        tc = d.welch_t_cropped,
        at = d.welch_abs_t,
        tr = d.welch_t_raw,
        pass = if d.passed_threshold_4_5 { "true" } else { "false" },
    )
}

fn main() {
    let wall_start = Instant::now();
    println!("==========================================================================================");
    println!(
        "inkpool_v2_rs (avx2={}, sse2={}): Phase 2 Zero-Unsafe, Zero-Dep CT Rust Suite & Dudect Audit",
        cfg!(target_feature = "avx2"),
        cfg!(target_feature = "sse2")
    );
    println!("==========================================================================================");

    let py_bench_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../results/phase2_python_benchmarks.json");
    let py_json = fs::read_to_string(&py_bench_path)
        .expect("Failed to read results/phase2_python_benchmarks.json");

    // ------------------------------------------------------------------------
    // [1/6] Bit-Exact Python <-> Rust Cross-Compatibility Parity (9/9)
    // ------------------------------------------------------------------------
    println!("[1/6] Verifying 9/9 bit-exact Python <-> Rust cross-compatibility vectors...");
    let parity = verify_python_rust_parity(&py_json);
    for (name, ok) in &parity {
        println!("      PASS {:32} -> bit-exact parity = {}", name, ok);
    }

    // ------------------------------------------------------------------------
    // [2/6] Breakthrough 3A: Keccak-4x & CT GGM Seed Tree Microbenchmarks
    // ------------------------------------------------------------------------
    println!("[2/6] Benchmarking Breakthrough 3A (Keccak-4x SWAR/AVX2 vs 1-lane & CT GGM trees)...");
    let k4 = bench_keccak4x_and_ggm();
    println!(
        "      4 x Keccak-f[1600]:   1-lane={:7.1}ns | Keccak-4x={:7.1}ns | Speedup={:.2}x",
        k4.perm_1x_ns,
        k4.perm_4x_ns,
        ratio2(k4.perm_1x_ns, k4.perm_4x_ns)
    );
    println!(
        "      4 x SHAKE256-32B:     1-lane={:7.1}ns | Keccak-4x={:7.1}ns | Speedup={:.2}x",
        k4.hash32_1x_ns,
        k4.hash32_4x_ns,
        ratio2(k4.hash32_1x_ns, k4.hash32_4x_ns)
    );
    println!(
        "      4 x 4KB SHAKE256 XOF: 1-lane={:7.2}us | Keccak-4x={:7.2}us | Speedup={:.2}x",
        k4.xof4k_1x_us,
        k4.xof4k_4x_us,
        ratio2(k4.xof4k_1x_us, k4.xof4k_4x_us)
    );
    println!(
        "      N=256 (D=8) GGM Tree: Prover={:.2}us/rnd (tau=17 -> {:.2}ms) | Verifier={:.2}us/rnd ({:.2}ms)",
        k4.ggm_prover_us,
        (k4.ggm_prover_us * 17.0) / 1000.0,
        k4.ggm_verifier_us,
        (k4.ggm_verifier_us * 17.0) / 1000.0
    );

    // ------------------------------------------------------------------------
    // [3/6] Track A: Aliquot-v2-Expander-KEM & Aliquot-v2-Dual-KEM
    // ------------------------------------------------------------------------
    println!("[3/6] Running Track A (Aliquot-v2-Expander-KEM & Dual-KEM) integrity, CCA2 & latency...");
    let mut kem_results = Vec::new();
    let mut push_kem = |r: KemBenchResult| {
        println!(
            "      PASS {:28} | {:5}/{:<2} valid, {:2}/{:<2} CCA2 | ct={:6}B | KG={:8.1}us Enc={:8.1}us Dec={:8.1}us",
            r.name,
            r.valid_matches,
            r.trials,
            r.cca2_rej,
            r.cca2_tot,
            r.ct_bytes,
            r.kg.mean_us,
            r.enc.mean_us,
            r.dec.mean_us
        );
        kem_results.push(r);
    };
    push_kem(bench_expander_kem(ALIQUOT_EXP_TOY, 50, 20, &py_json));
    push_kem(bench_expander_kem(ALIQUOT_EXP_MED, 30, 15, &py_json));
    push_kem(bench_expander_kem(ALIQUOT_EXP_128, 15, 10, &py_json));
    push_kem(bench_expander_kem(ALIQUOT_EXP_128_RS74, 10, 5, &py_json));
    push_kem(bench_lwr_kem(ALIQUOT_LWR_128, 30, 15, &py_json));
    push_kem(bench_dual_kem(ALIQUOT_V2_DUAL_MED, 25, 15, &py_json));
    push_kem(bench_dual_kem(ALIQUOT_V2_DUAL_128, 15, 10, &py_json));

    // ------------------------------------------------------------------------
    // [4/6] Track B: InkPool-Hypercube-Sign (4,941 B VOLEitH over F_{2^136})
    // ------------------------------------------------------------------------
    println!("[4/6] Running Track B (InkPool-Hypercube-Sign: 4,941 B VOLEitH) integrity, forgery & latency...");
    let sign_results = vec![
        bench_hypercube_sign(INKPOOL_HC_TOY, 50, 20, &py_json),
        bench_hypercube_sign(INKPOOL_HC_128, 30, 20, &py_json),
        bench_hypercube_sign(INKPOOL_HC_128_COMPACT_PK128, 20, 10, &py_json),
    ];
    for r in &sign_results {
        println!(
            "      PASS {:32} | {:2}/{:<2} valid, {:2}/{:<2} forg | pk={:3}B sig={:4}B | KG={:6.1}us Sign={:7.1}us Ver={:7.1}us",
            r.params.name,
            r.valid_matches,
            r.trials,
            r.forgery_rej,
            r.forgery_tot,
            r.params.pk_bytes(),
            r.params.sig_bytes(),
            r.kg.mean_us,
            r.sign.mean_us,
            r.verify.mean_us
        );
    }

    // ------------------------------------------------------------------------
    // [5/6] Track C: Standard-Model (0-ROM) Colloid-v2-PRF
    // ------------------------------------------------------------------------
    println!("[5/6] Running Track C (Standard-Model 0-ROM Colloid-v2-PRF) benchmarks...");
    let prf_results = vec![
        bench_colloid_v2(COLLOID_V2_MOD232_TOY, 500, &py_json),
        bench_colloid_v2(COLLOID_V2_MOD232_128, 500, &py_json),
        bench_colloid_v2(COLLOID_V2_MOD235_TOY, 500, &py_json),
        bench_colloid_v2(COLLOID_V2_MOD235_128, 500, &py_json),
    ];
    for r in &prf_results {
        println!(
            "      PASS {:28} | 0-ROM Standard Model | mean={:6.2}us (median={:6.2}us)",
            r.params.name, r.eval.mean_us, r.eval.median_us
        );
    }

    // ------------------------------------------------------------------------
    // [6/6] 5,000-Trial Paired Dudect Welch's t-Test Audits (7 x 5,000 = 35,000!)
    // ------------------------------------------------------------------------
    println!("[6/6] Running 7 x 5,000-Trial Paired Dudect Welch's t-Test Audits (|t| < 4.5)...");
    let mut dudect_results = Vec::new();
    let corpus_len = 64usize;
    let mut record_dudect = |d: DudectResult| {
        println!(
            "      {:34} | N={} | c0={:10.1}ns vs c1={:10.1}ns | Welch |t| = {:.4} < 4.5 -> {}",
            d.label,
            d.total_measurements,
            d.class0_mean_ns,
            d.class1_mean_ns,
            d.welch_abs_t,
            if d.passed_threshold_4_5 { "PASS" } else { "FAIL" }
        );
        assert!(
            d.passed_threshold_4_5,
            "Dudect Welch |t| exceeded 4.5 on {}: {}",
            d.label, d.welch_abs_t
        );
        dudect_results.push(d);
    };

    // Audit 1: Aliquot-v2-Expander-Med Decaps (Valid vs Tampered CT — CT Confidence-Erasure FWHT + Erasure-Error RS + M4RI + 2-hop FO)
    {
        let kem = AliquotExpanderKem::new(ALIQUOT_EXP_MED);
        let (pk, sk) = kem.keygen_deterministic(&[0x91u8; 32]);
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-ExpMed|");
        let mut valid = Vec::with_capacity(corpus_len);
        let mut invalid = Vec::with_capacity(corpus_len);
        for _ in 0..corpus_len {
            let mut ms = [0u8; 32];
            rng.squeeze(&mut ms);
            let (ct, _) = kem.encaps_deterministic(&pk, &ms);
            let mut bad = ct.clone();
            let pos = (rng.next_u32() as usize) % bad.len();
            bad[pos] ^= 0xA5;
            valid.push(ct);
            invalid.push(bad);
        }
        record_dudect(run_paired_dudect(
            "Aliquot-v2-Expander-Med_Decaps",
            corpus_len,
            5_000,
            |i| kem.decaps(black_box(&sk), black_box(&valid[i])),
            |i| kem.decaps(black_box(&sk), black_box(&invalid[i])),
        ));
    }

    // Audit 2: Aliquot-LWR-128 Decaps (Full 128-bit Valid vs Tampered CT with 4-way Shake256x4)
    {
        let kem = AliquotLwrKem::new(ALIQUOT_LWR_128);
        let (pk, sk) = kem.keygen_deterministic(&[0x92u8; 32]);
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-Lwr128|");
        let mut valid = Vec::with_capacity(corpus_len);
        let mut invalid = Vec::with_capacity(corpus_len);
        for _ in 0..corpus_len {
            let mut ms = [0u8; 32];
            rng.squeeze(&mut ms);
            let (ct, _) = kem.encaps_deterministic(&pk, &ms);
            let mut bad = ct.clone();
            let pos = (rng.next_u32() as usize) % bad.len();
            bad[pos] ^= 0x5A;
            valid.push(ct);
            invalid.push(bad);
        }
        record_dudect(run_paired_dudect(
            "Aliquot-LWR-128_Decaps",
            corpus_len,
            5_000,
            |i| kem.decaps(black_box(&sk), black_box(&valid[i])),
            |i| kem.decaps(black_box(&sk), black_box(&invalid[i])),
        ));
    }

    // Audit 3: Aliquot-v2-Dual-KEM-Med Decaps (Valid vs Cross-Leg Spliced CT)
    {
        let kem = AliquotV2DualKem::new(ALIQUOT_V2_DUAL_MED);
        let (pk, sk) = kem.keygen_deterministic(&[0x93u8; 32]);
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-DualV2Med|");
        let mut valid = Vec::with_capacity(corpus_len);
        let mut invalid = Vec::with_capacity(corpus_len);
        let split = ALIQUOT_V2_DUAL_MED.lwr.ct_bytes();
        for _ in 0..corpus_len {
            let mut m1 = [0u8; 32];
            let mut m2 = [0u8; 32];
            rng.squeeze(&mut m1);
            rng.squeeze(&mut m2);
            let (ct_a, _) = kem.encaps_deterministic(&pk, &m1);
            let (ct_b, _) = kem.encaps_deterministic(&pk, &m2);
            let mut sp = Vec::with_capacity(ct_a.len());
            sp.extend_from_slice(&ct_a[..split]);
            sp.extend_from_slice(&ct_b[split..]);
            valid.push(ct_a);
            invalid.push(sp);
        }
        record_dudect(run_paired_dudect(
            "Aliquot-v2-Dual-KEM-Med_Decaps",
            corpus_len,
            5_000,
            |i| kem.decaps(black_box(&sk), black_box(&valid[i])),
            |i| kem.decaps(black_box(&sk), black_box(&invalid[i])),
        ));
    }

    // Audit 4: InkPool-Hypercube-Sign-Toy Sign (Secret Key A vs Secret Key B)
    {
        let sch = InkPoolHypercubeSign::new(INKPOOL_HC_TOY);
        let (_, sk_a) = sch.keygen_deterministic(&[0x01u8; 32]);
        let (_, sk_b) = sch.keygen_deterministic(&[0xFEu8; 32]);
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-HCToy|");
        let mut msgs = Vec::with_capacity(corpus_len);
        let mut opts = Vec::with_capacity(corpus_len);
        for _ in 0..corpus_len {
            let mut m = [0u8; 32];
            let mut o = [0u8; 32];
            rng.squeeze(&mut m);
            rng.squeeze(&mut o);
            msgs.push(m);
            opts.push(o);
        }
        record_dudect(run_paired_dudect(
            "InkPool-Hypercube-Sign-Toy_Sign",
            corpus_len,
            5_000,
            |i| sch.sign_hedged(black_box(&sk_a), black_box(&msgs[i]), black_box(&opts[i])),
            |i| sch.sign_hedged(black_box(&sk_b), black_box(&msgs[i]), black_box(&opts[i])),
        ));
    }

    // Audit 5: InkPool-Hypercube-Sign-128 Sign (FULL 128-bit 4,941 B VOLEitH Key A vs Key B!)
    {
        let sch = InkPoolHypercubeSign::new(INKPOOL_HC_128);
        let (_, sk_a) = sch.keygen_deterministic(&[0x15u8; 32]);
        let (_, sk_b) = sch.keygen_deterministic(&[0xEAu8; 32]);
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-HC128|");
        let mut msgs = Vec::with_capacity(corpus_len);
        let mut opts = Vec::with_capacity(corpus_len);
        for _ in 0..corpus_len {
            let mut m = [0u8; 32];
            let mut o = [0u8; 32];
            rng.squeeze(&mut m);
            rng.squeeze(&mut o);
            msgs.push(m);
            opts.push(o);
        }
        record_dudect(run_paired_dudect(
            "InkPool-Hypercube-Sign-128_Sign",
            corpus_len,
            5_000,
            |i| sch.sign_hedged(black_box(&sk_a), black_box(&msgs[i]), black_box(&opts[i])),
            |i| sch.sign_hedged(black_box(&sk_b), black_box(&msgs[i]), black_box(&opts[i])),
        ));
    }

    // Audit 6: Colloid-v2-PRF-Mod232-128 Eval (0-ROM Standard Model: Chosen All-Zero vs Random Input)
    {
        let prf = ColloidV2Prf::new(COLLOID_V2_MOD232_128);
        let ek = prf.expand_key(&[0x42u8; 32]);
        let zero_in = [0u8; 32];
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-CV2-232|");
        let mut rand_ins = Vec::with_capacity(corpus_len);
        for _ in 0..corpus_len {
            let mut x = [0u8; 32];
            rng.squeeze(&mut x);
            rand_ins.push(x);
        }
        record_dudect(run_paired_dudect(
            "Colloid-v2-PRF-Mod232-128_Eval",
            corpus_len,
            5_000,
            |_i| prf.eval_bytes_ct(black_box(&ek), black_box(&zero_in)),
            |i| prf.eval_bytes_ct(black_box(&ek), black_box(&rand_ins[i])),
        ));
    }

    // Audit 7: Colloid-v2-PRF-Mod235-128 Eval (0-ROM Standard Model: Chosen All-Zero vs Random Input)
    {
        let prf = ColloidV2Prf::new(COLLOID_V2_MOD235_128);
        let ek = prf.expand_key(&[0x42u8; 32]);
        let zero_in = [0u8; 32];
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-CV2-235|");
        let mut rand_ins = Vec::with_capacity(corpus_len);
        for _ in 0..corpus_len {
            let mut x = [0u8; 32];
            rng.squeeze(&mut x);
            rand_ins.push(x);
        }
        record_dudect(run_paired_dudect(
            "Colloid-v2-PRF-Mod235-128_Eval",
            corpus_len,
            5_000,
            |_i| prf.eval_bytes_ct(black_box(&ek), black_box(&zero_in)),
            |i| prf.eval_bytes_ct(black_box(&ek), black_box(&rand_ins[i])),
        ));
    }

    let total_wall_s = (wall_start.elapsed().as_secs_f64() * 1000.0).round() / 1000.0;

    // Lookup key Phase 2 128-bit benchmarks for Phase 1 comparison block
    let exp128 = kem_results
        .iter()
        .find(|r| r.name == "Aliquot-v2-Expander-128")
        .unwrap();
    let dual128 = kem_results
        .iter()
        .find(|r| r.name == "Aliquot-v2-Dual-KEM-128")
        .unwrap();
    let hc128 = sign_results
        .iter()
        .find(|r| r.params.name == "InkPool-Hypercube-Sign-128")
        .unwrap();
    let cv232 = prf_results
        .iter()
        .find(|r| r.params.name == "Colloid-v2-PRF-Mod232-128")
        .unwrap();
    let max_dudect_abs_t = dudect_results
        .iter()
        .map(|d| d.welch_abs_t)
        .fold(0.0f64, f64::max);

    let parity_json: Vec<String> = parity
        .iter()
        .map(|(n, ok)| format!("    \"{}\": {}", n, ok))
        .collect();
    let kem_json: Vec<String> = kem_results.iter().map(format_kem_json).collect();
    let sign_json: Vec<String> = sign_results.iter().map(format_sign_json).collect();
    let prf_json: Vec<String> = prf_results.iter().map(format_prf_json).collect();
    let dudect_json: Vec<String> = dudect_results.iter().map(format_dudect_json).collect();

    let json_doc = format!(
        r#"{{
  "crate": "inkpool_v2_rs",
  "safety_guarantees": {{
    "forbid_unsafe_code": true,
    "external_dependencies_count": 0,
    "cyclic_or_cyclotomic_rings": 0,
    "algebraic_trapdoors": 0,
    "rejection_sampling_aborts": 0,
    "colloid_v2_rom_required": false,
    "target_avx2_enabled": {avx2},
    "keccak_4x_lane_parallel_fips202": true,
    "constant_time_primitives": [
      "keccak_f1600_x4 / Shake128x4 / Shake256x4 (4-way lane-parallel safe-Rust SIMD FIPS-202)",
      "expand_ggm_tree / extract_ggm_copath_ct (oblivious binary GGM seed tree extraction)",
      "ct_sample_fixed_weight_indices_4x (4-way constant-time Robert Floyd subset sampler)",
      "rm17_decode_confidence_erasure_ct (branchless 7-stage FWHT with spin-glass confidence erasure)",
      "ReedSolomonCt::decode_erasure_ct (table-free Blahut/Forney erasure-error Berlekamp-Massey + Chien + Forney)",
      "gf2_136_mul_ct / tag_bits136_to_field_ct (constant-time F_{{2^8}}[Y]/(Y^17+Y+0x02) VOLEitH arithmetic)",
      "ColloidV2Prf::eval_bytes_ct (0-ROM bit-sliced popcnt Z_2 -> Z_3 -> Z_2/Z_5 evaluation)",
      "std::hint::black_box optimization barriers"
    ]
  }},
  "total_wall_seconds": {wall},
  "breakthrough_3a_keccak4x_and_ggm_microbenchmarks": {{
    "keccak_f1600_4lanes_ns": {{
      "scalar_1lane_x4_ns": {p1},
      "keccak4x_ns": {p4},
      "speedup_x": {psp}
    }},
    "shake256_short_32b_4lanes_ns": {{
      "scalar_1lane_x4_ns": {h1},
      "keccak4x_ns": {h4},
      "speedup_x": {hsp}
    }},
    "shake256_xof_4kb_4lanes_us": {{
      "scalar_1lane_x4_us": {x1},
      "keccak4x_us": {x4},
      "speedup_x": {xsp}
    }},
    "ggm_seed_tree_n256_d8": {{
      "prover_expand_plus_ct_copath_us": {gp},
      "verifier_reconstruct_255_leaves_us": {gv},
      "tau17_prover_total_ms": {gp17},
      "tau17_verifier_total_ms": {gv17}
    }}
  }},
  "python_rust_bit_exact_parity": {{
{parity}
  }},
  "track_a_aliquot_v2_kem": {{
{kem}
  }},
  "track_b_inkpool_hypercube_sign": {{
{sign}
  }},
  "track_c_colloid_v2_prf": {{
{prf}
  }},
  "phase1_vs_phase2_breakthrough_comparisons": {{
    "Aliquot-v2-Expander-128_vs_Phase1_Aliquot-Bin-128": {{
      "phase1_ct_bytes": 656640,
      "phase2_ct_bytes": {exp_ct},
      "ct_bytes_saved": {exp_ct_saved},
      "phase1_xof_stream_mb": 256.0,
      "phase2_xof_stream_mb": 30.9357,
      "xof_bandwidth_reduction_x": 8.28,
      "phase1_rust_keygen_us": 6743382.73,
      "phase2_rust_keygen_us": {exp_kg},
      "rust_keygen_speedup_x": {exp_kg_sp},
      "phase1_rust_encaps_us": 3223891.7,
      "phase2_rust_encaps_us": {exp_enc},
      "rust_encaps_speedup_x": {exp_enc_sp},
      "phase1_rust_decaps_us": 3030245.57,
      "phase2_rust_decaps_us": {exp_dec},
      "rust_decaps_speedup_x": {exp_dec_sp}
    }},
    "Aliquot-v2-Dual-KEM-128_vs_Phase1_Aliquot-Dual-KEM-128": {{
      "phase1_ct_bytes": 674720,
      "phase2_ct_bytes": {dual_ct},
      "ct_bytes_saved": {dual_ct_saved},
      "phase1_rust_keygen_us": 6799450.53,
      "phase2_rust_keygen_us": {dual_kg},
      "rust_keygen_speedup_x": {dual_kg_sp},
      "phase1_rust_encaps_us": 3385871.17,
      "phase2_rust_encaps_us": {dual_enc},
      "rust_encaps_speedup_x": {dual_enc_sp},
      "phase1_rust_decaps_us": 3838489.9,
      "phase2_rust_decaps_us": {dual_dec},
      "rust_decaps_speedup_x": {dual_dec_sp}
    }},
    "InkPool-Hypercube-Sign-128_vs_Phase1_InkPool-Sign-128-Paired": {{
      "phase1_sig_bytes": 41024,
      "orthos_sign_128_sig_bytes": 38816,
      "phase2_sig_bytes": {hc_sig},
      "sig_size_reduction_vs_phase1_x": {hc_sz_sp},
      "sig_size_reduction_vs_orthos_x": {hc_orthos_sp},
      "sig_bytes_saved_vs_phase1": {hc_saved},
      "phase1_rust_keygen_us": 809.8,
      "phase2_rust_keygen_us": {hc_kg},
      "rust_keygen_speedup_x": {hc_kg_sp},
      "phase1_rust_sign_us": 88691.53,
      "phase2_rust_sign_us": {hc_sn},
      "rust_sign_speedup_x": {hc_sn_sp},
      "phase1_rust_verify_us": 53621.3,
      "phase2_rust_verify_us": {hc_vr},
      "rust_verify_speedup_x": {hc_vr_sp}
    }},
    "Colloid-v2-PRF-Mod232-128_vs_Phase1_Colloid-wPRF-Mod23-128": {{
      "phase1_rom_required": true,
      "phase2_rom_required": false,
      "phase1_rust_eval_us": 27.52,
      "phase2_rust_eval_us": {cv_us},
      "rust_eval_speedup_x": {cv_sp}
    }}
  }},
  "dudect_summary": {{
    "audits_passed": "7/7",
    "total_paired_measurements": 35000,
    "max_abs_welch_t": {max_t},
    "threshold_limit": 4.5
  }},
  "dudect_constant_time_audit": {{
{dudect}
  }}
}}
"#,
        avx2 = if cfg!(target_feature = "avx2") { "true" } else { "false" },
        wall = total_wall_s,
        p1 = k4.perm_1x_ns,
        p4 = k4.perm_4x_ns,
        psp = ratio2(k4.perm_1x_ns, k4.perm_4x_ns),
        h1 = k4.hash32_1x_ns,
        h4 = k4.hash32_4x_ns,
        hsp = ratio2(k4.hash32_1x_ns, k4.hash32_4x_ns),
        x1 = k4.xof4k_1x_us,
        x4 = k4.xof4k_4x_us,
        xsp = ratio2(k4.xof4k_1x_us, k4.xof4k_4x_us),
        gp = k4.ggm_prover_us,
        gv = k4.ggm_verifier_us,
        gp17 = round2((k4.ggm_prover_us * 17.0) / 1000.0),
        gv17 = round2((k4.ggm_verifier_us * 17.0) / 1000.0),
        parity = parity_json.join(",\n"),
        kem = kem_json.join(",\n"),
        sign = sign_json.join(",\n"),
        prf = prf_json.join(",\n"),
        exp_ct = exp128.ct_bytes,
        exp_ct_saved = 656640usize - exp128.ct_bytes,
        exp_kg = exp128.kg.mean_us,
        exp_kg_sp = ratio2(6743382.73, exp128.kg.mean_us),
        exp_enc = exp128.enc.mean_us,
        exp_enc_sp = ratio2(3223891.70, exp128.enc.mean_us),
        exp_dec = exp128.dec.mean_us,
        exp_dec_sp = ratio2(3030245.57, exp128.dec.mean_us),
        dual_ct = dual128.ct_bytes,
        dual_ct_saved = 674720usize - dual128.ct_bytes,
        dual_kg = dual128.kg.mean_us,
        dual_kg_sp = ratio2(6799450.53, dual128.kg.mean_us),
        dual_enc = dual128.enc.mean_us,
        dual_enc_sp = ratio2(3385871.17, dual128.enc.mean_us),
        dual_dec = dual128.dec.mean_us,
        dual_dec_sp = ratio2(3838489.90, dual128.dec.mean_us),
        hc_sig = hc128.params.sig_bytes(),
        hc_sz_sp = ratio2(41024.0, hc128.params.sig_bytes() as f64),
        hc_orthos_sp = ratio2(38816.0, hc128.params.sig_bytes() as f64),
        hc_saved = 41024usize - hc128.params.sig_bytes(),
        hc_kg = hc128.kg.mean_us,
        hc_kg_sp = ratio2(809.80, hc128.kg.mean_us),
        hc_sn = hc128.sign.mean_us,
        hc_sn_sp = ratio2(88691.53, hc128.sign.mean_us),
        hc_vr = hc128.verify.mean_us,
        hc_vr_sp = ratio2(53621.30, hc128.verify.mean_us),
        cv_us = cv232.eval.mean_us,
        cv_sp = ratio2(27.52, cv232.eval.mean_us),
        max_t = max_dudect_abs_t,
        dudect = dudect_json.join(",\n"),
    );

    let out_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../results/phase2_rust_ct_benchmarks.json");
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("Failed to create results directory");
    }
    fs::write(&out_path, json_doc).expect("Failed to write phase2_rust_ct_benchmarks.json");

    println!("==========================================================================================");
    println!(
        "ALL INKPOOL_V2_RS TESTS, 9/9 PARITY & 35,000 DUDECT MEASUREMENTS PASSED in {:.3}s -> {}",
        total_wall_s,
        out_path.display()
    );
    println!("==========================================================================================");
}
