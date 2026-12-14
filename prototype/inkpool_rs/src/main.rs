#![forbid(unsafe_code)]

//! `inkpool_rs` — Zero-Unsafe, Zero-Dependency, Constant-Time Rust Reference Suite,
//! Python<->Rust Bit-Exact Cross-Compatibility Verifier, Microsecond Benchmark Runner,
//! and 5,000-Trial Dudect Welch's t-Test Side-Channel Audit.

use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::time::Instant;

use inkpool_rs::aliquot_kem::{
    AliquotBinKem, AliquotBinParams, AliquotDualKem, AliquotDualParams, AliquotLwrKem,
    AliquotLwrParams, ALIQUOT_BIN_128, ALIQUOT_BIN_128_L1, ALIQUOT_BIN_MED, ALIQUOT_BIN_TOY,
    ALIQUOT_DUAL_128, ALIQUOT_DUAL_MED, ALIQUOT_DUAL_TOY, ALIQUOT_LWR_128, ALIQUOT_LWR_MED,
    ALIQUOT_LWR_TOY,
};
use inkpool_rs::colloid_prf::{ColloidPrfMod23, COLLOID_WPRF_MOD23_128};
use inkpool_rs::dudect::{compute_stats_us, run_paired_dudect, DudectResult, LatencyStatsUs};
use inkpool_rs::inkpool_sign::{
    InkPoolSign, InkPoolSignParams, SignMode, INKPOOL_SIGN_128, INKPOOL_SIGN_128_PAIRED,
    INKPOOL_SIGN_MED, INKPOOL_SIGN_MED_PAIRED, INKPOOL_SIGN_TOY, INKPOOL_SIGN_TOY_PAIRED,
};
use inkpool_rs::shake256::{shake256_once, Shake256};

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

/// Minimal dependency-free extractor for a string value `"key": "value"` inside a named JSON block.
fn extract_json_str(json: &str, block_name: &str, key: &str) -> Option<String> {
    let b_needle = format!("\"{}\"", block_name);
    let b_pos = json.find(&b_needle)?;
    let sub = &json[b_pos..];
    let k_needle = format!("\"{}\": \"", key);
    let k_pos = sub.find(&k_needle)?;
    let rest = &sub[k_pos + k_needle.len()..];
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

/// Minimal dependency-free extractor for a float inside `"block": { ... "op": { "mean_ms": X } }`.
fn extract_py_mean_us(json: &str, scheme: &str, op: &str) -> f64 {
    let start = json.find("\"track_a_aliquot_kem\"").unwrap_or(0);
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
    (ms * 1000.0 * 100.0).round() / 100.0
}

fn verify_python_rust_parity(py_json: &str) -> Vec<(String, bool)> {
    let s_kg = [0x11u8; 32];
    let s_enc = [0x22u8; 32];
    let s_opt = [0x33u8; 32];
    let msg = b"InkPool-CrossCompat-Vector-v1";
    let mut results = Vec::new();

    // 1. Aliquot-Bin-Toy
    {
        let kem = AliquotBinKem::new(ALIQUOT_BIN_TOY);
        let (pk, sk) = kem.keygen_deterministic(&s_kg);
        let (ct, ss) = kem.encaps_deterministic(&pk, &s_enc);
        assert_eq!(kem.decaps(&sk, &ct), ss);
        let ok = extract_json_str(py_json, "Aliquot-Bin-Toy", "pk_hash").as_deref() == Some(h16_hex(&pk).as_str())
            && extract_json_str(py_json, "Aliquot-Bin-Toy", "ct_hash").as_deref() == Some(h16_hex(&ct).as_str())
            && extract_json_str(py_json, "Aliquot-Bin-Toy", "ss_hex").as_deref() == Some(to_hex(&ss).as_str());
        assert!(ok, "Python <-> Rust parity MISMATCH on Aliquot-Bin-Toy!");
        results.push(("Aliquot-Bin-Toy".to_string(), ok));
    }

    // 2. Aliquot-LWR-Toy
    {
        let kem = AliquotLwrKem::new(ALIQUOT_LWR_TOY);
        let (pk, sk) = kem.keygen_deterministic(&s_kg);
        let (ct, ss) = kem.encaps_deterministic(&pk, &s_enc);
        assert_eq!(kem.decaps(&sk, &ct), ss);
        let ok = extract_json_str(py_json, "Aliquot-LWR-Toy", "pk_hash").as_deref() == Some(h16_hex(&pk).as_str())
            && extract_json_str(py_json, "Aliquot-LWR-Toy", "ct_hash").as_deref() == Some(h16_hex(&ct).as_str())
            && extract_json_str(py_json, "Aliquot-LWR-Toy", "ss_hex").as_deref() == Some(to_hex(&ss).as_str());
        assert!(ok, "Python <-> Rust parity MISMATCH on Aliquot-LWR-Toy!");
        results.push(("Aliquot-LWR-Toy".to_string(), ok));
    }

    // 3. Aliquot-Dual-KEM-Toy
    {
        let kem = AliquotDualKem::new(ALIQUOT_DUAL_TOY);
        let (pk, sk) = kem.keygen_deterministic(&s_kg);
        let (ct, ss) = kem.encaps_deterministic(&pk, &s_enc);
        assert_eq!(kem.decaps(&sk, &ct), ss);
        let ok = extract_json_str(py_json, "Aliquot-Dual-KEM-Toy", "pk_hash").as_deref() == Some(h16_hex(&pk).as_str())
            && extract_json_str(py_json, "Aliquot-Dual-KEM-Toy", "ct_hash").as_deref() == Some(h16_hex(&ct).as_str())
            && extract_json_str(py_json, "Aliquot-Dual-KEM-Toy", "ss_hex").as_deref() == Some(to_hex(&ss).as_str());
        assert!(ok, "Python <-> Rust parity MISMATCH on Aliquot-Dual-KEM-Toy!");
        results.push(("Aliquot-Dual-KEM-Toy".to_string(), ok));
    }

    // 4. InkPool-Sign-Toy & Paired
    for params in [INKPOOL_SIGN_TOY, INKPOOL_SIGN_TOY_PAIRED] {
        let sch = InkPoolSign::new(params);
        let (pk, sk) = sch.keygen_deterministic(&s_kg);
        let sig = sch.sign_hedged(&sk, msg, &s_opt);
        assert!(sch.verify(&pk, msg, &sig));
        let ok = extract_json_str(py_json, params.name, "pk_hash").as_deref() == Some(h16_hex(&pk).as_str())
            && extract_json_str(py_json, params.name, "sig_hash").as_deref() == Some(h16_hex(&sig).as_str());
        assert!(ok, "Python <-> Rust parity MISMATCH on {}!", params.name);
        results.push((params.name.to_string(), ok));
    }

    // 5. Colloid-wPRF-Mod23-128 (ROM-hardened)
    {
        let mut seed_b = [0u8; 32];
        let tag = b"Colloid-PRF-Mod23-PublicB-v1";
        seed_b[..tag.len()].copy_from_slice(tag);
        let prf = ColloidPrfMod23::new(COLLOID_WPRF_MOD23_128, &seed_b);
        let k = prf.expand_key(&[0x42u8; 32]);
        let trits = prf.eval_prf_rom_trits_ct(&k, &[0x55u8; 48]);
        let ok = extract_json_str(py_json, "Colloid-wPRF-Mod23-128", "rom_trits_hash").as_deref()
            == Some(h16_hex(&trits).as_str());
        assert!(ok, "Python <-> Rust parity MISMATCH on Colloid-wPRF-Mod23-128!");
        results.push(("Colloid-wPRF-Mod23-128".to_string(), ok));
    }

    results
}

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

fn bench_bin_kem(params: AliquotBinParams, trials: usize, cca_iters: usize, py_json: &str) -> KemBenchResult {
    let kem = AliquotBinKem::new(params);
    let mut rng = Shake256::new();
    rng.absorb(b"Bench-Bin|");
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
        py_kg_us: extract_py_mean_us(py_json, params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, params.name, "decaps"),
    }
}

fn bench_lwr_kem(params: AliquotLwrParams, trials: usize, cca_iters: usize, py_json: &str) -> KemBenchResult {
    let kem = AliquotLwrKem::new(params);
    let mut rng = Shake256::new();
    rng.absorb(b"Bench-LWR|");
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
        py_kg_us: extract_py_mean_us(py_json, params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, params.name, "decaps"),
    }
}

fn bench_dual_kem(params: AliquotDualParams, trials: usize, cca_iters: usize, py_json: &str) -> KemBenchResult {
    let kem = AliquotDualKem::new(params);
    let mut rng = Shake256::new();
    rng.absorb(b"Bench-Dual|");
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
        // 4. Wrong sk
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
        py_kg_us: extract_py_mean_us(py_json, params.name, "keygen"),
        py_enc_us: extract_py_mean_us(py_json, params.name, "encaps"),
        py_dec_us: extract_py_mean_us(py_json, params.name, "decaps"),
    }
}

struct SignBenchResult {
    params: InkPoolSignParams,
    valid_matches: usize,
    trials: usize,
    forgery_rej: usize,
    forgery_tot: usize,
    mean_sig_bytes: f64,
    min_sig_bytes: usize,
    max_sig_bytes: usize,
    kg: LatencyStatsUs,
    sign: LatencyStatsUs,
    verify: LatencyStatsUs,
    py_kg_us: f64,
    py_sign_us: f64,
    py_ver_us: f64,
}

fn bench_sign(params: InkPoolSignParams, trials: usize, forg_iters: usize, py_json: &str) -> SignBenchResult {
    let sch = InkPoolSign::new(params);
    let mut rng = Shake256::new();
    rng.absorb(b"Bench-Sign|");
    rng.absorb(params.name.as_bytes());

    let mut kg_us = Vec::with_capacity(trials);
    let mut sn_us = Vec::with_capacity(trials);
    let mut vr_us = Vec::with_capacity(trials);
    let mut sig_lens = Vec::with_capacity(trials);
    let mut matches = 0usize;

    for i in 0..trials {
        let mut s_kg = [0u8; 32];
        let mut opt = [0u8; 32];
        rng.squeeze(&mut s_kg);
        rng.squeeze(&mut opt);
        let msg = format!("InkPool-Sign Rust CT msg #{}", i);

        let t0 = Instant::now();
        let (pk, sk) = sch.keygen_deterministic(black_box(&s_kg));
        kg_us.push(t0.elapsed().as_nanos() as f64 / 1_000.0);

        let t1 = Instant::now();
        let sig = sch.sign_hedged(black_box(&sk), black_box(msg.as_bytes()), black_box(&opt));
        sn_us.push(t1.elapsed().as_nanos() as f64 / 1_000.0);

        let t2 = Instant::now();
        let ok = sch.verify(black_box(&pk), black_box(msg.as_bytes()), black_box(&sig));
        vr_us.push(t2.elapsed().as_nanos() as f64 / 1_000.0);

        sig_lens.push(sig.len());
        if ok {
            matches += 1;
        }
    }
    assert_eq!(matches, trials);

    let (pk, sk) = sch.keygen_deterministic(&[0x77u8; 32]);
    let (pk_other, _) = sch.keygen_deterministic(&[0x88u8; 32]);
    let mut rej = 0usize;
    for i in 0..forg_iters {
        let msg = format!("Forgery payload #{}", i);
        let mut opt = [0u8; 32];
        rng.squeeze(&mut opt);
        let sig = sch.sign_hedged(&sk, msg.as_bytes(), &opt);
        let mut m_bad = msg.as_bytes().to_vec();
        m_bad.push(0xFF);
        if !sch.verify(&pk, &m_bad, &sig) {
            rej += 1;
        }
        let mut s_bad = sig.clone();
        let pos = (rng.next_u32() as usize) % s_bad.len();
        s_bad[pos] ^= 1u8 << (rng.next_u32() & 7);
        if !sch.verify(&pk, msg.as_bytes(), &s_bad) {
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

    let min_l = *sig_lens.iter().min().unwrap();
    let max_l = *sig_lens.iter().max().unwrap();
    let mean_l = (sig_lens.iter().sum::<usize>() as f64 / trials as f64 * 100.0).round() / 100.0;

    SignBenchResult {
        params,
        valid_matches: matches,
        trials,
        forgery_rej: rej,
        forgery_tot: forg_iters * 4,
        mean_sig_bytes: mean_l,
        min_sig_bytes: min_l,
        max_sig_bytes: max_l,
        kg: compute_stats_us(&kg_us),
        sign: compute_stats_us(&sn_us),
        verify: compute_stats_us(&vr_us),
        py_kg_us: extract_py_mean_us(py_json, params.name, "keygen"),
        py_sign_us: extract_py_mean_us(py_json, params.name, "sign"),
        py_ver_us: extract_py_mean_us(py_json, params.name, "verify"),
    }
}

fn format_kem_json(b: &KemBenchResult) -> String {
    let sp_kg = if b.py_kg_us > 0.0 { (b.py_kg_us / b.kg.mean_us * 100.0).round() / 100.0 } else { 0.0 };
    let sp_enc = if b.py_enc_us > 0.0 { (b.py_enc_us / b.enc.mean_us * 100.0).round() / 100.0 } else { 0.0 };
    let sp_dec = if b.py_dec_us > 0.0 { (b.py_dec_us / b.dec.mean_us * 100.0).round() / 100.0 } else { 0.0 };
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
    let sp_kg = if b.py_kg_us > 0.0 { (b.py_kg_us / b.kg.mean_us * 100.0).round() / 100.0 } else { 0.0 };
    let sp_sn = if b.py_sign_us > 0.0 { (b.py_sign_us / b.sign.mean_us * 100.0).round() / 100.0 } else { 0.0 };
    let sp_vr = if b.py_ver_us > 0.0 { (b.py_ver_us / b.verify.mean_us * 100.0).round() / 100.0 } else { 0.0 };
    let mode_s = match b.params.mode {
        SignMode::ThreePass => "3pass",
        SignMode::Paired => "paired",
    };
    format!(
        r#"    "{name}": {{
      "mode": "{mode}",
      "correctness_trials": "{vm}/{tr}",
      "forgery_rejections": "{fr}/{ft}",
      "sizes_bytes": {{
        "public_key_bytes": {pk},
        "secret_key_bytes": {sk},
        "signature_mean_bytes": {sig_m},
        "signature_min_bytes": {sig_min},
        "signature_max_bytes": {sig_max},
        "constant_signature_length": {const_len}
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
        mode = mode_s,
        vm = b.valid_matches,
        tr = b.trials,
        fr = b.forgery_rej,
        ft = b.forgery_tot,
        pk = b.params.pk_bytes(),
        sk = b.params.sk_bytes(),
        sig_m = b.mean_sig_bytes,
        sig_min = b.min_sig_bytes,
        sig_max = b.max_sig_bytes,
        const_len = if b.min_sig_bytes == b.max_sig_bytes { "true" } else { "false" },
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
    println!("====================================================================================");
    println!("inkpool_rs: Zero-Unsafe, Zero-Dependency, Structure-Free CT Rust Suite & Dudect Audit");
    println!("====================================================================================");

    let py_bench_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../results/python_benchmarks.json");
    let py_json = fs::read_to_string(&py_bench_path).unwrap_or_default();

    println!("[1/5] Verifying bit-for-bit Python <-> Rust cross-compatibility vectors...");
    let parity = verify_python_rust_parity(&py_json);
    for (name, ok) in &parity {
        println!("      PASS {} -> bit-exact parity = {}", name, ok);
    }

    println!("[2/5] Running Track A (Aliquot-KEM) integrity, CCA2 & microsecond benchmarks...");
    let mut kem_results = Vec::new();
    let mut run_kem = |r: KemBenchResult| {
        println!(
            "      PASS {:20} | {}/{} valid, {}/{} CCA2 | KG={:9.1}us Enc={:9.1}us Dec={:9.1}us",
            r.name, r.valid_matches, r.trials, r.cca2_rej, r.cca2_tot, r.kg.mean_us, r.enc.mean_us, r.dec.mean_us
        );
        kem_results.push(r);
    };
    run_kem(bench_bin_kem(ALIQUOT_BIN_TOY, 50, 20, &py_json));
    run_kem(bench_bin_kem(ALIQUOT_BIN_MED, 30, 15, &py_json));
    run_kem(bench_bin_kem(ALIQUOT_BIN_128_L1, 3, 2, &py_json));
    run_kem(bench_bin_kem(ALIQUOT_BIN_128, 3, 2, &py_json));
    run_kem(bench_lwr_kem(ALIQUOT_LWR_TOY, 50, 20, &py_json));
    run_kem(bench_lwr_kem(ALIQUOT_LWR_MED, 50, 20, &py_json));
    run_kem(bench_lwr_kem(ALIQUOT_LWR_128, 30, 15, &py_json));
    run_kem(bench_dual_kem(ALIQUOT_DUAL_MED, 25, 15, &py_json));
    run_kem(bench_dual_kem(ALIQUOT_DUAL_128, 3, 2, &py_json));

    println!("[3/5] Running Track B (InkPool-Sign) integrity, forgery & microsecond benchmarks...");
    let sign_results = vec![
        bench_sign(INKPOOL_SIGN_TOY, 50, 20, &py_json),
        bench_sign(INKPOOL_SIGN_TOY_PAIRED, 50, 20, &py_json),
        bench_sign(INKPOOL_SIGN_MED, 30, 15, &py_json),
        bench_sign(INKPOOL_SIGN_MED_PAIRED, 30, 15, &py_json),
        bench_sign(INKPOOL_SIGN_128, 30, 15, &py_json),
        bench_sign(INKPOOL_SIGN_128_PAIRED, 30, 15, &py_json),
    ];
    for r in &sign_results {
        println!(
            "      PASS {:24} | {}/{} valid, {}/{} forg | pk={:3}B sig={:8.1}B | KG={:7.1}us Sign={:8.1}us Ver={:8.1}us",
            r.params.name, r.valid_matches, r.trials, r.forgery_rej, r.forgery_tot,
            r.params.pk_bytes(), r.mean_sig_bytes, r.kg.mean_us, r.sign.mean_us, r.verify.mean_us
        );
    }

    println!("[4/5] Benchmarking Track C (Colloid-wPRF-Mod23-128 ROM-hardened CT eval)...");
    let mut seed_b = [0u8; 32];
    let tag = b"Colloid-PRF-Mod23-PublicB-v1";
    seed_b[..tag.len()].copy_from_slice(tag);
    let prf = ColloidPrfMod23::new(COLLOID_WPRF_MOD23_128, &seed_b);
    let k_prf = prf.expand_key(&[0x42u8; 32]);
    let mut prf_rng = Shake256::new();
    prf_rng.absorb(b"Bench-Colloid|");
    let mut prf_us = Vec::with_capacity(500);
    for _ in 0..500 {
        let mut x = [0u8; 48];
        prf_rng.squeeze(&mut x);
        let t0 = Instant::now();
        let out = prf.eval_prf_rom_trits_ct(black_box(&k_prf), black_box(&x));
        prf_us.push(t0.elapsed().as_nanos() as f64 / 1_000.0);
        black_box(out);
    }
    let prf_stats = compute_stats_us(&prf_us);
    let py_prf_us = extract_py_mean_us(&py_json, "Colloid-wPRF-Mod23-128", "eval_latency_ms");
    println!(
        "      PASS Colloid-PRF-Mod23-128 (ROM) | eval mean={:.2}us (median={:.2}us)",
        prf_stats.mean_us, prf_stats.median_us
    );

    println!("[5/5] Running 5,000-Trial Dudect Constant-Time Welch's t-Test Audits (|t| < 4.5)...");
    let mut dudect_results = Vec::new();
    let corpus_len = 64usize;
    let mut record_dudect = |d: DudectResult| {
        println!(
            "      {:30} | N={} | c0={:10.1}ns vs c1={:10.1}ns | Welch |t| = {:.4} < 4.5 -> {}",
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

    // Audit 1: Aliquot-LWR-128 Decaps (Full 128-bit! Valid vs Tampered CT)
    {
        let kem = AliquotLwrKem::new(ALIQUOT_LWR_128);
        let (pk, sk) = kem.keygen_deterministic(&[0x91u8; 32]);
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-LWR128|");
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

    // Audit 2: Aliquot-Bin-Med Decaps (Pure F_2 CT RS + FWHT + M4RI + FO Valid vs Tampered CT)
    {
        let kem = AliquotBinKem::new(ALIQUOT_BIN_MED);
        let (pk, sk) = kem.keygen_deterministic(&[0x92u8; 32]);
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-BinMed|");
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
            "Aliquot-Bin-Med_Decaps",
            corpus_len,
            5_000,
            |i| kem.decaps(black_box(&sk), black_box(&valid[i])),
            |i| kem.decaps(black_box(&sk), black_box(&invalid[i])),
        ));
    }

    // Audit 3: Aliquot-Dual-KEM-Med Decaps (Valid vs Cross-Leg Spliced + Tampered CT)
    {
        let kem = AliquotDualKem::new(ALIQUOT_DUAL_MED);
        let (pk, sk) = kem.keygen_deterministic(&[0x93u8; 32]);
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-DualMed|");
        let mut valid = Vec::with_capacity(corpus_len);
        let mut invalid = Vec::with_capacity(corpus_len);
        let split = ALIQUOT_DUAL_MED.lwr.ct_bytes();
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
            "Aliquot-Dual-KEM-Med_Decaps",
            corpus_len,
            5_000,
            |i| kem.decaps(black_box(&sk), black_box(&valid[i])),
            |i| kem.decaps(black_box(&sk), black_box(&invalid[i])),
        ));
    }

    // Audit 4: InkPool-Sign-Toy-Paired Sign (Key A vs Key B, Constant-Length Paired Stern)
    {
        let sch = InkPoolSign::new(INKPOOL_SIGN_TOY_PAIRED);
        let (_, sk_a) = sch.keygen_deterministic(&[0x01u8; 32]);
        let (_, sk_b) = sch.keygen_deterministic(&[0xFEu8; 32]);
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-SignPaired|");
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
            "InkPool-Sign-Toy-Paired_Sign",
            corpus_len,
            5_000,
            |i| sch.sign_hedged(black_box(&sk_a), black_box(&msgs[i]), black_box(&opts[i])),
            |i| sch.sign_hedged(black_box(&sk_b), black_box(&msgs[i]), black_box(&opts[i])),
        ));
    }

    // Audit 5: Colloid-PRF-Mod23-128 ROM-Hardened Eval (Zero input vs Random inputs)
    {
        let mut rng = Shake256::new();
        rng.absorb(b"Dudect-Colloid|");
        let zero_in = [0u8; 48];
        let mut rand_ins = Vec::with_capacity(corpus_len);
        for _ in 0..corpus_len {
            let mut x = [0u8; 48];
            rng.squeeze(&mut x);
            rand_ins.push(x);
        }
        record_dudect(run_paired_dudect(
            "Colloid-PRF-Mod23-128_Eval",
            corpus_len,
            5_000,
            |_i| prf.eval_prf_rom_trits_ct(black_box(&k_prf), black_box(&zero_in)),
            |i| prf.eval_prf_rom_trits_ct(black_box(&k_prf), black_box(&rand_ins[i])),
        ));
    }

    let total_wall_s = (wall_start.elapsed().as_secs_f64() * 1000.0).round() / 1000.0;

    let parity_json: Vec<String> = parity
        .iter()
        .map(|(n, ok)| format!("    \"{}\": {}", n, ok))
        .collect();
    let kem_json: Vec<String> = kem_results.iter().map(format_kem_json).collect();
    let sign_json: Vec<String> = sign_results.iter().map(format_sign_json).collect();
    let dudect_json: Vec<String> = dudect_results.iter().map(format_dudect_json).collect();
    let prf_sp = if py_prf_us > 0.0 {
        (py_prf_us / prf_stats.mean_us * 100.0).round() / 100.0
    } else {
        0.0
    };

    let json_doc = format!(
        r#"{{
  "crate": "inkpool_rs",
  "safety_guarantees": {{
    "forbid_unsafe_code": true,
    "external_dependencies_count": 0,
    "cyclic_or_cyclotomic_rings": 0,
    "algebraic_trapdoors": 0,
    "keccak_f1600_fips202_self_contained": true,
    "constant_time_primitives": [
      "ct_eq_u8_slice",
      "ct_select_bytes",
      "ct_lt_u32 / ct_ge_u32 / ct_eq_u32 / ct_eq_u64",
      "ct_sample_fixed_weight_indices (Floyd fixed-pass)",
      "ct_scatter_bits_u64 / ct_scatter_bits_bytes / ct_scatter_ternary_i16",
      "gf256_mul_ct / gf256_inv_ct / ReedSolomonCt (table-free shifted-B Berlekamp-Massey + Chien + Forney)",
      "rm17_decode_ct (branchless 7-stage FWHT)",
      "public-indexed M4RI F_2 matrix-vector products & ct_xor_masked_u64 syndrome evaluation",
      "std::hint::black_box optimization barriers"
    ]
  }},
  "total_wall_seconds": {wall},
  "python_rust_bit_exact_parity": {{
{parity}
  }},
  "track_a_aliquot_kem": {{
{kem}
  }},
  "track_b_inkpool_sign": {{
{sign}
  }},
  "track_c_colloid_prf": {{
    "Colloid-wPRF-Mod23-128": {{
      "mode": "ROM-hardened standard PRF (SHAKE256('Colloid-Dom|'||x) -> B*(K*x_hat mod 2) mod 3)",
      "trials": 500,
      "rust_latency_us": {{ "mean_us": {pm}, "median_us": {pmed}, "p95_us": {pp95}, "stdev_us": {psd} }},
      "python_baseline_mean_us": {py_prf},
      "speedup_vs_python_x": {prf_sp}
    }}
  }},
  "dudect_constant_time_audit": {{
{dudect}
  }}
}}
"#,
        wall = total_wall_s,
        parity = parity_json.join(",\n"),
        kem = kem_json.join(",\n"),
        sign = sign_json.join(",\n"),
        pm = prf_stats.mean_us,
        pmed = prf_stats.median_us,
        pp95 = prf_stats.p95_us,
        psd = prf_stats.stdev_us,
        py_prf = py_prf_us,
        prf_sp = prf_sp,
        dudect = dudect_json.join(",\n"),
    );

    let out_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../results/rust_ct_benchmarks.json");
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("Failed to create results directory");
    }
    fs::write(&out_path, json_doc).expect("Failed to write rust_ct_benchmarks.json");

    println!("====================================================================================");
    println!(
        "ALL INKPOOL_RS TESTS, PARITY CHECKS & 25,000 DUDECT MEASUREMENTS PASSED in {:.3}s -> {}",
        total_wall_s,
        out_path.display()
    );
    println!("====================================================================================");
}
