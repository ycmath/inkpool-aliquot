//! Dudect-style (Reparaz et al., DATE 2017) Welch's t-test timing leakage harness
//! and latency statistics utilities for `aliquot_noise_xx_rs` binary (`std`).

use std::hint::black_box;
use std::time::Instant;

use aliquot_noise_xx_rs::shake256::Shake256;

#[derive(Clone, Debug)]
pub struct LatencyStatsMs {
    pub mean_ms: f64,
    pub median_ms: f64,
    pub p95_ms: f64,
    pub stdev_ms: f64,
}

pub fn compute_stats_ms(samples_ms: &[f64]) -> LatencyStatsMs {
    assert!(!samples_ms.is_empty(), "compute_stats_ms requires at least one sample");
    let n = samples_ms.len() as f64;
    let mean = samples_ms.iter().sum::<f64>() / n;
    let var = samples_ms
        .iter()
        .map(|&x| {
            let d = x - mean;
            d * d
        })
        .sum::<f64>()
        / (n - 1.0).max(1.0);
    let mut sorted = samples_ms.to_vec();
    sorted.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mid = sorted.len() / 2;
    let median = if sorted.len() % 2 == 1 {
        sorted[mid]
    } else {
        0.5 * (sorted[mid - 1] + sorted[mid])
    };
    let p95_idx = (sorted.len() * 95)
        .div_ceil(100)
        .saturating_sub(1)
        .min(sorted.len() - 1);
    LatencyStatsMs {
        mean_ms: (mean * 1000.0).round() / 1000.0,
        median_ms: (median * 1000.0).round() / 1000.0,
        p95_ms: (sorted[p95_idx] * 1000.0).round() / 1000.0,
        stdev_ms: (var.sqrt() * 1000.0).round() / 1000.0,
    }
}

#[derive(Clone, Debug)]
pub struct DudectResult {
    pub label: String,
    pub total_measurements: usize,
    pub paired_trials: usize,
    pub class0_mean_ns: f64,
    pub class1_mean_ns: f64,
    pub welch_t_cropped: f64,
    pub welch_abs_t: f64,
    pub welch_t_raw: f64,
    pub passed_threshold_4_5: bool,
}

pub fn welch_t_stat(class0: &[f64], class1: &[f64]) -> (f64, f64, f64) {
    let n0 = class0.len() as f64;
    let n1 = class1.len() as f64;
    let m0 = class0.iter().sum::<f64>() / n0;
    let m1 = class1.iter().sum::<f64>() / n1;
    let v0 = class0.iter().map(|&x| (x - m0) * (x - m0)).sum::<f64>() / (n0 - 1.0).max(1.0);
    let v1 = class1.iter().map(|&x| (x - m1) * (x - m1)).sum::<f64>() / (n1 - 1.0).max(1.0);
    let denom = ((v0 / n0) + (v1 / n1)).sqrt();
    let t = if denom > 0.0 { (m0 - m1) / denom } else { 0.0 };
    (t, m0, m1)
}

pub fn run_paired_dudect<F0, F1, R>(
    label: &str,
    corpus_len: usize,
    total_measurements: usize,
    mut run_class0: F0,
    mut run_class1: F1,
) -> DudectResult
where
    F0: FnMut(usize) -> R,
    F1: FnMut(usize) -> R,
{
    let mut rng = Shake256::new();
    rng.absorb(b"AliquotV6NoiseXX-DudectOrder|");
    rng.absorb(label.as_bytes());

    for i in 0..corpus_len {
        let _ = black_box(run_class0(i));
        let _ = black_box(run_class1(i));
    }

    let pairs = total_measurements / 2;
    let mut c0_ns = Vec::with_capacity(pairs);
    let mut c1_ns = Vec::with_capacity(pairs);

    for p_idx in 0..pairs {
        let slot = p_idx % corpus_len;
        let order_coin = rng.next_u32() & 1;

        if order_coin == 0 {
            let t0 = Instant::now();
            let o0 = run_class0(slot);
            let dt0 = t0.elapsed().as_nanos() as f64;
            black_box(o0);

            let t1 = Instant::now();
            let o1 = run_class1(slot);
            let dt1 = t1.elapsed().as_nanos() as f64;
            black_box(o1);

            c0_ns.push(dt0);
            c1_ns.push(dt1);
        } else {
            let t0 = Instant::now();
            let o1 = run_class1(slot);
            let dt1 = t0.elapsed().as_nanos() as f64;
            black_box(o1);

            let t1 = Instant::now();
            let o0 = run_class0(slot);
            let dt0 = t1.elapsed().as_nanos() as f64;
            black_box(o0);

            c1_ns.push(dt1);
            c0_ns.push(dt0);
        }
    }

    let (t_raw, _, _) = welch_t_stat(&c0_ns, &c1_ns);

    let mut pooled = Vec::with_capacity(c0_ns.len() + c1_ns.len());
    pooled.extend_from_slice(&c0_ns);
    pooled.extend_from_slice(&c1_ns);
    pooled.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let cutoff = pooled[(pooled.len() * 98) / 100];

    let cropped0: Vec<f64> = c0_ns.into_iter().filter(|&x| x <= cutoff).collect();
    let cropped1: Vec<f64> = c1_ns.into_iter().filter(|&x| x <= cutoff).collect();
    let (t_crop, m0, m1) = welch_t_stat(&cropped0, &cropped1);
    let abs_t = t_crop.abs();

    DudectResult {
        label: label.to_string(),
        total_measurements: pairs * 2,
        paired_trials: pairs,
        class0_mean_ns: (m0 * 100.0).round() / 100.0,
        class1_mean_ns: (m1 * 100.0).round() / 100.0,
        welch_t_cropped: (t_crop * 10000.0).round() / 10000.0,
        welch_abs_t: (abs_t * 10000.0).round() / 10000.0,
        welch_t_raw: (t_raw * 10000.0).round() / 10000.0,
        passed_threshold_4_5: abs_t < 4.5,
    }
}
