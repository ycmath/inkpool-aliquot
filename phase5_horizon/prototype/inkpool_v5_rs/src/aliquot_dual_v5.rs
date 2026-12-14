//! Phase 5 Axis 5B (`Aliquot-v5-Dual-ZeroDFR-KEM`): Quad-Oracle (`O_Abelian, O_SVP, O_CodeAlg, O_RankAlg`),
//! Zero-Ring, Trapdoor-Free, Exact Deterministic `DFR = 0` Compressed Dual KEM Combiner!
//!
//! Profiles:
//!   - `Aliquot-v5-Dual-CompactPK-128`: `PK = 12,727 B (< 13 KB!)`, `CT = 48,294 B`
//!   - `Aliquot-v5-Dual-LowPK-128`:     `PK = 14,977 B (< 15 KB!)`, `CT = 41,503 B`
//!   - `Aliquot-v5-Dual-Balanced-128`:  `PK = 21,585 B`, `CT = 28,287 B` (`Sum = 49,872 B < 50 KB!`, `< 10 ms` Decaps!)
//!   - `Aliquot-v5-Dual-StdE2-128`:     `PK = 13,484 B (< 14 KB!)`, `CT = 49,851 B` (Standard `E_2 in F_B`)
//!
//! 100% bit-exact parity with `phase5_horizon/analysis/axis5b_kem_design.py::AliquotV5DualZeroDFRKEM`.

use std::hint::black_box;

use crate::aliquot_lwr_v5::{
    unpack_fixed_bits_checked, AliquotLwrV5Kem, AliquotLwrV5Params, ALIQUOT_LWR_V5_BAL_128,
    ALIQUOT_LWR_V5_LOWPK_128, ALIQUOT_LWR_V5_TOY,
};
use crate::aliquot_rank_v5::{
    AliquotRankV5Kem, AliquotRankV5Params, ALIQUOT_RANK_V5_BAL_128, ALIQUOT_RANK_V5_COMPACTPK_128,
    ALIQUOT_RANK_V5_STDE2_128, ALIQUOT_RANK_V5_TOY, ALIQUOT_RANK_V7_BAL_LANE4,
};
use crate::ct::{ct_barrier_u8, ct_eq_u8_slice, ct_select_bytes};
use crate::shake256::{shake256_32, shake256_once};

#[derive(Clone, Copy, Debug)]
pub struct AliquotV5DualParams {
    pub name: &'static str,
    pub lwr: AliquotLwrV5Params,
    pub rank: AliquotRankV5Params,
}

impl AliquotV5DualParams {
    #[inline]
    pub const fn pk_bytes(&self) -> usize {
        self.lwr.pk_bytes() + self.rank.pk_bytes()
    }
    #[inline]
    pub const fn sk_bytes(&self) -> usize {
        128 + self.pk_bytes()
    }
    #[inline]
    pub const fn ct_bytes(&self) -> usize {
        self.lwr.ct_bytes() + self.rank.ct_bytes()
    }
}

pub const ALIQUOT_V5_DUAL_TOY: AliquotV5DualParams = AliquotV5DualParams {
    name: "Aliquot-v5-Dual-ZeroDFR-Toy",
    lwr: ALIQUOT_LWR_V5_TOY,
    rank: ALIQUOT_RANK_V5_TOY,
};

pub const ALIQUOT_V5_DUAL_COMPACTPK_128: AliquotV5DualParams = AliquotV5DualParams {
    name: "Aliquot-v5-Dual-CompactPK-128",
    lwr: ALIQUOT_LWR_V5_LOWPK_128,
    rank: ALIQUOT_RANK_V5_COMPACTPK_128,
};

pub const ALIQUOT_V5_DUAL_LOWPK_128: AliquotV5DualParams = AliquotV5DualParams {
    name: "Aliquot-v5-Dual-LowPK-128",
    lwr: ALIQUOT_LWR_V5_LOWPK_128,
    rank: ALIQUOT_RANK_V5_BAL_128,
};

pub const ALIQUOT_V5_DUAL_BALANCED_128: AliquotV5DualParams = AliquotV5DualParams {
    name: "Aliquot-v5-Dual-Balanced-128",
    lwr: ALIQUOT_LWR_V5_BAL_128,
    rank: ALIQUOT_RANK_V5_BAL_128,
};

pub const ALIQUOT_V5_DUAL_STDE2_128: AliquotV5DualParams = AliquotV5DualParams {
    name: "Aliquot-v5-Dual-StdE2-128",
    lwr: ALIQUOT_LWR_V5_LOWPK_128,
    rank: ALIQUOT_RANK_V5_STDE2_128,
};

pub const ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED: AliquotV5DualParams = AliquotV5DualParams {
    name: "Aliquot-v7-Dual-Q128-Balanced-Hardened",
    lwr: ALIQUOT_LWR_V5_BAL_128,
    rank: ALIQUOT_RANK_V7_BAL_LANE4,
};

pub struct AliquotV5DualZeroDfrKem {
    pub params: AliquotV5DualParams,
    pub leg_lwr: AliquotLwrV5Kem,
    pub leg_rank: AliquotRankV5Kem,
}

impl AliquotV5DualZeroDfrKem {
    pub fn new(params: AliquotV5DualParams) -> Self {
        Self {
            params,
            leg_lwr: AliquotLwrV5Kem::new(params.lwr),
            leg_rank: AliquotRankV5Kem::new(params.rank),
        }
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let raw = shake256_32(&[b"AliquotV5Dual-Seed|", seed]);
        let mut exp = [0u8; 160];
        shake256_once(&[b"AliquotV5Dual-KG|", &raw], &mut exp);

        let mut seed_a1 = [0u8; 32];
        let mut seed_s = [0u8; 32];
        let mut seed_a2 = [0u8; 32];
        let mut seed_alice = [0u8; 32];
        let mut z_rej = [0u8; 32];
        seed_a1.copy_from_slice(&exp[0..32]);
        seed_s.copy_from_slice(&exp[32..64]);
        seed_a2.copy_from_slice(&exp[64..96]);
        seed_alice.copy_from_slice(&exp[96..128]);
        z_rej.copy_from_slice(&exp[128..160]);

        let pk1 = self.leg_lwr.pke_keygen_ct(&seed_a1, &seed_s);
        let pk2 = self.leg_rank.pke_keygen_ct(&seed_a2, &seed_alice);
        let mut pk = Vec::with_capacity(self.params.pk_bytes());
        pk.extend_from_slice(&pk1);
        pk.extend_from_slice(&pk2);
        debug_assert_eq!(pk.len(), self.params.pk_bytes());

        let h_pk = shake256_32(&[b"AliquotV5Dual-PK|", &pk]);
        let mut sk = Vec::with_capacity(self.params.sk_bytes());
        sk.extend_from_slice(&seed_s);
        sk.extend_from_slice(&seed_alice);
        sk.extend_from_slice(&z_rej);
        sk.extend_from_slice(&h_pk);
        sk.extend_from_slice(&pk);
        debug_assert_eq!(sk.len(), self.params.sk_bytes());
        (pk, sk)
    }

    pub fn encaps_with_seed(&self, pk: &[u8], seed: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
        let p = &self.params;
        if pk.len() != p.pk_bytes() {
            return None;
        }
        let pk1 = &pk[..p.lwr.pk_bytes()];
        let pk2 = &pk[p.lwr.pk_bytes()..];
        let _ = unpack_fixed_bits_checked(&pk1[32..], p.lwr.log_p, p.lwr.n * p.lwr.nbar_a)?;
        if !self.leg_rank.validate_pk_spare_bits(pk2) {
            return None;
        }

        let m = shake256_32(&[b"AliquotV5Dual-M|", seed]);
        let h_pk = shake256_32(&[b"AliquotV5Dual-PK|", pk]);

        let mut split = [0u8; 64];
        shake256_once(&[b"AliquotV5Dual-Split|", &h_pk, &m], &mut split);
        let mut m1 = [0u8; 32];
        let mut m2_raw = [0u8; 32];
        m1.copy_from_slice(&split[0..32]);
        m2_raw.copy_from_slice(&split[32..64]);
        let m2 = self.leg_rank.canonicalize_mu(&m2_raw);

        let mut coins = [0u8; 64];
        shake256_once(&[b"AliquotV5Dual-Coins|", &h_pk, &m1, &m2], &mut coins);
        let mut theta1 = [0u8; 32];
        let mut theta2 = [0u8; 32];
        theta1.copy_from_slice(&coins[0..32]);
        theta2.copy_from_slice(&coins[32..64]);

        let ct1 = self.leg_lwr.pke_encrypt_ct(pk1, &m1, &theta1);
        let ct2 = self.leg_rank.pke_encrypt_ct(pk2, &m2, &theta2);
        let mut ct = Vec::with_capacity(p.ct_bytes());
        ct.extend_from_slice(&ct1);
        ct.extend_from_slice(&ct2);
        debug_assert_eq!(ct.len(), p.ct_bytes());

        let h_ct = shake256_32(&[b"AliquotV5Dual-CT|", &ct]);
        let ss = shake256_32(&[b"AliquotV5Dual-SS|", &h_pk, &m1, &m2, &h_ct]);
        Some((ct, ss))
    }

    pub fn decaps_ct(&self, sk: &[u8], ct: &[u8]) -> [u8; 32] {
        self.decaps_ct_inner(sk, ct, false)
    }

    /// Phase 8 (`S1a-B1`) QROM-tight full-ciphertext rejection-bound encapsulation (`+0 B` PK/CT/SS/SK).
    pub fn encaps_v8_with_seed(&self, pk: &[u8], seed: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
        self.encaps_with_seed(pk, seed)
    }

    /// Phase 8 (`S1a-B1`) QROM-tight full-ciphertext rejection-bound constant-time decapsulation (`+0 B` wire).
    /// Binds implicit rejection directly to `(z_rej, h_pk, ct)` via `AliquotV8Dual-Rej|`, eliminating
    /// the QROM ciphertext-hash collision term (`epsilon_ct = 0`) and restricted-RO spreadness dependence.
    pub fn decaps_v8_ct(&self, sk: &[u8], ct: &[u8]) -> [u8; 32] {
        self.decaps_ct_inner(sk, ct, true)
    }

    #[inline(always)]
    fn decaps_ct_inner(&self, sk: &[u8], ct: &[u8], bind_full_ct_rej: bool) -> [u8; 32] {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes());

        let mut seed_s = [0u8; 32];
        let mut seed_alice = [0u8; 32];
        let mut z_rej = [0u8; 32];
        let mut h_pk = [0u8; 32];
        seed_s.copy_from_slice(&sk[0..32]);
        seed_alice.copy_from_slice(&sk[32..64]);
        z_rej.copy_from_slice(&sk[64..96]);
        h_pk.copy_from_slice(&sk[96..128]);
        let pk = &sk[128..];

        let (k_rej, h_ct_pre) = if bind_full_ct_rej {
            (
                shake256_32(&[b"AliquotV8Dual-Rej|", &z_rej, &h_pk, ct]),
                None,
            )
        } else {
            let h_ct = shake256_32(&[b"AliquotV5Dual-CT|", ct]);
            (
                shake256_32(&[b"AliquotV5Dual-Rej|", &z_rej, &h_ct]),
                Some(h_ct),
            )
        };
        if ct.len() != p.ct_bytes() {
            return black_box(k_rej);
        }

        let pk1 = &pk[..p.lwr.pk_bytes()];
        let pk2 = &pk[p.lwr.pk_bytes()..];
        let ct1 = &ct[..p.lwr.ct_bytes()];
        let ct2 = &ct[p.lwr.ct_bytes()..];

        let m1_hat = self.leg_lwr.pke_decrypt_ct(&seed_s, ct1);
        let m2_hat = self.leg_rank.pke_decrypt_ct(&seed_alice, ct2);

        let mut coins_hat = [0u8; 64];
        shake256_once(&[b"AliquotV5Dual-Coins|", &h_pk, &m1_hat, &m2_hat], &mut coins_hat);
        let mut theta1_hat = [0u8; 32];
        let mut theta2_hat = [0u8; 32];
        theta1_hat.copy_from_slice(&coins_hat[0..32]);
        theta2_hat.copy_from_slice(&coins_hat[32..64]);

        let ct1_hat = self.leg_lwr.pke_encrypt_ct(pk1, &m1_hat, &theta1_hat);
        let ct2_hat = self.leg_rank.pke_encrypt_ct(pk2, &m2_hat, &theta2_hat);

        let ok1 = ct_eq_u8_slice(&ct1_hat, ct1);
        let ok2 = ct_eq_u8_slice(&ct2_hat, ct2);
        let ok_mask = ct_barrier_u8(ok1 & ok2);

        let h_ct = h_ct_pre.unwrap_or_else(|| shake256_32(&[b"AliquotV5Dual-CT|", ct]));
        let k_valid = shake256_32(&[b"AliquotV5Dual-SS|", &h_pk, &m1_hat, &m2_hat, &h_ct]);
        let mut out = [0u8; 32];
        ct_select_bytes(ok_mask, &k_valid, &k_rej, &mut out);
        black_box(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dual_v5_all_profiles_roundtrip_and_cross_leg_tamper() {
        assert_eq!(ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.pk_bytes(), 22103);
        assert_eq!(ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.ct_bytes(), 36895);
        assert_eq!(
            ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.pk_bytes()
                + ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED.ct_bytes(),
            58998
        );
        for dp in [
            ALIQUOT_V5_DUAL_TOY,
            ALIQUOT_V5_DUAL_COMPACTPK_128,
            ALIQUOT_V5_DUAL_LOWPK_128,
            ALIQUOT_V5_DUAL_BALANCED_128,
            ALIQUOT_V5_DUAL_STDE2_128,
            ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED,
        ] {
            let kem = AliquotV5DualZeroDfrKem::new(dp);
            let (pk, sk) = kem.keygen_with_seed(b"rs-v5-dual-kg");
            assert_eq!(pk.len(), dp.pk_bytes());
            assert_eq!(sk.len(), dp.sk_bytes());
            let (ct, ss) = kem.encaps_with_seed(&pk, b"rs-v5-dual-enc").unwrap();
            assert_eq!(ct.len(), dp.ct_bytes());
            assert_eq!(kem.decaps_ct(&sk, &ct), ss, "Dual-v5 failed on {}", dp.name);

            let expected_rej = |ct_bad: &[u8]| -> [u8; 32] {
                let z_rej = &sk[64..96];
                let h_ct = shake256_32(&[b"AliquotV5Dual-CT|", ct_bad]);
                shake256_32(&[b"AliquotV5Dual-Rej|", z_rej, &h_ct])
            };

            let mut bad_lwr = ct.clone();
            bad_lwr[5] ^= 1;
            let got_lwr = kem.decaps_ct(&sk, &bad_lwr);
            assert_ne!(got_lwr, ss);
            assert_eq!(got_lwr, expected_rej(&bad_lwr), "LWR tamper must yield exact k_rej on {}", dp.name);

            let mut bad_rank = ct.clone();
            bad_rank[dp.lwr.ct_bytes() + 5] ^= 1;
            let got_rank = kem.decaps_ct(&sk, &bad_rank);
            assert_ne!(got_rank, ss);
            assert_eq!(got_rank, expected_rej(&bad_rank), "Rank tamper must yield exact k_rej on {}", dp.name);

            // Over-radius rank error injection across all `V` bytes of the Rank ciphertext leg:
            // forces decoding beyond Gabidulin radius `t` and verifies exact implicit FO rejection key!
            let mut over_rank = ct.clone();
            let v_offset = dp.lwr.ct_bytes() + dp.rank.u_bytes();
            let mut mask_stream = vec![0u8; dp.rank.v_bytes()];
            shake256_once(&[b"p5-over-radius-rank-err|", dp.name.as_bytes()], &mut mask_stream);
            for (dst, &m) in over_rank[v_offset..].iter_mut().zip(mask_stream.iter()) {
                *dst ^= m;
            }
            // Clear spare top bits in final byte so ciphertext stays syntactically well-formed
            let rem_v = (dp.rank.n_gab() * dp.rank.m) & 7;
            if rem_v != 0 {
                let last = over_rank.len() - 1;
                over_rank[last] &= (1u8 << rem_v) - 1;
            }
            let got_over = kem.decaps_ct(&sk, &over_rank);
            assert_ne!(got_over, ss);
            assert_eq!(
                got_over,
                expected_rej(&over_rank),
                "Over-radius Rank error must yield exact FO k_rej on {}",
                dp.name
            );

            let short_ct = &ct[..ct.len() - 1];
            let got_short = kem.decaps_ct(&sk, short_ct);
            assert_ne!(got_short, ss);
            assert_eq!(got_short, expected_rej(short_ct));
        }
    }

    #[test]
    fn test_dual_v8_s1a_b1_full_ct_rejection_binding_all_profiles_and_overhead() {
        use std::time::Instant;

        for dp in [
            ALIQUOT_V5_DUAL_TOY,
            ALIQUOT_V5_DUAL_COMPACTPK_128,
            ALIQUOT_V5_DUAL_LOWPK_128,
            ALIQUOT_V5_DUAL_BALANCED_128,
            ALIQUOT_V5_DUAL_STDE2_128,
            ALIQUOT_V7_DUAL_Q128_BALANCED_HARDENED,
        ] {
            let kem = AliquotV5DualZeroDfrKem::new(dp);
            let (pk, sk) = kem.keygen_with_seed(b"rs-v8-dual-kg");
            let (ct_v5, ss_v5) = kem.encaps_with_seed(&pk, b"rs-v8-dual-enc").unwrap();
            let (ct, ss) = kem.encaps_v8_with_seed(&pk, b"rs-v8-dual-enc").unwrap();
            // +0 B PK/CT/SS/SK and unchanged valid ciphertext behavior
            assert_eq!(ct, ct_v5);
            assert_eq!(ss, ss_v5);
            assert_eq!(pk.len(), dp.pk_bytes());
            assert_eq!(sk.len(), dp.sk_bytes());
            assert_eq!(ct.len(), dp.ct_bytes());
            assert_eq!(kem.decaps_v8_ct(&sk, &ct), ss, "Dual-v8 roundtrip failed on {}", dp.name);

            let expected_v8_rej = |ct_bad: &[u8]| -> [u8; 32] {
                let z_rej = &sk[64..96];
                let h_pk = &sk[96..128];
                shake256_32(&[b"AliquotV8Dual-Rej|", z_rej, h_pk, ct_bad])
            };

            // Cross-leg tamper (LWR leg & Rank leg)
            let mut bad_lwr = ct.clone();
            bad_lwr[5] ^= 1;
            let got_lwr = kem.decaps_v8_ct(&sk, &bad_lwr);
            assert_ne!(got_lwr, ss);
            assert_ne!(got_lwr, kem.decaps_ct(&sk, &bad_lwr));
            assert_eq!(got_lwr, expected_v8_rej(&bad_lwr), "v8 LWR tamper mismatch on {}", dp.name);

            let mut bad_rank = ct.clone();
            bad_rank[dp.lwr.ct_bytes() + 5] ^= 1;
            let got_rank = kem.decaps_v8_ct(&sk, &bad_rank);
            assert_ne!(got_rank, ss);
            assert_ne!(got_rank, kem.decaps_ct(&sk, &bad_rank));
            assert_eq!(got_rank, expected_v8_rej(&bad_rank), "v8 Rank tamper mismatch on {}", dp.name);

            // Over-radius rank error injection
            let mut over_rank = ct.clone();
            let v_offset = dp.lwr.ct_bytes() + dp.rank.u_bytes();
            let mut mask_stream = vec![0u8; dp.rank.v_bytes()];
            shake256_once(&[b"p8-over-radius-rank-err|", dp.name.as_bytes()], &mut mask_stream);
            for (dst, &m) in over_rank[v_offset..].iter_mut().zip(mask_stream.iter()) {
                *dst ^= m;
            }
            let rem_v = (dp.rank.n_gab() * dp.rank.m) & 7;
            if rem_v != 0 {
                let last = over_rank.len() - 1;
                over_rank[last] &= (1u8 << rem_v) - 1;
            }
            let got_over = kem.decaps_v8_ct(&sk, &over_rank);
            assert_ne!(got_over, ss);
            assert_eq!(got_over, expected_v8_rej(&over_rank), "v8 over-radius mismatch on {}", dp.name);

            // Short CT
            let short_ct = &ct[..ct.len() - 1];
            let got_short = kem.decaps_v8_ct(&sk, short_ct);
            assert_ne!(got_short, ss);
            assert_eq!(got_short, expected_v8_rej(short_ct), "v8 short CT mismatch on {}", dp.name);
        }

        // Measure decapsulation timing overhead of decaps_v8_ct vs decaps_ct on Balanced-128
        let kem = AliquotV5DualZeroDfrKem::new(ALIQUOT_V5_DUAL_BALANCED_128);
        let (pk, sk) = kem.keygen_with_seed(b"rs-v8-dual-bench-kg");
        let (ct, ss) = kem.encaps_v8_with_seed(&pk, b"rs-v8-dual-bench-enc").unwrap();
        // Warmup
        assert_eq!(kem.decaps_ct(&sk, &ct), ss);
        assert_eq!(kem.decaps_v8_ct(&sk, &ct), ss);
        let iters = 10usize;
        let t0 = Instant::now();
        for _ in 0..iters {
            black_box(kem.decaps_ct(black_box(&sk), black_box(&ct)));
        }
        let v5_us = t0.elapsed().as_nanos() as f64 / (iters as f64) / 1e3;
        let t1 = Instant::now();
        for _ in 0..iters {
            black_box(kem.decaps_v8_ct(black_box(&sk), black_box(&ct)));
        }
        let v8_us = t1.elapsed().as_nanos() as f64 / (iters as f64) / 1e3;
        assert!(v5_us > 0.0 && v8_us > 0.0);
        // Full-CT rejection hash adds <= 1 extra pass over ~28 KB (< 5% overhead; allow generous margin in unit test)
        assert!(
            v8_us < v5_us * 1.5 + 1000.0,
            "Unexpected v8 overhead: v5={:.1}us vs v8={:.1}us",
            v5_us,
            v8_us
        );
    }
}
