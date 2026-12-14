//! Phase 6 `H2.4` (`Aliquot-v6-Dual-Cat1`, `#![no_std]` + `alloc`):
//! Suite-ID Domain-Bound, Quad-Oracle, Zero-Ring, Trapdoor-Free, Exact `DFR = 0`
//! 128-Bit Per-Leg Split FO-CCA2 KEM (`LowPK`: `14,977 / 28,255 = 43,232 B`;
//! `Balanced`: `18,281 / 24,955 = 43,236 B`; `Toy`: `1,104 / 1,964 = 3,068 B`).
//!
//! 100% bit-exact parity with `phase6_frontier/h2_4_dual_cat1/dual_cat1_proto.py::AliquotV6DualCat1KEM`.

use alloc::vec::Vec;
use core::hint::black_box;

use crate::aliquot_lwr_v6::{
    unpack_fixed_bits_checked, AliquotLwrV6Cat1Kem, AliquotLwrV6Params,
    ALIQUOT_LWR_V6_CAT1_BAL_128, ALIQUOT_LWR_V6_CAT1_LOWPK_128, ALIQUOT_LWR_V6_CAT1_TOY,
};
use crate::aliquot_rank_v5::{
    AliquotRankV5Kem, AliquotRankV5Params, ALIQUOT_RANK_V5_BAL_128, ALIQUOT_RANK_V5_TOY,
    ALIQUOT_RANK_V7_BAL_LANE4,
};
use crate::ct::{ct_barrier_u8, ct_eq_u8_slice, ct_select_bytes};
use crate::shake256::{shake256_32, shake256_once};

#[derive(Clone, Copy, Debug)]
pub struct AliquotV6DualCat1Params {
    pub name: &'static str,
    pub lwr: AliquotLwrV6Params,
    pub rank: AliquotRankV5Params,
}

impl AliquotV6DualCat1Params {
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
    #[inline]
    pub const fn pk_plus_ct_bytes(&self) -> usize {
        self.pk_bytes() + self.ct_bytes()
    }
}

pub const ALIQUOT_V6_DUAL_CAT1_TOY: AliquotV6DualCat1Params = AliquotV6DualCat1Params {
    name: "Aliquot-v6-Dual-Cat1-Toy",
    lwr: ALIQUOT_LWR_V6_CAT1_TOY,
    rank: ALIQUOT_RANK_V5_TOY,
};

pub const ALIQUOT_V6_DUAL_CAT1_LOWPK: AliquotV6DualCat1Params = AliquotV6DualCat1Params {
    name: "Aliquot-v6-Dual-Cat1-LowPK",
    lwr: ALIQUOT_LWR_V6_CAT1_LOWPK_128,
    rank: ALIQUOT_RANK_V5_BAL_128,
};

pub const ALIQUOT_V6_DUAL_CAT1_BALANCED: AliquotV6DualCat1Params = AliquotV6DualCat1Params {
    name: "Aliquot-v6-Dual-Cat1-Balanced",
    lwr: ALIQUOT_LWR_V6_CAT1_BAL_128,
    rank: ALIQUOT_RANK_V5_BAL_128,
};

pub const ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED: AliquotV6DualCat1Params = AliquotV6DualCat1Params {
    name: "Aliquot-v7-Dual-Cat1-LowPK-Hardened",
    lwr: ALIQUOT_LWR_V6_CAT1_LOWPK_128,
    rank: ALIQUOT_RANK_V7_BAL_LANE4,
};

pub const ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED: AliquotV6DualCat1Params = AliquotV6DualCat1Params {
    name: "Aliquot-v7-Dual-Cat1-Balanced-Hardened",
    lwr: ALIQUOT_LWR_V6_CAT1_BAL_128,
    rank: ALIQUOT_RANK_V7_BAL_LANE4,
};

pub struct EncapsDetailed {
    pub h_pk: [u8; 32],
    pub m1: [u8; 16],
    pub m2: [u8; 16],
    pub theta1: [u8; 32],
    pub theta2: [u8; 32],
    pub ct1: Vec<u8>,
    pub ct2: Vec<u8>,
    pub ct: Vec<u8>,
    pub h_ct: [u8; 32],
    pub ss: [u8; 32],
}

pub struct AliquotV6DualCat1Kem {
    pub params: AliquotV6DualCat1Params,
    pub leg_lwr: AliquotLwrV6Cat1Kem,
    pub leg_rank: AliquotRankV5Kem,
}

impl AliquotV6DualCat1Kem {
    pub fn new(params: AliquotV6DualCat1Params) -> Self {
        Self {
            params,
            leg_lwr: AliquotLwrV6Cat1Kem::new(params.lwr),
            leg_rank: AliquotRankV5Kem::new(params.rank),
        }
    }

    #[inline]
    fn suite_id(&self) -> &[u8] {
        self.params.name.as_bytes()
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let sid = self.suite_id();
        let raw = shake256_32(&[b"AliquotV6Cat1-Seed|", sid, b"|", seed]);
        let mut exp = [0u8; 160];
        shake256_once(&[b"AliquotV6Cat1-KG|", sid, b"|", &raw], &mut exp);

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

        let h_pk = shake256_32(&[b"AliquotV6Cat1-PK|", sid, b"|", &pk]);
        let mut sk = Vec::with_capacity(self.params.sk_bytes());
        sk.extend_from_slice(&seed_s);
        sk.extend_from_slice(&seed_alice);
        sk.extend_from_slice(&z_rej);
        sk.extend_from_slice(&h_pk);
        sk.extend_from_slice(&pk);
        debug_assert_eq!(sk.len(), self.params.sk_bytes());
        (pk, sk)
    }

    pub fn encaps_detailed(&self, pk: &[u8], seed: &[u8]) -> Option<EncapsDetailed> {
        let p = &self.params;
        let sid = self.suite_id();
        if pk.len() != p.pk_bytes() {
            return None;
        }
        let pk1 = &pk[..p.lwr.pk_bytes()];
        let pk2 = &pk[p.lwr.pk_bytes()..];
        let _ = unpack_fixed_bits_checked(&pk1[32..], p.lwr.log_p, p.lwr.n * p.lwr.nbar_a)?;
        if !self.leg_rank.validate_pk_spare_bits(pk2) {
            return None;
        }

        let m = shake256_32(&[b"AliquotV6Cat1-M|", sid, b"|", seed]);
        let h_pk = shake256_32(&[b"AliquotV6Cat1-PK|", sid, b"|", pk]);

        let split = shake256_32(&[b"AliquotV6Cat1-Split|", sid, b"|", &h_pk, &m]);
        let mut m1 = [0u8; 16];
        let mut m2 = [0u8; 16];
        m1.copy_from_slice(&split[0..16]);
        m2.copy_from_slice(&split[16..32]);

        let mut coins = [0u8; 64];
        shake256_once(&[b"AliquotV6Cat1-Coins|", sid, b"|", &h_pk, &m1, &m2], &mut coins);
        let mut theta1 = [0u8; 32];
        let mut theta2 = [0u8; 32];
        theta1.copy_from_slice(&coins[0..32]);
        theta2.copy_from_slice(&coins[32..64]);

        let ct1 = self.leg_lwr.pke_encrypt_m16_ct(pk1, &m1, &theta1);
        let mut mu32 = [0u8; 32];
        mu32[0..16].copy_from_slice(&m2);
        let ct2 = self.leg_rank.pke_encrypt_ct(pk2, &mu32, &theta2);

        let mut ct = Vec::with_capacity(p.ct_bytes());
        ct.extend_from_slice(&ct1);
        ct.extend_from_slice(&ct2);
        debug_assert_eq!(ct.len(), p.ct_bytes());

        let h_ct = shake256_32(&[b"AliquotV6Cat1-CT|", sid, b"|", &ct]);
        let ss = shake256_32(&[b"AliquotV6Cat1-SS|", sid, b"|", &h_pk, &m1, &m2, &h_ct]);
        Some(EncapsDetailed {
            h_pk,
            m1,
            m2,
            theta1,
            theta2,
            ct1,
            ct2,
            ct,
            h_ct,
            ss,
        })
    }

    pub fn encaps_with_seed(&self, pk: &[u8], seed: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
        let det = self.encaps_detailed(pk, seed)?;
        Some((det.ct, det.ss))
    }

    pub fn decaps_ct(&self, sk: &[u8], ct: &[u8]) -> [u8; 32] {
        let p = &self.params;
        let sid = self.suite_id();
        assert_eq!(sk.len(), p.sk_bytes(), "Invalid Aliquot-v6-Dual-Cat1 SK length");

        let mut seed_s = [0u8; 32];
        let mut seed_alice = [0u8; 32];
        let mut z_rej = [0u8; 32];
        let mut h_pk = [0u8; 32];
        seed_s.copy_from_slice(&sk[0..32]);
        seed_alice.copy_from_slice(&sk[32..64]);
        z_rej.copy_from_slice(&sk[64..96]);
        h_pk.copy_from_slice(&sk[96..128]);
        let pk = &sk[128..];

        let h_ct = shake256_32(&[b"AliquotV6Cat1-CT|", sid, b"|", ct]);
        let k_rej = shake256_32(&[b"AliquotV6Cat1-Rej|", sid, b"|", &z_rej, &h_ct]);
        if ct.len() != p.ct_bytes() {
            return black_box(k_rej);
        }

        let pk1 = &pk[..p.lwr.pk_bytes()];
        let pk2 = &pk[p.lwr.pk_bytes()..];
        let ct1 = &ct[..p.lwr.ct_bytes()];
        let ct2 = &ct[p.lwr.ct_bytes()..];

        let (m1_hat, lwr_tail_ok) = self.leg_lwr.pke_decrypt_m16_ct(&seed_s, ct1);
        let mu32_hat = self.leg_rank.pke_decrypt_ct(&seed_alice, ct2);
        let mut m2_hat = [0u8; 16];
        m2_hat.copy_from_slice(&mu32_hat[0..16]);
        let rank_upper_ok = ct_eq_u8_slice(&mu32_hat[16..32], &[0u8; 16]);

        let mut coins_hat = [0u8; 64];
        shake256_once(
            &[b"AliquotV6Cat1-Coins|", sid, b"|", &h_pk, &m1_hat, &m2_hat],
            &mut coins_hat,
        );
        let mut theta1_hat = [0u8; 32];
        let mut theta2_hat = [0u8; 32];
        theta1_hat.copy_from_slice(&coins_hat[0..32]);
        theta2_hat.copy_from_slice(&coins_hat[32..64]);

        let ct1_hat = self.leg_lwr.pke_encrypt_m16_ct(pk1, &m1_hat, &theta1_hat);
        let mut mu32_re = [0u8; 32];
        mu32_re[0..16].copy_from_slice(&m2_hat);
        let ct2_hat = self.leg_rank.pke_encrypt_ct(pk2, &mu32_re, &theta2_hat);

        let ok1 = ct_eq_u8_slice(&ct1_hat, ct1);
        let ok2 = ct_eq_u8_slice(&ct2_hat, ct2);
        let ok_mask = ct_barrier_u8(ok1 & ok2 & lwr_tail_ok & rank_upper_ok);

        let k_valid = shake256_32(&[b"AliquotV6Cat1-SS|", sid, b"|", &h_pk, &m1_hat, &m2_hat, &h_ct]);
        let mut out = [0u8; 32];
        ct_select_bytes(ok_mask, &k_valid, &k_rej, &mut out);
        black_box(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::format;
    use alloc::string::String;

    fn hex_lower(bytes: &[u8]) -> String {
        let mut s = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            use core::fmt::Write;
            let _ = write!(&mut s, "{:02x}", b);
        }
        s
    }

    #[test]
    fn test_dual_v6_cat1_bit_exact_parity_all_3_profiles_and_suite_isolation() {
        // Exact wire sizes verified against H2.4 JSON
        assert_eq!(ALIQUOT_V6_DUAL_CAT1_TOY.pk_bytes(), 1104);
        assert_eq!(ALIQUOT_V6_DUAL_CAT1_TOY.ct_bytes(), 1964);
        assert_eq!(ALIQUOT_V6_DUAL_CAT1_LOWPK.pk_bytes(), 14977);
        assert_eq!(ALIQUOT_V6_DUAL_CAT1_LOWPK.ct_bytes(), 28255);
        assert_eq!(ALIQUOT_V6_DUAL_CAT1_LOWPK.pk_plus_ct_bytes(), 43232);
        assert_eq!(ALIQUOT_V6_DUAL_CAT1_BALANCED.pk_bytes(), 18281);
        assert_eq!(ALIQUOT_V6_DUAL_CAT1_BALANCED.ct_bytes(), 24955);
        assert_eq!(ALIQUOT_V6_DUAL_CAT1_BALANCED.pk_plus_ct_bytes(), 43236);

        // Cross-profile Suite-ID isolation under identical root seed
        let kem_low = AliquotV6DualCat1Kem::new(ALIQUOT_V6_DUAL_CAT1_LOWPK);
        let kem_bal = AliquotV6DualCat1Kem::new(ALIQUOT_V6_DUAL_CAT1_BALANCED);
        let (pk_l, sk_l) = kem_low.keygen_with_seed(b"p6-shared-root-seed-isolation-test");
        let (pk_b, sk_b) = kem_bal.keygen_with_seed(b"p6-shared-root-seed-isolation-test");
        assert_ne!(&sk_l[64..96], &sk_b[64..96], "Suite-ID z_rej collision!");
        assert_ne!(
            &pk_l[ALIQUOT_V6_DUAL_CAT1_LOWPK.lwr.pk_bytes()..],
            &pk_b[ALIQUOT_V6_DUAL_CAT1_BALANCED.lwr.pk_bytes()..],
            "Suite-ID Rank PK collision!"
        );

        let vectors = [
            (
                ALIQUOT_V6_DUAL_CAT1_TOY,
                "20ee2d73037d2a5d9a61dd227b340799306fe80e255b433f6ca8ae30439cd1db",
                "63ee4ffc518a069ca9de56f47ee44b98b08e70e28c3526d4514a86a05e4106e8",
                "d1e81cc627cd85ad5b771aeed470103b6e97720837a8a91d3867598aea0fc04b",
                "cc054938b81a2ce4212597abca685c52702f8f7de40e321d22a0741a3578166b",
                "6297b84d04602c648db7228251526cc860de53e9dcdc43b86204a7d56c708b3b",
                "8a16514146a54023722bfa178ff46382266650bf9c98ed18739f66bd50a46c07",
                "dddd61ff727dd55c0849c46096ef73092ccb26042cfb72551d06b439db000941",
                "da59a2679edba624afd366b5d17c4c7fc9ec5ba7536a1f9e08900eebc567b61a",
            ),
            (
                ALIQUOT_V6_DUAL_CAT1_LOWPK,
                "7b22df84ceccfacf77d0d961682f8a02b9ee83560ccb15038cb6b5e06ad7b7f2",
                "bab23855b238844f6e7b3c9693ad3644e10b554039144e146859f50b4c51341b",
                "84bfb5cfcdc43d45358214f74921d7c4e25bac2bd88a6b1392f0f0b02a5029f5",
                "a6a80663c2c58b488f442944b8eb10b69b0ff411148d973824e6f44553d4b720",
                "95b83bf3daf9fd369c3b2125fc2b6fb031d2e0d17d1c6d9f7d496aeb8e486846",
                "65da05db6f2ac08fee4dd1948df184ed93f07d07879e5b90cef9ccbcf874d590",
                "6e07a3f79cff854f5864c94900bd0590e5c1dede616075d57728477cd6824dfd",
                "f22b58d6d0de486e33567f654803f3d2a31bea21a8d878d3af4790fba232b647",
            ),
            (
                ALIQUOT_V6_DUAL_CAT1_BALANCED,
                "a9060d3a33d00c7f0c47d75519fe8dd15fcd1c4785e7338731be8aa2778a1aca",
                "c09ded46b123cc2fcfd12af7d4321d6d5e0ba8b0302c63bdd72e15ca35732ca2",
                "7b0911827365bfc83c9eecd128e5b1727b2dbe9e2597e9257347f93846b688ab",
                "abed115af3b7fcafb3ecda4978d73f8a593840c1b18f4ae9b69cac79f3296c54",
                "f131eeb88f7ede28c3605db670e7384919854f82279ea8abacecd309324bd5f2",
                "7e39304ddd6a5e5618b131942059f285b05dc8b6c3738c0e54425f91c4cdc683",
                "13c3cde3fb5ab698f5f5c9ff04d25efbe854bc734899c60201d4ab1f1f8ac028",
                "cc2706c496d87a130f138cda6a7affefff566a7a01e21962532e8eba766e3d4c",
            ),
        ];

        for (dp, pk_h, sk_h, ct_h, ss_h, r_lwr0, r_vtail, r_rank, r_trunc) in vectors {
            let kem = AliquotV6DualCat1Kem::new(dp);
            let kg_seed = format!("p6-parity-h24-kg|{}", dp.name);
            let enc_seed = format!("p6-parity-h24-enc|{}", dp.name);
            let (pk, sk) = kem.keygen_with_seed(kg_seed.as_bytes());
            let det = kem.encaps_detailed(&pk, enc_seed.as_bytes()).unwrap();
            let ss_dec = kem.decaps_ct(&sk, &det.ct);

            assert_eq!(hex_lower(&shake256_32(&[&pk])), pk_h, "PK mismatch {}", dp.name);
            assert_eq!(hex_lower(&shake256_32(&[&sk])), sk_h, "SK mismatch {}", dp.name);
            assert_eq!(hex_lower(&shake256_32(&[&det.ct])), ct_h, "CT mismatch {}", dp.name);
            assert_eq!(hex_lower(&det.ss), ss_h, "SS mismatch {}", dp.name);
            assert_eq!(ss_dec, det.ss, "Decaps mismatch {}", dp.name);

            let mut bad_lwr0 = det.ct.clone();
            bad_lwr0[0] ^= 0x01;
            assert_eq!(hex_lower(&kem.decaps_ct(&sk, &bad_lwr0)), r_lwr0);

            let mut bad_vtail = det.ct.clone();
            bad_vtail[dp.lwr.ct_bytes() - 1] ^= 0x01;
            assert_eq!(hex_lower(&kem.decaps_ct(&sk, &bad_vtail)), r_vtail);

            let mut bad_rank = det.ct.clone();
            *bad_rank.last_mut().unwrap() ^= 0x01;
            assert_eq!(hex_lower(&kem.decaps_ct(&sk, &bad_rank)), r_rank);

            assert_eq!(
                hex_lower(&kem.decaps_ct(&sk, &det.ct[..det.ct.len() - 1])),
                r_trunc
            );

            // Over-radius rank error injection across the full Rank `V` leg -> verify exact FO `k_rej`!
            let mut over_rank = det.ct.clone();
            let v_off = dp.lwr.ct_bytes() + dp.rank.u_bytes();
            let mut mask = alloc::vec![0u8; dp.rank.v_bytes()];
            let sid = kem.suite_id();
            shake256_once(&[b"p6-over-radius-rank|", sid], &mut mask);
            for (dst, &m) in over_rank[v_off..].iter_mut().zip(mask.iter()) {
                *dst ^= m;
            }
            let rem_v = (dp.rank.n_gab() * dp.rank.m) & 7;
            if rem_v != 0 {
                let last = over_rank.len() - 1;
                over_rank[last] &= (1u8 << rem_v) - 1;
            }
            let z_rej = &sk[64..96];
            let h_ct_over = shake256_32(&[b"AliquotV6Cat1-CT|", sid, b"|", &over_rank]);
            let exp_k_rej = shake256_32(&[b"AliquotV6Cat1-Rej|", sid, b"|", z_rej, &h_ct_over]);
            let got_over = kem.decaps_ct(&sk, &over_rank);
            assert_ne!(got_over, det.ss);
            assert_eq!(
                got_over, exp_k_rej,
                "Over-radius Rank error must yield exact FO k_rej on {}",
                dp.name
            );
        }
    }

    #[test]
    fn test_dual_v7_hardened_cat1_roundtrip_tamper_and_sizes() {
        assert_eq!(ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED.pk_bytes(), 15495);
        assert_eq!(ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED.ct_bytes(), 36863);
        assert_eq!(ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED.pk_plus_ct_bytes(), 52358);
        assert_eq!(ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED.pk_bytes(), 18799);
        assert_eq!(ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED.ct_bytes(), 33563);
        assert_eq!(ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED.pk_plus_ct_bytes(), 52362);

        for dp in [
            ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED,
            ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED,
        ] {
            let kem = AliquotV6DualCat1Kem::new(dp);
            let kg_seed = format!("p7-parity-kg|{}", dp.name);
            let enc_seed = format!("p7-parity-enc|{}", dp.name);
            let (pk, sk) = kem.keygen_with_seed(kg_seed.as_bytes());
            assert_eq!(pk.len(), dp.pk_bytes());
            assert_eq!(sk.len(), dp.sk_bytes());
            let det = kem.encaps_detailed(&pk, enc_seed.as_bytes()).unwrap();
            assert_eq!(det.ct.len(), dp.ct_bytes());
            assert_eq!(kem.decaps_ct(&sk, &det.ct), det.ss);

            let mut bad_lwr = det.ct.clone();
            bad_lwr[0] ^= 0x01;
            assert_ne!(kem.decaps_ct(&sk, &bad_lwr), det.ss);

            let mut bad_rank = det.ct.clone();
            *bad_rank.last_mut().unwrap() ^= 0x01;
            assert_ne!(kem.decaps_ct(&sk, &bad_rank), det.ss);
        }
    }
}
