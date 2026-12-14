//! Phase 6 `H2.4` (`Aliquot-v6-Dual-Cat1`) + `H4.4` (`#![no_std]` Post-Oracle `Noise_XX`)
//! Verification, Benchmark, and `10,000`-Measurement (`5,000`-Pair) Dudect CLI Harness.
//!
//! CLI Flags:
//! - `--parity-only`: Verify `4` cross-language bit-exact vector checks (`3` Dual-Cat1 KEM +
//!   `1` Post-5.1 MQ2-Turbo-128 `2,772 B`), Suite-ID isolation, and `3` Rust-to-Rust Noise_XX
//!   handshake integration & tamper tests (`7` total checks) & exit.
//! - `--no-write`: Run full checks, benchmarks, Noise_XX suite & `10,000`-measurement Dudect without writing JSON.
//! - (default): Run everything & write strict finite RFC-8259 JSON to
//!   `results/phase6_h4_4_noise_xx_benchmarks.json`.

#![forbid(unsafe_code)]

mod dudect;

use std::env;
use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::time::Instant;

use aliquot_noise_xx_rs::aliquot_dual_v6::{
    AliquotV6DualCat1Kem, AliquotV6DualCat1Params, ALIQUOT_V6_DUAL_CAT1_BALANCED,
    ALIQUOT_V6_DUAL_CAT1_LOWPK, ALIQUOT_V6_DUAL_CAT1_TOY, ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED,
    ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED,
};
use aliquot_noise_xx_rs::aliquot_rank_v5::{
    sample_dense_subspace_basis_ct, AliquotRankV5Kem, ALIQUOT_RANK_V7_BAL_LANE4,
};
use aliquot_noise_xx_rs::gabidulin_bitsliced_ct::GabidulinBitSlicedCt;
use aliquot_noise_xx_rs::gf_ct::Gf2mField;
use aliquot_noise_xx_rs::keccak_simd::{keccak_f1600_x4_with_tmp, Lane4};
use aliquot_noise_xx_rs::mq2_turbo::{Mq2TurboSign, INKPOOL_V5_MQ2_TURBO_128};
use aliquot_noise_xx_rs::noise_xx::{
    NoiseError, NoiseXxInitiator, NoiseXxProfile, NoiseXxResponder, StaticIdentity, AEAD_TAG_LEN,
};
use aliquot_noise_xx_rs::shake256::shake256_32;

use crate::dudect::{compute_stats_ms, run_paired_dudect, DudectResult, LatencyStatsMs};

#[inline]
fn finite4(v: f64) -> f64 {
    assert!(v.is_finite(), "Non-finite float detected: {}", v);
    (v * 10000.0).round() / 10000.0
}

#[inline]
fn finite3(v: f64) -> f64 {
    assert!(v.is_finite(), "Non-finite float detected: {}", v);
    (v * 1000.0).round() / 1000.0
}

#[inline]
fn finite2(v: f64) -> f64 {
    assert!(v.is_finite(), "Non-finite float detected: {}", v);
    (v * 100.0).round() / 100.0
}

fn hex_lower(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

struct DualParitySpec {
    params: AliquotV6DualCat1Params,
    pk_shake: &'static str,
    sk_shake: &'static str,
    ct_shake: &'static str,
    ss_hex: &'static str,
    rej_lwr0: &'static str,
    rej_vtail: &'static str,
    rej_rank_last: &'static str,
    rej_trunc: &'static str,
}

const DUAL_PARITY_SPECS: [DualParitySpec; 3] = [
    DualParitySpec {
        params: ALIQUOT_V6_DUAL_CAT1_TOY,
        pk_shake: "20ee2d73037d2a5d9a61dd227b340799306fe80e255b433f6ca8ae30439cd1db",
        sk_shake: "63ee4ffc518a069ca9de56f47ee44b98b08e70e28c3526d4514a86a05e4106e8",
        ct_shake: "d1e81cc627cd85ad5b771aeed470103b6e97720837a8a91d3867598aea0fc04b",
        ss_hex: "cc054938b81a2ce4212597abca685c52702f8f7de40e321d22a0741a3578166b",
        rej_lwr0: "6297b84d04602c648db7228251526cc860de53e9dcdc43b86204a7d56c708b3b",
        rej_vtail: "8a16514146a54023722bfa178ff46382266650bf9c98ed18739f66bd50a46c07",
        rej_rank_last: "dddd61ff727dd55c0849c46096ef73092ccb26042cfb72551d06b439db000941",
        rej_trunc: "da59a2679edba624afd366b5d17c4c7fc9ec5ba7536a1f9e08900eebc567b61a",
    },
    DualParitySpec {
        params: ALIQUOT_V6_DUAL_CAT1_LOWPK,
        pk_shake: "7b22df84ceccfacf77d0d961682f8a02b9ee83560ccb15038cb6b5e06ad7b7f2",
        sk_shake: "bab23855b238844f6e7b3c9693ad3644e10b554039144e146859f50b4c51341b",
        ct_shake: "84bfb5cfcdc43d45358214f74921d7c4e25bac2bd88a6b1392f0f0b02a5029f5",
        ss_hex: "a6a80663c2c58b488f442944b8eb10b69b0ff411148d973824e6f44553d4b720",
        rej_lwr0: "95b83bf3daf9fd369c3b2125fc2b6fb031d2e0d17d1c6d9f7d496aeb8e486846",
        rej_vtail: "65da05db6f2ac08fee4dd1948df184ed93f07d07879e5b90cef9ccbcf874d590",
        rej_rank_last: "6e07a3f79cff854f5864c94900bd0590e5c1dede616075d57728477cd6824dfd",
        rej_trunc: "f22b58d6d0de486e33567f654803f3d2a31bea21a8d878d3af4790fba232b647",
    },
    DualParitySpec {
        params: ALIQUOT_V6_DUAL_CAT1_BALANCED,
        pk_shake: "a9060d3a33d00c7f0c47d75519fe8dd15fcd1c4785e7338731be8aa2778a1aca",
        sk_shake: "c09ded46b123cc2fcfd12af7d4321d6d5e0ba8b0302c63bdd72e15ca35732ca2",
        ct_shake: "7b0911827365bfc83c9eecd128e5b1727b2dbe9e2597e9257347f93846b688ab",
        ss_hex: "abed115af3b7fcafb3ecda4978d73f8a593840c1b18f4ae9b69cac79f3296c54",
        rej_lwr0: "f131eeb88f7ede28c3605db670e7384919854f82279ea8abacecd309324bd5f2",
        rej_vtail: "7e39304ddd6a5e5618b131942059f285b05dc8b6c3738c0e54425f91c4cdc683",
        rej_rank_last: "13c3cde3fb5ab698f5f5c9ff04d25efbe854bc734899c60201d4ab1f1f8ac028",
        rej_trunc: "cc2706c496d87a130f138cda6a7affefff566a7a01e21962532e8eba766e3d4c",
    },
];

const MQ2_TURBO_PK_HEX: &str =
    "a4cc572b2f38882aec4c15ab82af0ea61bd9cf904a0a491143a868d79c81daa8e1d92ef8a43ad08bfe5892800d32d6f5da6748eb0a";
const MQ2_TURBO_SK_SHAKE: &str =
    "6aa7173aef3e6afd6bc71cbc5c9e11cf1dc33cbcc479584fc6585cd0ce8fc060";
const MQ2_TURBO_SIG_SHAKE: &str =
    "a699f2b6899707611e317e77b26843c3de6e9be297b7299cf1ad705896530b5b";

struct ParitySummary {
    cross_language_vector_checks_passed: usize,
    cross_language_vector_checks_total: usize,
    rust_handshake_integration_tests_passed: usize,
    rust_handshake_integration_tests_total: usize,
    total_checks_passed: usize,
    total_checks: usize,
    dual_cat1_vectors_passed: usize,
    dual_cat1_vectors_total: usize,
    suite_id_isolation_ok: bool,
    mq2_turbo_2772b_ok: bool,
    mq2_phase5_parity_json_crosschecked: bool,
    noise_xx_profiles_verified: usize,
    peer_auth_before_flight3_verified: bool,
    failure_tombstoning_verified: bool,
    all_parity_passed: bool,
}

struct NoiseTamperReport {
    passed: usize,
    total: usize,
    transcript_hash_agreement: bool,
    mutual_static_identity_agreement: bool,
    bidirectional_transport_verified: bool,
    peer_auth_before_flight3_verified: bool,
    failure_tombstoning_verified: bool,
}

fn verify_all_parity() -> ParitySummary {
    println!("\n[1a] Cross-Language Bit-Exact Vector Parity (4 checks: 3 Dual-Cat1 KEM + 1 Post-5.1 MQ2-Turbo-128):");
    let mut dual_ok = 0usize;
    for spec in &DUAL_PARITY_SPECS {
        let dp = spec.params;
        let kem = AliquotV6DualCat1Kem::new(dp);
        let kg_seed = format!("p6-parity-h24-kg|{}", dp.name);
        let enc_seed = format!("p6-parity-h24-enc|{}", dp.name);
        let (pk, sk) = kem.keygen_with_seed(kg_seed.as_bytes());
        let det = kem
            .encaps_detailed(&pk, enc_seed.as_bytes())
            .expect("encaps_detailed failed");
        let ss_dec = kem.decaps_ct(&sk, &det.ct);

        assert_eq!(pk.len(), dp.pk_bytes());
        assert_eq!(sk.len(), dp.sk_bytes());
        assert_eq!(det.ct.len(), dp.ct_bytes());
        assert_eq!(hex_lower(&shake256_32(&[&pk])), spec.pk_shake);
        assert_eq!(hex_lower(&shake256_32(&[&sk])), spec.sk_shake);
        assert_eq!(hex_lower(&shake256_32(&[&det.ct])), spec.ct_shake);
        assert_eq!(hex_lower(&det.ss), spec.ss_hex);
        assert_eq!(ss_dec, det.ss);

        let mut bad_lwr0 = det.ct.clone();
        bad_lwr0[0] ^= 0x01;
        assert_eq!(hex_lower(&kem.decaps_ct(&sk, &bad_lwr0)), spec.rej_lwr0);

        let mut bad_vtail = det.ct.clone();
        bad_vtail[dp.lwr.ct_bytes() - 1] ^= 0x01;
        assert_eq!(hex_lower(&kem.decaps_ct(&sk, &bad_vtail)), spec.rej_vtail);

        let mut bad_rank = det.ct.clone();
        *bad_rank.last_mut().unwrap() ^= 0x01;
        assert_eq!(hex_lower(&kem.decaps_ct(&sk, &bad_rank)), spec.rej_rank_last);

        assert_eq!(
            hex_lower(&kem.decaps_ct(&sk, &det.ct[..det.ct.len() - 1])),
            spec.rej_trunc
        );

        dual_ok += 1;
        println!(
            "  PASS {:28} | PK={:5} B CT={:5} B Sum={:5} B | PK/SK/CT/SS + 4/4 Tampers BIT-EXACT",
            dp.name,
            dp.pk_bytes(),
            dp.ct_bytes(),
            dp.pk_plus_ct_bytes()
        );
    }

    // Cross-profile Suite-ID isolation
    let kem_low = AliquotV6DualCat1Kem::new(ALIQUOT_V6_DUAL_CAT1_LOWPK);
    let kem_bal = AliquotV6DualCat1Kem::new(ALIQUOT_V6_DUAL_CAT1_BALANCED);
    let shared_seed = b"p6-shared-root-seed-isolation-test";
    let (pk_l, sk_l) = kem_low.keygen_with_seed(shared_seed);
    let (pk_b, sk_b) = kem_bal.keygen_with_seed(shared_seed);
    let suite_iso = (sk_l[64..96] != sk_b[64..96])
        && (pk_l[ALIQUOT_V6_DUAL_CAT1_LOWPK.lwr.pk_bytes()..]
            != pk_b[ALIQUOT_V6_DUAL_CAT1_BALANCED.lwr.pk_bytes()..]);
    assert!(suite_iso, "Suite-ID isolation failed!");
    println!("  PASS Suite-ID Domain Isolation      | LowPK vs Balanced z_rej & Rank PK strictly distinct");

    // Post-5.1 Hardened InkPool-v5-MQ2-Turbo-128 (`53 B` PK, `2,772 B` Sig)
    let sig_eng = Mq2TurboSign::new(INKPOOL_V5_MQ2_TURBO_128);
    let (sig_pk, sig_sk) = sig_eng.keygen_with_seed(b"p5-parity-5a-kg|InkPool-v5-MQ2-Turbo-128");
    let sig_msg = b"InkPool-Phase5-Parity|InkPool-v5-MQ2-Turbo-128";
    let sig = sig_eng.sign_with_rand(
        &sig_sk,
        sig_msg,
        b"p5-parity-5a-op|InkPool-v5-MQ2-Turbo-128",
    );
    let sig_digest = hex_lower(&shake256_32(&[&sig]));
    let mut bad_sig = sig.clone();
    bad_sig[64] ^= 0x01;
    let mq2_ok = sig_pk.len() == 53
        && sig_sk.len() == 149
        && sig.len() == 2772
        && hex_lower(&sig_pk) == MQ2_TURBO_PK_HEX
        && hex_lower(&shake256_32(&[&sig_sk])) == MQ2_TURBO_SK_SHAKE
        && sig_digest == MQ2_TURBO_SIG_SHAKE
        && sig_eng.verify(&sig_pk, sig_msg, &sig)
        && !sig_eng.verify(&sig_pk, b"wrong-msg", &sig)
        && !sig_eng.verify(&sig_pk, sig_msg, &bad_sig);
    assert!(mq2_ok, "MQ2-Turbo-128 2772B cross-language vector check failed!");

    // Optional cross-check against phase5_parity_vectors.json if updated to 2,772 B
    let p5_parity_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../phase5_horizon/prototype/phase5_parity_vectors.json");
    let mut p5_json_crosschecked = false;
    if let Ok(text) = fs::read_to_string(&p5_parity_path) {
        if text.contains("\"sig_bytes\": 2772") && text.contains(MQ2_TURBO_SIG_SHAKE) {
            p5_json_crosschecked = true;
        }
    }
    println!(
        "  PASS {:28} | PK=   53 B Sig= 2772 B | 144b H_chk + GF(2^136) QS BIT-EXACT (p5_json_2772={})",
        INKPOOL_V5_MQ2_TURBO_128.name(), p5_json_crosschecked
    );

    // Same-implementation Rust Initiator<->Responder Noise_XX integration & tamper suite across Toy, LowPK, Balanced
    println!("\n[1b] Rust-to-Rust Noise_XX Handshake Integration & Tamper Tests (3 checks: Toy/LowPK/Balanced, same-implementation):");
    let profiles = [NoiseXxProfile::Toy, NoiseXxProfile::LowPk, NoiseXxProfile::Balanced];
    let mut noise_ok = 0usize;
    let mut peer_auth_all_ok = true;
    let mut tombstoning_all_ok = true;
    for prof in profiles {
        let rep = verify_noise_xx_profile_tamper(prof);
        assert_eq!(rep.passed, rep.total);
        assert!(rep.transcript_hash_agreement);
        assert!(rep.mutual_static_identity_agreement);
        assert!(rep.bidirectional_transport_verified);
        peer_auth_all_ok &= rep.peer_auth_before_flight3_verified;
        tombstoning_all_ok &= rep.failure_tombstoning_verified;
        noise_ok += 1;
        let (f1, f2, f3, tot) = prof.empty_payload_wire_bytes();
        println!(
            "  PASS Noise_XX ({:?}) | Wire: F1={} B, F2={} B, F3={} B, Total={} B | Tampers: {}/{}",
            prof, f1, f2, f3, tot, rep.passed, rep.total
        );
    }

    let cross_lang_passed = dual_ok + usize::from(mq2_ok);
    let cross_lang_total = DUAL_PARITY_SPECS.len() + 1;
    let rust_hs_total = profiles.len();
    let total_passed = cross_lang_passed + noise_ok;
    let total_checks = cross_lang_total + rust_hs_total;
    let all_ok = cross_lang_passed == cross_lang_total
        && noise_ok == rust_hs_total
        && suite_iso
        && peer_auth_all_ok
        && tombstoning_all_ok;

    ParitySummary {
        cross_language_vector_checks_passed: cross_lang_passed,
        cross_language_vector_checks_total: cross_lang_total,
        rust_handshake_integration_tests_passed: noise_ok,
        rust_handshake_integration_tests_total: rust_hs_total,
        total_checks_passed: total_passed,
        total_checks,
        dual_cat1_vectors_passed: dual_ok,
        dual_cat1_vectors_total: DUAL_PARITY_SPECS.len(),
        suite_id_isolation_ok: suite_iso,
        mq2_turbo_2772b_ok: mq2_ok,
        mq2_phase5_parity_json_crosschecked: p5_json_crosschecked,
        noise_xx_profiles_verified: noise_ok,
        peer_auth_before_flight3_verified: peer_auth_all_ok,
        failure_tombstoning_verified: tombstoning_all_ok,
        all_parity_passed: all_ok,
    }
}

fn verify_noise_xx_profile_tamper(profile: NoiseXxProfile) -> NoiseTamperReport {
    let id_i = StaticIdentity::generate(profile, b"p6-nxx-i-sig", b"p6-nxx-i-kem");
    let id_r = StaticIdentity::generate(profile, b"p6-nxx-r-sig", b"p6-nxx-r-kem");
    let prologue = b"InkPool-Aliquot-Phase6-NoiseXX-Audit";

    let mut init = NoiseXxInitiator::new(&id_i, prologue);
    let mut resp = NoiseXxResponder::new(&id_r, prologue);
    let msg1 = init.write_message_1(b"ephem-a", b"p1").unwrap();
    let (p1, msg2) = resp
        .read_message_1_and_write_message_2(&msg1, b"ee-a", b"sr-a", b"p2")
        .unwrap();
    assert_eq!(p1, b"p1");
    let (p2, msg3, mut si) = init
        .read_message_2_authorize_and_write_message_3(
            &msg2,
            |r_sig_pk, r_kem_pk| r_sig_pk == id_r.sig_pk.as_slice() && r_kem_pk == id_r.kem_pk.as_slice(),
            b"es-a",
            b"si-a",
            b"p3",
        )
        .unwrap();
    assert_eq!(p2, b"p2");
    let (p3, mut sr) = resp
        .read_message_3_with_auth(&msg3, |i_sig_pk| i_sig_pk == id_i.sig_pk.as_slice())
        .unwrap();
    assert_eq!(p3, b"p3");

    let transcript_hash_agreement = si.handshake_hash == sr.handshake_hash;
    let mutual_static_identity_agreement =
        si.remote_static_sig_pk == id_r.sig_pk && sr.remote_static_sig_pk == id_i.sig_pk;
    assert!(transcript_hash_agreement);
    assert!(mutual_static_identity_agreement);

    let mut passed = 0usize;
    let mut total = 0usize;
    let mut peer_auth_before_flight3_verified = false;
    let mut failure_tombstoning_verified = true;

    // 0. Named-peer authorization check (`APP-P6-NOISE-PEER-AUTH-ORDER`): rogue responder rejected BEFORE Flight 3
    {
        let id_rogue = StaticIdentity::generate(profile, b"p6-nxx-rogue-sig", b"p6-nxx-rogue-kem");
        let mut i_np = NoiseXxInitiator::new(&id_i, prologue);
        let mut r_rogue = NoiseXxResponder::new(&id_rogue, prologue);
        let m1_np = i_np.write_message_1(b"ephem-np", b"p1").unwrap();
        let (_, m2_np) = r_rogue
            .read_message_1_and_write_message_2(&m1_np, b"ee-np", b"sr-np", b"p2")
            .unwrap();
        total += 1;
        if matches!(
            i_np.read_message_2_authorize_and_write_message_3(
                &m2_np,
                |r_sig_pk, _| r_sig_pk == id_r.sig_pk.as_slice(),
                b"es-np",
                b"si-np",
                b"p3",
            ),
            Err(NoiseError::PeerUnauthorized)
        ) {
            passed += 1;
            peer_auth_before_flight3_verified = true;
        }
        failure_tombstoning_verified &= matches!(
            i_np.write_message_3(b"es-np2", b"si-np2", b"p3"),
            Err(NoiseError::InvalidState)
        );
    }

    // Bidirectional transport checks
    let c1 = si.send_message(b"ping-from-I").unwrap();
    let rx1 = sr.recv_message(&c1).unwrap();
    let c2 = sr.send_message(b"pong-from-R").unwrap();
    let rx2 = si.recv_message(&c2).unwrap();
    let bidirectional_transport_verified = rx1 == b"ping-from-I" && rx2 == b"pong-from-R";
    assert!(bidirectional_transport_verified);

    // 1. Replay rejection
    total += 1;
    if sr.recv_message(&c1) == Err(NoiseError::AeadAuthFailed) {
        passed += 1;
    }
    // 2. Reflection rejection
    total += 1;
    if si.recv_message(&c1) == Err(NoiseError::AeadAuthFailed) {
        passed += 1;
    }
    // 3. Transport ciphertext tamper rejection
    let c3 = si.send_message(b"secret-payload").unwrap();
    let mut bad_c3 = c3.clone();
    bad_c3[0] ^= 0x01;
    total += 1;
    if sr.recv_message(&bad_c3) == Err(NoiseError::AeadAuthFailed) {
        passed += 1;
    }
    // 4. Flight 1 MITM payload tamper -> Flight 2 transcript mismatch rejected by Initiator
    {
        let mut i2 = NoiseXxInitiator::new(&id_i, prologue);
        let mut r2 = NoiseXxResponder::new(&id_r, prologue);
        let mut m1 = i2.write_message_1(b"ephem-b", b"p1").unwrap();
        *m1.last_mut().unwrap() ^= 0x01;
        let (_, m2) = r2
            .read_message_1_and_write_message_2(&m1, b"ee-b", b"sr-b", b"p2")
            .unwrap();
        total += 1;
        if i2.read_message_2(&m2).is_err() {
            passed += 1;
        }
        failure_tombstoning_verified &= i2.read_message_2(&m2) == Err(NoiseError::InvalidState);
    }
    // 5-7. Flight 2 tampers (`ct_ee`, `enc_s_R`, `enc_sig_R` / `enc_p2`)
    let kp = profile.kem_params();
    for off in [0usize, kp.ct_bytes() + 8, msg2.len() - 1] {
        let mut i2 = NoiseXxInitiator::new(&id_i, prologue);
        let mut r2 = NoiseXxResponder::new(&id_r, prologue);
        let m1 = i2.write_message_1(b"ephem-c", b"p1").unwrap();
        let (_, mut m2) = r2
            .read_message_1_and_write_message_2(&m1, b"ee-c", b"sr-c", b"p2")
            .unwrap();
        m2[off] ^= 0x01;
        total += 1;
        if i2.read_message_2(&m2).is_err() {
            passed += 1;
        }
        failure_tombstoning_verified &= i2.read_message_2(&m2) == Err(NoiseError::InvalidState);
    }
    // 8-10. Flight 3 tampers (`ct_es`, `enc_s_I`, `enc_sig_I` / `enc_p3`)
    for off in [0usize, kp.ct_bytes() + 8, msg3.len() - 1] {
        let mut i2 = NoiseXxInitiator::new(&id_i, prologue);
        let mut r2 = NoiseXxResponder::new(&id_r, prologue);
        let m1 = i2.write_message_1(b"ephem-d", b"p1").unwrap();
        let (_, m2) = r2
            .read_message_1_and_write_message_2(&m1, b"ee-d", b"sr-d", b"p2")
            .unwrap();
        let (_, mut m3, _) = i2
            .read_message_2_authorize_and_write_message_3(
                &m2,
                |pk, _| pk == id_r.sig_pk.as_slice(),
                b"es-d",
                b"si-d",
                b"p3",
            )
            .unwrap();
        m3[off] ^= 0x01;
        total += 1;
        if r2.read_message_3(&m3).is_err() {
            passed += 1;
        }
        failure_tombstoning_verified &= matches!(r2.read_message_3(&m3), Err(NoiseError::InvalidState));
    }

    NoiseTamperReport {
        passed,
        total,
        transcript_hash_agreement,
        mutual_static_identity_agreement,
        bidirectional_transport_verified,
        peer_auth_before_flight3_verified,
        failure_tombstoning_verified,
    }
}

struct KemBench {
    params: AliquotV6DualCat1Params,
    keygen: LatencyStatsMs,
    encaps: LatencyStatsMs,
    decaps: LatencyStatsMs,
}

fn bench_dual_cat1_kem(params: AliquotV6DualCat1Params, trials: usize) -> KemBench {
    let kem = AliquotV6DualCat1Kem::new(params);
    // Warmup
    let (wpk, wsk) = kem.keygen_with_seed(b"warmup-kg");
    let (wct, wss) = kem.encaps_with_seed(&wpk, b"warmup-enc").unwrap();
    assert_eq!(kem.decaps_ct(&wsk, &wct), wss);

    let mut t_kg = Vec::with_capacity(trials);
    let mut t_enc = Vec::with_capacity(trials);
    let mut t_dec = Vec::with_capacity(trials);
    for tr in 0..trials {
        let s_kg = format!("bench-kg-{}-{}", params.name, tr);
        let s_enc = format!("bench-enc-{}-{}", params.name, tr);

        let t0 = Instant::now();
        let (pk, sk) = kem.keygen_with_seed(s_kg.as_bytes());
        t_kg.push(t0.elapsed().as_secs_f64() * 1000.0);

        let t0 = Instant::now();
        let (ct, ss) = kem.encaps_with_seed(&pk, s_enc.as_bytes()).unwrap();
        t_enc.push(t0.elapsed().as_secs_f64() * 1000.0);

        let t0 = Instant::now();
        let ss2 = kem.decaps_ct(&sk, &ct);
        t_dec.push(t0.elapsed().as_secs_f64() * 1000.0);
        assert_eq!(black_box(ss2), ss);
    }

    KemBench {
        params,
        keygen: compute_stats_ms(&t_kg),
        encaps: compute_stats_ms(&t_enc),
        decaps: compute_stats_ms(&t_dec),
    }
}

struct SigBench {
    keygen: LatencyStatsMs,
    sign: LatencyStatsMs,
    verify: LatencyStatsMs,
}

fn bench_mq2_turbo(trials: usize) -> SigBench {
    let eng = Mq2TurboSign::new(INKPOOL_V5_MQ2_TURBO_128);
    let (wpk, wsk) = eng.keygen_with_seed(b"mq2-warmup-kg");
    let wsig = eng.sign_with_rand(&wsk, b"mq2-warmup-msg", b"mq2-warmup-opt");
    assert!(eng.verify(&wpk, b"mq2-warmup-msg", &wsig));

    let mut t_kg = Vec::with_capacity(trials);
    let mut t_sn = Vec::with_capacity(trials);
    let mut t_vf = Vec::with_capacity(trials);
    for tr in 0..trials {
        let skg = format!("mq2-bench-kg-{}", tr);
        let sop = format!("mq2-bench-op-{}", tr);
        let msg = format!("mq2-bench-msg-{}", tr);

        let t0 = Instant::now();
        let (pk, sk) = eng.keygen_with_seed(skg.as_bytes());
        t_kg.push(t0.elapsed().as_secs_f64() * 1000.0);

        let t0 = Instant::now();
        let sig = eng.sign_with_rand(&sk, msg.as_bytes(), sop.as_bytes());
        t_sn.push(t0.elapsed().as_secs_f64() * 1000.0);

        let t0 = Instant::now();
        let ok = eng.verify(&pk, msg.as_bytes(), &sig);
        t_vf.push(t0.elapsed().as_secs_f64() * 1000.0);
        assert!(black_box(ok));
    }
    SigBench {
        keygen: compute_stats_ms(&t_kg),
        sign: compute_stats_ms(&t_sn),
        verify: compute_stats_ms(&t_vf),
    }
}

struct NoiseBench {
    profile: NoiseXxProfile,
    f1_bytes: usize,
    f2_bytes: usize,
    f3_bytes: usize,
    total_bytes: usize,
    kem_wire_bytes: usize,
    sig_wire_bytes: usize,
    aead_and_framing_bytes: usize,
    f1_init: LatencyStatsMs,
    f2_resp: LatencyStatsMs,
    f3_init: LatencyStatsMs,
    f3_resp: LatencyStatsMs,
    init_total: LatencyStatsMs,
    resp_total: LatencyStatsMs,
    end_to_end: LatencyStatsMs,
    transcript_hash_agreement: bool,
    mutual_static_identity_agreement: bool,
    bidirectional_transport_verified: bool,
    tampers_passed: usize,
    tampers_total: usize,
}

fn bench_noise_xx(profile: NoiseXxProfile, trials: usize) -> NoiseBench {
    let id_i = StaticIdentity::generate(profile, b"bench-nxx-i-sig", b"bench-nxx-i-kem");
    let id_r = StaticIdentity::generate(profile, b"bench-nxx-r-sig", b"bench-nxx-r-kem");
    let prologue = b"InkPool-Aliquot-Phase6-NoiseXX-Bench";

    // Warmup
    {
        let mut init = NoiseXxInitiator::new(&id_i, prologue);
        let mut resp = NoiseXxResponder::new(&id_r, prologue);
        let m1 = init.write_message_1(b"w-e", b"").unwrap();
        let (_, m2) = resp
            .read_message_1_and_write_message_2(&m1, b"w-ee", b"w-sr", b"")
            .unwrap();
        let (_, m3, si) = init
            .read_message_2_authorize_and_write_message_3(
                &m2,
                |pk, _| pk == id_r.sig_pk.as_slice(),
                b"w-es",
                b"w-si",
                b"",
            )
            .unwrap();
        let (_, sr) = resp.read_message_3(&m3).unwrap();
        assert_eq!(si.handshake_hash, sr.handshake_hash);
    }

    let mut f1_ms = Vec::with_capacity(trials);
    let mut f2_ms = Vec::with_capacity(trials);
    let mut f3i_ms = Vec::with_capacity(trials);
    let mut f3r_ms = Vec::with_capacity(trials);
    let mut init_ms = Vec::with_capacity(trials);
    let mut resp_ms = Vec::with_capacity(trials);
    let mut e2e_ms = Vec::with_capacity(trials);

    let mut actual_lens = (0usize, 0usize, 0usize);
    let mut all_transcript_match = true;
    let mut all_identity_match = true;
    for tr in 0..trials {
        let se = format!("hs-e-{}", tr);
        let see = format!("hs-ee-{}", tr);
        let ses = format!("hs-es-{}", tr);
        let ssr = format!("hs-sr-{}", tr);
        let ssi = format!("hs-si-{}", tr);

        let mut init = NoiseXxInitiator::new(&id_i, prologue);
        let mut resp = NoiseXxResponder::new(&id_r, prologue);

        let t0 = Instant::now();
        let m1 = init.write_message_1(se.as_bytes(), b"").unwrap();
        let d_f1 = t0.elapsed().as_secs_f64() * 1000.0;

        let t0 = Instant::now();
        let (_, m2) = resp
            .read_message_1_and_write_message_2(&m1, see.as_bytes(), ssr.as_bytes(), b"")
            .unwrap();
        let d_f2 = t0.elapsed().as_secs_f64() * 1000.0;

        let t0 = Instant::now();
        let (_, m3, si) = init
            .read_message_2_authorize_and_write_message_3(
                &m2,
                |r_sig_pk, r_kem_pk| r_sig_pk == id_r.sig_pk.as_slice() && r_kem_pk == id_r.kem_pk.as_slice(),
                ses.as_bytes(),
                ssi.as_bytes(),
                b"",
            )
            .unwrap();
        let d_f3i = t0.elapsed().as_secs_f64() * 1000.0;

        let t0 = Instant::now();
        let (_, sr) = resp
            .read_message_3_with_auth(&m3, |i_sig_pk| i_sig_pk == id_i.sig_pk.as_slice())
            .unwrap();
        let d_f3r = t0.elapsed().as_secs_f64() * 1000.0;

        all_transcript_match &= si.handshake_hash == sr.handshake_hash;
        all_identity_match &=
            si.remote_static_sig_pk == id_r.sig_pk && sr.remote_static_sig_pk == id_i.sig_pk;
        assert!(all_transcript_match);
        assert!(all_identity_match);

        actual_lens = (m1.len(), m2.len(), m3.len());
        f1_ms.push(d_f1);
        f2_ms.push(d_f2);
        f3i_ms.push(d_f3i);
        f3r_ms.push(d_f3r);
        init_ms.push(d_f1 + d_f3i);
        resp_ms.push(d_f2 + d_f3r);
        e2e_ms.push(d_f1 + d_f2 + d_f3i + d_f3r);
    }

    let (ef1, ef2, ef3, etot) = profile.empty_payload_wire_bytes();
    assert_eq!(actual_lens, (ef1, ef2, ef3));
    let kp = profile.kem_params();
    let sp = profile.sig_params();
    let kem_wire_bytes = 2 * kp.pk_bytes() + 2 * kp.ct_bytes();
    let sig_wire_bytes = 2 * sp.pk_bytes() + 2 * sp.sig_bytes();
    let aead_and_framing_bytes = etot - kem_wire_bytes - sig_wire_bytes;
    assert_eq!(aead_and_framing_bytes, 6 * AEAD_TAG_LEN + 12);

    let rep = verify_noise_xx_profile_tamper(profile);

    NoiseBench {
        profile,
        f1_bytes: ef1,
        f2_bytes: ef2,
        f3_bytes: ef3,
        total_bytes: etot,
        kem_wire_bytes,
        sig_wire_bytes,
        aead_and_framing_bytes,
        f1_init: compute_stats_ms(&f1_ms),
        f2_resp: compute_stats_ms(&f2_ms),
        f3_init: compute_stats_ms(&f3i_ms),
        f3_resp: compute_stats_ms(&f3r_ms),
        init_total: compute_stats_ms(&init_ms),
        resp_total: compute_stats_ms(&resp_ms),
        end_to_end: compute_stats_ms(&e2e_ms),
        transcript_hash_agreement: all_transcript_match && rep.transcript_hash_agreement,
        mutual_static_identity_agreement: all_identity_match && rep.mutual_static_identity_agreement,
        bidirectional_transport_verified: rep.bidirectional_transport_verified,
        tampers_passed: rep.passed,
        tampers_total: rep.total,
    }
}

struct AeadBench {
    msg_bytes: usize,
    seal_us: f64,
    open_us: f64,
    seal_mib_s: f64,
    open_mib_s: f64,
}

fn bench_transport_aead(msg_bytes: usize, iters: usize) -> AeadBench {
    let id_i = StaticIdentity::generate(NoiseXxProfile::Toy, b"t-i-s", b"t-i-k");
    let id_r = StaticIdentity::generate(NoiseXxProfile::Toy, b"t-r-s", b"t-r-k");
    let mut init = NoiseXxInitiator::new(&id_i, b"aead-bench");
    let mut resp = NoiseXxResponder::new(&id_r, b"aead-bench");
    let m1 = init.write_message_1(b"ae-e", b"").unwrap();
    let (_, m2) = resp
        .read_message_1_and_write_message_2(&m1, b"ae-ee", b"ae-sr", b"")
        .unwrap();
    let (_, m3, mut si) = init
        .read_message_2_authorize_and_write_message_3(
            &m2,
            |r_sig_pk, _| r_sig_pk == id_r.sig_pk.as_slice(),
            b"ae-es",
            b"ae-si",
            b"",
        )
        .unwrap();
    let (_, mut sr) = resp.read_message_3(&m3).unwrap();

    let pt = vec![0x5Au8; msg_bytes];
    // Warmup
    for _ in 0..32 {
        let c = si.send_message(&pt).unwrap();
        let p = sr.recv_message(&c).unwrap();
        assert_eq!(p.len(), msg_bytes);
    }

    let mut cts = Vec::with_capacity(iters);
    let t0 = Instant::now();
    for _ in 0..iters {
        cts.push(si.send_message(&pt).unwrap());
    }
    let dt_seal_s = t0.elapsed().as_secs_f64();

    let t0 = Instant::now();
    for ct in &cts {
        let p = sr.recv_message(ct).unwrap();
        black_box(p);
    }
    let dt_open_s = t0.elapsed().as_secs_f64();

    let total_mib = (msg_bytes as f64 * iters as f64) / (1024.0 * 1024.0);
    AeadBench {
        msg_bytes,
        seal_us: finite2((dt_seal_s * 1_000_000.0) / iters as f64),
        open_us: finite2((dt_open_s * 1_000_000.0) / iters as f64),
        seal_mib_s: finite2(total_mib / dt_seal_s),
        open_mib_s: finite2(total_mib / dt_open_s),
    }
}

fn run_dudect_for_profile(params: AliquotV6DualCat1Params, measurements: usize) -> DudectResult {
    let kem = AliquotV6DualCat1Kem::new(params);
    let corpus = 16usize;
    let mut sks = Vec::with_capacity(corpus);
    let mut valid_cts = Vec::with_capacity(corpus);
    let mut tampered_cts = Vec::with_capacity(corpus);

    for i in 0..corpus {
        let skg = format!("dudect-kg-{}-{}", params.name, i);
        let senc = format!("dudect-enc-{}-{}", params.name, i);
        let (pk, sk) = kem.keygen_with_seed(skg.as_bytes());
        let (ct, ss) = kem.encaps_with_seed(&pk, senc.as_bytes()).unwrap();
        assert_eq!(kem.decaps_ct(&sk, &ct), ss);

        let mut bad = ct.clone();
        if (i & 1) == 0 {
            // Flip bit in LWR leg
            bad[i % params.lwr.ct_bytes()] ^= 0x01;
        } else {
            // Flip bit in Rank leg
            let r_off = params.lwr.ct_bytes() + (i % params.rank.ct_bytes());
            bad[r_off] ^= 0x01;
        }
        assert_ne!(kem.decaps_ct(&sk, &bad), ss);

        sks.push(sk);
        valid_cts.push(ct);
        tampered_cts.push(bad);
    }

    let label = format!("{}::decaps_ct (valid vs tampered LWR/Rank CT)", params.name);
    run_paired_dudect(
        &label,
        corpus,
        measurements,
        |slot| kem.decaps_ct(&sks[slot], &valid_cts[slot]),
        |slot| kem.decaps_ct(&sks[slot], &tampered_cts[slot]),
    )
}

fn fmt_stats(st: &LatencyStatsMs) -> String {
    format!(
        "{{ \"mean_ms\": {}, \"median_ms\": {}, \"p95_ms\": {}, \"stdev_ms\": {} }}",
        finite3(st.mean_ms),
        finite3(st.median_ms),
        finite3(st.p95_ms),
        finite3(st.stdev_ms)
    )
}

struct CrateSourceGateAudit {
    forbid_unsafe_code: bool,
    no_std_lib_with_alloc: bool,
    external_crates_count: usize,
}

fn audit_crate_source_gates() -> CrateSourceGateAudit {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let src_dir = manifest_dir.join("src");
    let lib_src = fs::read_to_string(src_dir.join("lib.rs")).unwrap_or_default();
    let main_src = fs::read_to_string(src_dir.join("main.rs")).unwrap_or_default();
    let cargo_toml = fs::read_to_string(manifest_dir.join("Cargo.toml")).unwrap_or_default();

    let forbid_attr = "#![forbid(unsafe_code)]";
    let forbid_unsafe_code = lib_src.contains(forbid_attr) && main_src.contains(forbid_attr);

    let mut lib_has_std_import = false;
    if let Ok(rd) = fs::read_dir(&src_dir) {
        for entry in rd.flatten() {
            let p = entry.path();
            let Some(name) = p.file_name().and_then(|s| s.to_str()) else {
                continue;
            };
            if !name.ends_with(".rs") || name == "main.rs" || name == "dudect.rs" {
                continue;
            }
            if let Ok(text) = fs::read_to_string(&p) {
                for line in text.lines() {
                    let trimmed = line.trim();
                    if trimmed.starts_with("#[cfg(test)]") {
                        break;
                    }
                    if trimmed.starts_with("use std::") || trimmed.starts_with("extern crate std") {
                        lib_has_std_import = true;
                        break;
                    }
                }
            }
        }
    }
    let no_std_lib_with_alloc =
        lib_src.contains("#![no_std]") && lib_src.contains("extern crate alloc;") && !lib_has_std_import;

    let mut in_deps = false;
    let mut external_crates_count = 0usize;
    for line in cargo_toml.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with('[') {
            in_deps = trimmed == "[dependencies]";
            continue;
        }
        if in_deps && trimmed.contains('=') {
            external_crates_count += 1;
        }
    }

    CrateSourceGateAudit {
        forbid_unsafe_code,
        no_std_lib_with_alloc,
        external_crates_count,
    }
}

struct AsmScanResult {
    lib_files_scanned: usize,
    lib_asm_file_name: String,
    lib_asm_line_count: Option<usize>,
    lib_div_idiv: Option<usize>,
    bin_harness_div_idiv: Option<usize>,
    combined_shake256_hex: String,
}

fn count_div_idiv_in_asm_bytes(bytes: &[u8]) -> (usize, usize) {
    let mut cnt = 0usize;
    let mut lines = 0usize;
    if let Ok(text) = core::str::from_utf8(bytes) {
        for line in text.lines() {
            lines += 1;
            let trimmed = line.trim();
            if trimmed.is_empty()
                || trimmed.starts_with('.')
                || trimmed.starts_with('#')
                || trimmed.starts_with("//")
            {
                continue;
            }
            if let Some(tok) = trimmed.split_whitespace().next() {
                if matches!(
                    tok,
                    "div" | "divb" | "divw" | "divl" | "divq" | "idiv" | "idivb" | "idivw" | "idivl" | "idivq"
                ) {
                    cnt += 1;
                }
            }
        }
    }
    (cnt, lines)
}

fn scan_release_asm_div_idiv() -> AsmScanResult {
    let asm_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("release")
        .join("deps");
    let mut lib_paths: Vec<std::path::PathBuf> = Vec::new();
    let mut bin_paths: Vec<std::path::PathBuf> = Vec::new();
    if let Ok(rd) = fs::read_dir(&asm_dir) {
        for entry in rd.flatten() {
            let p = entry.path();
            if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
                if name.ends_with(".s") && name.starts_with("aliquot_noise_xx_rs-") {
                    lib_paths.push(p);
                } else if name == "aliquot_noise_xx_rs.s" {
                    bin_paths.push(p);
                }
            }
        }
    }
    // Select ONLY the latest modified `#![no_std]` crate library `.s` artifact (benchmark harness TU excluded)
    // so stale hashes from earlier builds cannot contaminate crate div/idiv counts or the SHAKE256 digest.
    lib_paths.sort_by_key(|p| {
        let mtime = fs::metadata(p).and_then(|m| m.modified()).ok();
        (mtime, p.clone())
    });
    bin_paths.sort_by_key(|p| {
        let mtime = fs::metadata(p).and_then(|m| m.modified()).ok();
        (mtime, p.clone())
    });
    let Some(latest_lib_path) = lib_paths.last() else {
        return AsmScanResult {
            lib_files_scanned: 0,
            lib_asm_file_name: String::from("not_scanned"),
            lib_asm_line_count: None,
            lib_div_idiv: None,
            bin_harness_div_idiv: None,
            combined_shake256_hex: String::from("not_scanned"),
        };
    };
    let lib_asm_file_name = latest_lib_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("unknown")
        .to_string();
    let mut hasher = aliquot_noise_xx_rs::shake256::Shake256::new();
    let (lib_div, lib_lines) = if let Ok(bytes) = fs::read(latest_lib_path) {
        hasher.absorb(&bytes);
        count_div_idiv_in_asm_bytes(&bytes)
    } else {
        return AsmScanResult {
            lib_files_scanned: 0,
            lib_asm_file_name: String::from("not_scanned"),
            lib_asm_line_count: None,
            lib_div_idiv: None,
            bin_harness_div_idiv: None,
            combined_shake256_hex: String::from("not_scanned"),
        };
    };
    let bin_div = bin_paths
        .last()
        .and_then(|path| fs::read(path).ok())
        .map(|bytes| count_div_idiv_in_asm_bytes(&bytes).0);
    let mut digest = [0u8; 32];
    hasher.squeeze(&mut digest);
    AsmScanResult {
        lib_files_scanned: 1,
        lib_asm_file_name,
        lib_asm_line_count: Some(lib_lines),
        lib_div_idiv: Some(lib_div),
        bin_harness_div_idiv: bin_div,
        combined_shake256_hex: hex_lower(&digest),
    }
}

fn resolve_v7_dual_profile(key: &str) -> AliquotV6DualCat1Params {
    match key {
        "lowpk" | "dual-v7-lowpk" | "Aliquot-v7-Dual-Cat1-LowPK-Hardened" => {
            ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED
        }
        "bal" | "balanced" | "dual-v7-bal" | "Aliquot-v7-Dual-Cat1-Balanced-Hardened" => {
            ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED
        }
        other => panic!("Unknown --v7 dual Cat-1 profile: {}", other),
    }
}

fn push_len_prefixed(buf: &mut Vec<u8>, slice: &[u8]) {
    buf.extend_from_slice(&(slice.len() as u32).to_le_bytes());
    buf.extend_from_slice(slice);
}

fn read_len_prefixed<'a>(raw: &'a [u8], cursor: &mut usize) -> &'a [u8] {
    let n = u32::from_le_bytes(raw[*cursor..*cursor + 4].try_into().unwrap()) as usize;
    *cursor += 4;
    let out = &raw[*cursor..*cursor + n];
    *cursor += n;
    out
}

fn run_v7_dump(args: &[String]) {
    let params = resolve_v7_dual_profile(&args[2]);
    let kg_seed = args[3].as_bytes();
    let enc_seed = args[4].as_bytes();
    let out_path = &args[5];
    let kem = AliquotV6DualCat1Kem::new(params);
    let (pk, sk) = kem.keygen_with_seed(kg_seed);
    let (ct, ss) = kem.encaps_with_seed(&pk, enc_seed).unwrap();
    assert_eq!(kem.decaps_ct(&sk, &ct), ss);
    let mut bad = ct.clone();
    bad[0] ^= 0x01;
    let rej = kem.decaps_ct(&sk, &bad);
    assert_ne!(rej, ss);

    let mut bundle = Vec::with_capacity(12 + pk.len() + sk.len() + ct.len() + 64);
    push_len_prefixed(&mut bundle, &pk);
    push_len_prefixed(&mut bundle, &sk);
    push_len_prefixed(&mut bundle, &ct);
    bundle.extend_from_slice(&ss);
    bundle.extend_from_slice(&rej);
    fs::write(out_path, &bundle).expect("failed to write v7 dual cat1 bundle");
    println!(
        "{{\"name\":\"{}\",\"pk_bytes\":{},\"sk_bytes\":{},\"ct_bytes\":{},\"ss_len\":32}}",
        params.name,
        pk.len(),
        sk.len(),
        ct.len()
    );
}

fn run_v7_check(args: &[String]) {
    let params = resolve_v7_dual_profile(&args[2]);
    let raw = fs::read(&args[3]).expect("failed to read v7 dual cat1 bundle");
    let mut cur = 0usize;
    let sk = read_len_prefixed(&raw, &mut cur);
    let ct = read_len_prefixed(&raw, &mut cur);
    let exp_ss: [u8; 32] = raw[cur..cur + 32].try_into().unwrap();
    let exp_rej: [u8; 32] = raw[cur + 32..cur + 64].try_into().unwrap();
    let kem = AliquotV6DualCat1Kem::new(params);
    let ok_ss = kem.decaps_ct(sk, ct) == exp_ss;
    let mut bad = ct.to_vec();
    bad[0] ^= 0x01;
    let ok_rej = kem.decaps_ct(sk, &bad) == exp_rej;
    assert!(ok_ss && ok_rej, "v7 dual cat1 decaps check failed on {}", params.name);
    println!(
        "{{\"name\":\"{}\",\"decaps_ss_match\":{},\"decaps_rej_match\":{}}}",
        params.name, ok_ss, ok_rej
    );
}

fn fmt_stats_ms_json(st: &LatencyStatsMs) -> String {
    format!(
        "{{\"mean_ms\":{:.3},\"median_ms\":{:.3},\"p95_ms\":{:.3},\"stdev_ms\":{:.3}}}",
        st.mean_ms, st.median_ms, st.p95_ms, st.stdev_ms
    )
}

fn fmt_dudect_v6_json(r: &DudectResult) -> String {
    format!(
        "{{\"label\":\"{}\",\"total_measurements\":{},\"class0_mean_ns\":{:.2},\"class1_mean_ns\":{:.2},\"welch_t_cropped\":{:.4},\"welch_abs_t\":{:.4},\"welch_t_raw\":{:.4},\"passed_threshold_4_5\":{}}}",
        r.label,
        r.total_measurements,
        r.class0_mean_ns,
        r.class1_mean_ns,
        r.welch_t_cropped,
        r.welch_abs_t,
        r.welch_t_raw,
        r.passed_threshold_4_5
    )
}

fn run_v7_audit() {
    let trials = 10usize;
    let lowpk = bench_dual_cat1_kem(ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED, trials);
    let bal = bench_dual_cat1_kem(ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED, trials);

    // Tamper checks (20 cross-leg flips per profile)
    for params in [
        ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED,
        ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED,
    ] {
        let kem = AliquotV6DualCat1Kem::new(params);
        let (pk, sk) = kem.keygen_with_seed(b"v7-cat1-tamper-kg");
        let (ct, ss) = kem.encaps_with_seed(&pk, b"v7-cat1-tamper-en").unwrap();
        assert_eq!(kem.decaps_ct(&sk, &ct), ss);
        let lwr_len = params.lwr.ct_bytes();
        for j in 0..20usize {
            let mut bad = ct.clone();
            let pos = if j % 2 == 0 {
                (j * 97) % lwr_len
            } else {
                lwr_len + ((j * 131) % (bad.len() - lwr_len))
            };
            bad[pos] ^= 1u8 << (j % 7);
            assert_ne!(kem.decaps_ct(&sk, &bad), ss);
        }
    }

    // Exercise M173 PKE leg directly + GabidulinBitSlicedCt<173, 0x125> decode_ct microbenchmark
    let rank_pke = AliquotRankV5Kem::new(ALIQUOT_RANK_V7_BAL_LANE4);
    let seed_a = shake256_32(&[b"v7-nostd-rank-a"]);
    let seed_alice = shake256_32(&[b"v7-nostd-rank-alice"]);
    let pk_r = rank_pke.pke_keygen_ct(&seed_a, &seed_alice);
    let mu_r = shake256_32(&[b"v7-nostd-rank-mu"]);
    let coins_r = shake256_32(&[b"v7-nostd-rank-coins"]);
    let ct_r = rank_pke.pke_encrypt_ct(&pk_r, &mu_r, &coins_r);
    assert_eq!(rank_pke.pke_decrypt_ct(&seed_alice, &ct_r), mu_r);

    let gab173 = GabidulinBitSlicedCt::<173, 0x125>::new_canonical(168, 2);
    let bas173 = sample_dense_subspace_basis_ct(b"v7-nxx|", b"gab173", 173, 83);
    let mu0 = Gf2mField::<173, 0x125>::mask_elem([0x1234_5678_9ABC_DEF1, 0x0F1E_2D3C_4B5A_6978, 0x1A_AAAA]);
    let mu1 = Gf2mField::<173, 0x125>::mask_elem([0xFEDC_BA98_7654_3211, 0x7766_5544_3322_1100, 0x05_5555]);
    let mut rcv = gab173.encode_ct(&[mu0, mu1]);
    for (i, slot) in rcv.iter_mut().enumerate() {
        let e = bas173[i % 83];
        slot[0] ^= e[0];
        slot[1] ^= e[1];
        slot[2] ^= e[2];
    }
    assert_eq!(gab173.decode_ct(&rcv), vec![mu0, mu1]);
    let t_g = Instant::now();
    for _ in 0..20 {
        black_box(gab173.decode_ct(black_box(&rcv)));
    }
    let gab173_ms = (t_g.elapsed().as_nanos() as f64) / 20.0 / 1e6;

    // Dudect 5,000-measurement audits per hardened Cat-1 Dual profile
    let du_low = run_dudect_for_profile(ALIQUOT_V7_DUAL_CAT1_LOWPK_HARDENED, 5000);
    let du_bal = run_dudect_for_profile(ALIQUOT_V7_DUAL_CAT1_BALANCED_HARDENED, 5000);
    assert!(
        du_low.passed_threshold_4_5 && du_bal.passed_threshold_4_5,
        "Wave 2 h4_4_noise_xx_rs Dudect failed!"
    );
    let max_t = du_low.welch_abs_t.max(du_bal.welch_abs_t);

    println!(
        "{{\"lowpk_hardened\":{{\"name\":\"{}\",\"pk_bytes\":{},\"sk_bytes\":{},\"ct_bytes\":{},\"pk_plus_ct_bytes\":{},\"keygen\":{},\"encaps\":{},\"decaps_ct\":{},\"tamper_rejections\":\"20/20\"}},\"balanced_hardened\":{{\"name\":\"{}\",\"pk_bytes\":{},\"sk_bytes\":{},\"ct_bytes\":{},\"pk_plus_ct_bytes\":{},\"keygen\":{},\"encaps\":{},\"decaps_ct\":{},\"tamper_rejections\":\"20/20\"}},\"gabidulin_bitsliced_m173_n168_t83_decode_ct_ms\":{:.3},\"dudect\":{{\"threshold_abs_t\":4.5,\"max_observed_abs_t\":{:.4},\"all_passed\":true,\"targets\":[{},{}]}}}}",
        lowpk.params.name,
        lowpk.params.pk_bytes(),
        lowpk.params.sk_bytes(),
        lowpk.params.ct_bytes(),
        lowpk.params.pk_bytes() + lowpk.params.ct_bytes(),
        fmt_stats_ms_json(&lowpk.keygen),
        fmt_stats_ms_json(&lowpk.encaps),
        fmt_stats_ms_json(&lowpk.decaps),
        bal.params.name,
        bal.params.pk_bytes(),
        bal.params.sk_bytes(),
        bal.params.ct_bytes(),
        bal.params.pk_bytes() + bal.params.ct_bytes(),
        fmt_stats_ms_json(&bal.keygen),
        fmt_stats_ms_json(&bal.encaps),
        fmt_stats_ms_json(&bal.decaps),
        gab173_ms,
        max_t,
        fmt_dudect_v6_json(&du_low),
        fmt_dudect_v6_json(&du_bal)
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if let Some(flag) = args.get(1).map(String::as_str) {
        match flag {
            "--v7-dump" => {
                run_v7_dump(&args);
                return;
            }
            "--v7-check" => {
                run_v7_check(&args);
                return;
            }
            "--v7-audit" => {
                run_v7_audit();
                return;
            }
            _ => {}
        }
    }
    let parity_only = args.iter().any(|a| a == "--parity-only");
    let no_write = args.iter().any(|a| a == "--no-write");
    let t_wall = Instant::now();

    println!("==========================================================================================");
    println!("InkPool / Aliquot Phase 6 — H2.4 (Aliquot-v6-Dual-Cat1) & H4.4 (#![no_std] Noise_XX)");
    println!("==========================================================================================");

    let parity = verify_all_parity();
    if parity_only {
        println!(
            "\n[PARITY-ONLY] PASS ({}/{} cross-language vector checks [{}/{} Dual-Cat1 KEM + {}/1 MQ2-Turbo-2772B] + {}/{} Rust Noise_XX handshake integration tests = {}/{} total checks) in {:.2}s",
            parity.cross_language_vector_checks_passed,
            parity.cross_language_vector_checks_total,
            parity.dual_cat1_vectors_passed,
            parity.dual_cat1_vectors_total,
            usize::from(parity.mq2_turbo_2772b_ok),
            parity.rust_handshake_integration_tests_passed,
            parity.rust_handshake_integration_tests_total,
            parity.total_checks_passed,
            parity.total_checks,
            t_wall.elapsed().as_secs_f64()
        );
        return;
    }

    println!("\n[2] Safe-Rust CT Benchmarks — Aliquot-v6-Dual-Cat1 (LowPK & Balanced) + MQ2-Turbo-128:");
    let kem_low = bench_dual_cat1_kem(ALIQUOT_V6_DUAL_CAT1_LOWPK, 25);
    let kem_bal = bench_dual_cat1_kem(ALIQUOT_V6_DUAL_CAT1_BALANCED, 25);
    let sig_mq2 = bench_mq2_turbo(15);

    for kb in [&kem_low, &kem_bal] {
        println!(
            "  {:28} | PK={:5} B CT={:5} B Sum={:5} B | KG={:6.3} ms Enc={:6.3} ms Dec_CT={:6.3} ms (med={:6.3} ms, <7ms={})",
            kb.params.name,
            kb.params.pk_bytes(),
            kb.params.ct_bytes(),
            kb.params.pk_plus_ct_bytes(),
            kb.keygen.mean_ms,
            kb.encaps.mean_ms,
            kb.decaps.mean_ms,
            kb.decaps.median_ms,
            kb.decaps.mean_ms < 7.0
        );
    }
    println!(
        "  {:28} | PK=   53 B Sig= 2772 B           | KG={:6.3} ms Sign={:6.3} ms Verify={:6.3} ms",
        INKPOOL_V5_MQ2_TURBO_128.name(),
        sig_mq2.keygen.mean_ms,
        sig_mq2.sign.mean_ms,
        sig_mq2.verify.mean_ms
    );

    println!("\n[3] Live 3-Message Post-Oracle Noise_XX Handshake & SHAKE256-AEAD Transport Benchmarks:");
    let nxx_low = bench_noise_xx(NoiseXxProfile::LowPk, 10);
    let nxx_bal = bench_noise_xx(NoiseXxProfile::Balanced, 10);
    for nb in [&nxx_low, &nxx_bal] {
        println!(
            "  Noise_XX ({:8?}) | Wire: F1={:5} B + F2={:5} B + F3={:5} B = {:5} B | CPU: I={:6.2} ms, R={:6.2} ms, E2E={:6.2} ms | Tamper={}/{}",
            nb.profile,
            nb.f1_bytes,
            nb.f2_bytes,
            nb.f3_bytes,
            nb.total_bytes,
            nb.init_total.mean_ms,
            nb.resp_total.mean_ms,
            nb.end_to_end.mean_ms,
            nb.tampers_passed,
            nb.tampers_total
        );
    }

    let aead_4k = bench_transport_aead(4096, 1000);
    let aead_16k = bench_transport_aead(16384, 500);
    println!(
        "  SHAKE256-AEAD 4KiB  | Seal={:6.2} us ({:6.2} MiB/s) | Open={:6.2} us ({:6.2} MiB/s)",
        aead_4k.seal_us, aead_4k.seal_mib_s, aead_4k.open_us, aead_4k.open_mib_s
    );
    println!(
        "  SHAKE256-AEAD 16KiB | Seal={:6.2} us ({:6.2} MiB/s) | Open={:6.2} us ({:6.2} MiB/s)",
        aead_16k.seal_us, aead_16k.seal_mib_s, aead_16k.open_us, aead_16k.open_mib_s
    );

    // Core constant-time kernel microbenchmarks
    let (keccak4x_ns, gf151_inv_us, gab151_dec_ms) = {
        let mut st = [Lane4([1, 2, 3, 4]); 25];
        let mut tmp = [Lane4::ZERO; 25];
        for _ in 0..500 {
            keccak_f1600_x4_with_tmp(black_box(&mut st), &mut tmp);
        }
        let n_k = 10_000usize;
        let t0 = Instant::now();
        for _ in 0..n_k {
            keccak_f1600_x4_with_tmp(black_box(&mut st), &mut tmp);
        }
        let k4_ns = finite2(t0.elapsed().as_secs_f64() * 1e9 / n_k as f64);

        type F151 = Gf2mField<151, 0x9>;
        let mut x = [0x1234_5678_9ABC_DEF1u64, 0xFEDC_BA98_7654_3211, 0x0012_3455];
        for _ in 0..100 {
            x = F151::inv_ct(black_box(x));
        }
        let n_inv = 1500usize;
        let t0 = Instant::now();
        for _ in 0..n_inv {
            x = F151::inv_ct(black_box(x));
        }
        black_box(x);
        let inv_us = finite2(t0.elapsed().as_secs_f64() * 1e6 / n_inv as f64);

        let gab = GabidulinBitSlicedCt::<151, 0x9>::new_canonical(150, 2);
        let rcv = vec![[0x5555_5555_5555_5555, 0xAAAA_AAAA_AAAA_AAAA, 0x12_3456]; 150];
        for _ in 0..3 {
            black_box(gab.decode_ct(black_box(&rcv)));
        }
        let n_g = 20usize;
        let t0 = Instant::now();
        for _ in 0..n_g {
            black_box(gab.decode_ct(black_box(&rcv)));
        }
        let g_ms = finite3(t0.elapsed().as_secs_f64() * 1000.0 / n_g as f64);
        println!(
            "  Core Kernels        | Keccak-4x={:.1} ns | GF(2^151) inv_ct={:.2} us | Gabidulin-151 decode_ct={:.3} ms",
            k4_ns, inv_us, g_ms
        );
        (k4_ns, inv_us, g_ms)
    };

    println!("\n[4] 10,000-Measurement (2 x 5,000 = 5,000 Two-Class Pairs) Paired Dudect Welch's t-Test Audit:");
    let dud_low = run_dudect_for_profile(ALIQUOT_V6_DUAL_CAT1_LOWPK, 5_000);
    println!(
        "  {} | N={} | |t|={:.4} (raw={:.4}) | PASS={}",
        dud_low.label,
        dud_low.total_measurements,
        dud_low.welch_abs_t,
        dud_low.welch_t_raw,
        dud_low.passed_threshold_4_5
    );
    let dud_bal = run_dudect_for_profile(ALIQUOT_V6_DUAL_CAT1_BALANCED, 5_000);
    println!(
        "  {} | N={} | |t|={:.4} (raw={:.4}) | PASS={}",
        dud_bal.label,
        dud_bal.total_measurements,
        dud_bal.welch_abs_t,
        dud_bal.welch_t_raw,
        dud_bal.passed_threshold_4_5
    );

    let all_dudect_pass = dud_low.passed_threshold_4_5 && dud_bal.passed_threshold_4_5;
    let max_abs_t = dud_low.welch_abs_t.max(dud_bal.welch_abs_t);
    let total_dudect = dud_low.total_measurements + dud_bal.total_measurements;
    let total_dudect_pairs = dud_low.paired_trials + dud_bal.paired_trials;
    let wall_secs = finite2(t_wall.elapsed().as_secs_f64());

    // Dynamically inspect crate source/manifest gates and emitted release library `.s` assembly
    // (`APP-P6-BENCH-LITERAL-GATES` closure — zero hardcoded literal `true` for uncomputed checks!).
    let src_gates = audit_crate_source_gates();
    let asm_scan = scan_release_asm_div_idiv();
    let asm_scan_performed = asm_scan.lib_files_scanned > 0;
    println!(
        "\n[5] Crate Source & Library TU Release ASM Audit (benchmark harness TU excluded):\n  forbid_unsafe_code={} | no_std_lib_with_alloc={} | external_crates={} | lib_asm={} ({:?} lines) | lib_div_idiv={:?} | bin_harness_div_idiv={:?} | shake256={}",
        src_gates.forbid_unsafe_code,
        src_gates.no_std_lib_with_alloc,
        src_gates.external_crates_count,
        asm_scan.lib_asm_file_name,
        asm_scan.lib_asm_line_count,
        asm_scan.lib_div_idiv,
        asm_scan.bin_harness_div_idiv,
        asm_scan.combined_shake256_hex
    );

    // Build strict RFC-8259 finite JSON
    let mut j = String::with_capacity(16384);
    let _ = writeln!(j, "{{");
    let _ = writeln!(j, "  \"schema_version\": \"6.0.0\",");
    let _ = writeln!(
        j,
        "  \"suite\": \"InkPool / Aliquot Phase 6.1 — H2.4 Aliquot-v6-Dual-Cat1 & H4.4 #![no_std] Post-Oracle Noise_XX\","
    );
    let _ = writeln!(j, "  \"hard_gates\": {{");
    let _ = writeln!(j, "    \"forbid_unsafe_code\": {},", src_gates.forbid_unsafe_code);
    let _ = writeln!(j, "    \"no_std_lib_with_alloc\": {},", src_gates.no_std_lib_with_alloc);
    let _ = writeln!(j, "    \"external_crates_count\": {},", src_gates.external_crates_count);
    let _ = writeln!(
        j,
        "    \"algorithmic_design_scope\": \"unstructured Matrix-LWR (Z_q) + Rank-Metric Gabidulin (GF(2^m)); zero cyclotomic/structured ideal lattices, zero trapdoors, zero rejection-sampling aborts; honest-input DFR=0 (audited separately in Lean 4 and Phase 5/6 theory)\","
    );
    let _ = writeln!(
        j,
        "    \"peer_auth_before_flight3_enforced\": {},",
        parity.peer_auth_before_flight3_verified
    );
    let _ = writeln!(
        j,
        "    \"peer_auth_api_scope\": \"enforced_in_callback_api_read_message_2_authorize_and_write_message_3; caller_enforced_in_split_read_message_2_write_message_3; responder_read_message_3_is_open_peer\","
    );
    let _ = writeln!(
        j,
        "    \"failure_tombstoning_enforced\": {},",
        parity.failure_tombstoning_verified
    );
    let _ = writeln!(
        j,
        "    \"failure_tombstoning_scope\": \"in_flight_parse_auth_errors_tombstone_to_Failed; out_of_order_calls_return_InvalidState_before_state_mutation\","
    );
    let _ = writeln!(
        j,
        "    \"rank_sampler_mode\": \"total_panic_free_u2lu1_bad_event_2^-139.195\","
    );
    let _ = writeln!(
        j,
        "    \"rank_sampler_guards\": [\"total_panic_free_u2lu1\", \"diagnostic_subspace_contains_one\", \"diagnostic_bin_planes_full_rank\"],"
    );
    let _ = writeln!(
        j,
        "    \"asm_scan_scope\": \"h4_4_noise_xx_rs #![no_std] library TU only (target/release/deps/aliquot_noise_xx_rs-*.s); std benchmark harness binary TU excluded from crate div/idiv count\","
    );
    let _ = writeln!(
        j,
        "    \"asm_emit_command\": \"cargo rustc --release --lib -- --emit=asm -C llvm-args=-x86-asm-syntax=intel\","
    );
    let _ = writeln!(j, "    \"asm_scan_performed\": {},", asm_scan_performed);
    let _ = writeln!(j, "    \"lib_asm_files_scanned_count\": {},", asm_scan.lib_files_scanned);
    let _ = writeln!(j, "    \"lib_asm_file_name\": \"{}\",", asm_scan.lib_asm_file_name);
    match asm_scan.lib_asm_line_count {
        Some(lines) => {
            let _ = writeln!(j, "    \"lib_asm_line_count\": {},", lines);
        }
        None => {
            let _ = writeln!(j, "    \"lib_asm_line_count\": null,");
        }
    }
    let _ = writeln!(j, "    \"lib_asm_digest_shake256_32\": \"{}\",", asm_scan.combined_shake256_hex);
    match asm_scan.bin_harness_div_idiv {
        Some(cnt) => {
            let _ = writeln!(j, "    \"bench_harness_bin_div_idiv_count\": {},", cnt);
        }
        None => {
            let _ = writeln!(j, "    \"bench_harness_bin_div_idiv_count\": null,");
        }
    }
    match asm_scan.lib_div_idiv {
        Some(cnt) => {
            let _ = writeln!(j, "    \"release_asm_crate_div_idiv_count\": {}", cnt);
        }
        None => {
            let _ = writeln!(j, "    \"release_asm_crate_div_idiv_count\": null");
        }
    }
    let _ = writeln!(j, "  }},");
    let _ = writeln!(j, "  \"core_microbenchmarks\": {{");
    let _ = writeln!(j, "    \"keccak_f1600_4lanes_avx2_ns\": {},", keccak4x_ns);
    let _ = writeln!(j, "    \"gf2_151_inv_ct_us\": {},", gf151_inv_us);
    let _ = writeln!(
        j,
        "    \"gabidulin_bitsliced_m151_n150_t74_decode_ct_ms\": {}",
        gab151_dec_ms
    );
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"parity_verification\": {{");
    let _ = writeln!(
        j,
        "    \"cross_language_vector_checks\": {},",
        parity.cross_language_vector_checks_total
    );
    let _ = writeln!(
        j,
        "    \"cross_language_vector_checks_passed\": {},",
        parity.cross_language_vector_checks_passed
    );
    let _ = writeln!(
        j,
        "    \"cross_language_vector_breakdown\": \"3 Aliquot-v6-Dual-Cat1 KEM vectors + 1 Post-5.1 InkPool-v5-MQ2-Turbo-128 vector\","
    );
    let _ = writeln!(
        j,
        "    \"rust_handshake_integration_tests\": {},",
        parity.rust_handshake_integration_tests_total
    );
    let _ = writeln!(
        j,
        "    \"rust_handshake_integration_tests_passed\": {},",
        parity.rust_handshake_integration_tests_passed
    );
    let _ = writeln!(
        j,
        "    \"rust_handshake_integration_scope\": \"Same-implementation Rust Initiator<->Responder Noise_XX round-trip + tamper/peer-auth rejection across Toy/LowPK/Balanced (NOT cross-language parity)\","
    );
    let _ = writeln!(j, "    \"total_checks\": {},", parity.total_checks);
    let _ = writeln!(j, "    \"total_checks_passed\": {},", parity.total_checks_passed);
    let _ = writeln!(
        j,
        "    \"dual_cat1_vectors_passed\": {},",
        parity.dual_cat1_vectors_passed
    );
    let _ = writeln!(
        j,
        "    \"dual_cat1_vectors_total\": {},",
        parity.dual_cat1_vectors_total
    );
    let _ = writeln!(
        j,
        "    \"dual_cat1_profiles\": [\"Aliquot-v6-Dual-Cat1-Toy\", \"Aliquot-v6-Dual-Cat1-LowPK\", \"Aliquot-v6-Dual-Cat1-Balanced\"],"
    );
    let _ = writeln!(
        j,
        "    \"suite_id_isolation_verified\": {},",
        parity.suite_id_isolation_ok
    );
    let _ = writeln!(
        j,
        "    \"mq2_turbo_128_post51_2772b_bit_exact\": {},",
        parity.mq2_turbo_2772b_ok
    );
    let _ = writeln!(j, "    \"mq2_turbo_128_sig_shake256_32\": \"{}\",", MQ2_TURBO_SIG_SHAKE);
    let _ = writeln!(
        j,
        "    \"mq2_phase5_parity_json_2772b_crosschecked\": {},",
        parity.mq2_phase5_parity_json_crosschecked
    );
    let _ = writeln!(
        j,
        "    \"noise_xx_profiles_verified\": {},",
        parity.noise_xx_profiles_verified
    );
    let _ = writeln!(j, "    \"all_parity_passed\": {}", parity.all_parity_passed);
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"kem_benchmarks\": {{");
    for (idx, kb) in [&kem_low, &kem_bal].into_iter().enumerate() {
        let comma = if idx == 0 { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", kb.params.name);
        let _ = writeln!(j, "      \"pk_bytes\": {},", kb.params.pk_bytes());
        let _ = writeln!(j, "      \"sk_bytes\": {},", kb.params.sk_bytes());
        let _ = writeln!(j, "      \"ct_bytes\": {},", kb.params.ct_bytes());
        let _ = writeln!(j, "      \"pk_plus_ct_bytes\": {},", kb.params.pk_plus_ct_bytes());
        let _ = writeln!(j, "      \"keygen\": {},", fmt_stats(&kb.keygen));
        let _ = writeln!(j, "      \"encaps\": {},", fmt_stats(&kb.encaps));
        let _ = writeln!(j, "      \"decaps_ct\": {},", fmt_stats(&kb.decaps));
        let _ = writeln!(
            j,
            "      \"decaps_under_7ms_target\": {}",
            kb.decaps.mean_ms < 7.0
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"signature_benchmarks\": {{");
    let _ = writeln!(j, "    \"InkPool-v5-MQ2-Turbo-128\": {{");
    let _ = writeln!(j, "      \"pk_bytes\": {},", INKPOOL_V5_MQ2_TURBO_128.pk_bytes());
    let _ = writeln!(j, "      \"sk_bytes\": {},", INKPOOL_V5_MQ2_TURBO_128.sk_bytes());
    let _ = writeln!(j, "      \"sig_bytes\": {},", INKPOOL_V5_MQ2_TURBO_128.sig_bytes());
    let _ = writeln!(j, "      \"h_chk_bits\": 144,");
    let _ = writeln!(j, "      \"quicksilver_field\": \"GF(2^136)\",");
    let _ = writeln!(j, "      \"keygen\": {},", fmt_stats(&sig_mq2.keygen));
    let _ = writeln!(j, "      \"sign\": {},", fmt_stats(&sig_mq2.sign));
    let _ = writeln!(j, "      \"verify\": {}", fmt_stats(&sig_mq2.verify));
    let _ = writeln!(j, "    }}");
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"noise_xx_handshakes\": {{");
    for (idx, (key, nb)) in [("LowPK", &nxx_low), ("Balanced", &nxx_bal)]
        .into_iter()
        .enumerate()
    {
        let comma = if idx == 0 { "," } else { "" };
        let _ = writeln!(j, "    \"{}\": {{", key);
        let _ = writeln!(
            j,
            "      \"protocol_name\": \"{}\",",
            nb.profile.protocol_name()
        );
        let _ = writeln!(j, "      \"pattern\": \"Noise_XX (3 flights: -> e, <- e ee s es, -> s se)\",");
        let _ = writeln!(j, "      \"wire_bytes_empty_payload\": {{");
        let _ = writeln!(j, "        \"flight1_e_bytes\": {},", nb.f1_bytes);
        let _ = writeln!(j, "        \"flight2_e_ee_s_es_bytes\": {},", nb.f2_bytes);
        let _ = writeln!(j, "        \"flight3_s_se_bytes\": {},", nb.f3_bytes);
        let _ = writeln!(j, "        \"total_handshake_bytes\": {},", nb.total_bytes);
        let _ = writeln!(j, "        \"kem_wire_bytes\": {},", nb.kem_wire_bytes);
        let _ = writeln!(j, "        \"sig_wire_bytes\": {},", nb.sig_wire_bytes);
        let _ = writeln!(
            j,
            "        \"aead_tags_and_framing_bytes\": {}",
            nb.aead_and_framing_bytes
        );
        let _ = writeln!(j, "      }},");
        let _ = writeln!(j, "      \"latency\": {{");
        let _ = writeln!(j, "        \"flight1_initiator\": {},", fmt_stats(&nb.f1_init));
        let _ = writeln!(j, "        \"flight2_responder\": {},", fmt_stats(&nb.f2_resp));
        let _ = writeln!(j, "        \"flight3_initiator\": {},", fmt_stats(&nb.f3_init));
        let _ = writeln!(j, "        \"flight3_responder\": {},", fmt_stats(&nb.f3_resp));
        let _ = writeln!(j, "        \"initiator_total_cpu\": {},", fmt_stats(&nb.init_total));
        let _ = writeln!(j, "        \"responder_total_cpu\": {},", fmt_stats(&nb.resp_total));
        let _ = writeln!(j, "        \"end_to_end_cpu\": {}", fmt_stats(&nb.end_to_end));
        let _ = writeln!(j, "      }},");
        let _ = writeln!(
            j,
            "      \"transcript_hash_agreement\": {},",
            nb.transcript_hash_agreement
        );
        let _ = writeln!(
            j,
            "      \"mutual_static_identity_agreement\": {},",
            nb.mutual_static_identity_agreement
        );
        let _ = writeln!(
            j,
            "      \"bidirectional_transport_verified\": {},",
            nb.bidirectional_transport_verified
        );
        let _ = writeln!(
            j,
            "      \"active_mitm_and_tamper_tests\": \"{}/{}\"",
            nb.tampers_passed, nb.tampers_total
        );
        let _ = writeln!(j, "    }}{}", comma);
    }
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"transport_aead_throughput\": {{");
    let _ = writeln!(j, "    \"cipher\": \"SHAKE256-Encrypt-then-MAC-256bTag\",");
    let _ = writeln!(j, "    \"tag_bytes\": {},", AEAD_TAG_LEN);
    let _ = writeln!(
        j,
        "    \"msg_4096B\": {{ \"msg_bytes\": {}, \"seal_us\": {}, \"open_us\": {}, \"seal_mib_per_sec\": {}, \"open_mib_per_sec\": {} }},",
        aead_4k.msg_bytes, aead_4k.seal_us, aead_4k.open_us, aead_4k.seal_mib_s, aead_4k.open_mib_s
    );
    let _ = writeln!(
        j,
        "    \"msg_16384B\": {{ \"msg_bytes\": {}, \"seal_us\": {}, \"open_us\": {}, \"seal_mib_per_sec\": {}, \"open_mib_per_sec\": {} }}",
        aead_16k.msg_bytes, aead_16k.seal_us, aead_16k.open_us, aead_16k.seal_mib_s, aead_16k.open_mib_s
    );
    let _ = writeln!(j, "  }},");

    let _ = writeln!(j, "  \"dudect_constant_time_audit\": {{");
    let _ = writeln!(j, "    \"total_paired_measurements\": {},", total_dudect);
    let _ = writeln!(j, "    \"total_two_class_pairs\": {},", total_dudect_pairs);
    let _ = writeln!(
        j,
        "    \"measurement_accounting_note\": \"10,000 timed executions arranged as 5,000 two-class pairs (2,500 pairs = 5,000 executions per Cat-1 profile)\","
    );
    let _ = writeln!(j, "    \"threshold_abs_t\": 4.5,");
    let _ = writeln!(j, "    \"max_observed_abs_t\": {},", finite4(max_abs_t));
    let _ = writeln!(j, "    \"all_passed\": {},", all_dudect_pass);
    let _ = writeln!(j, "    \"targets\": [");
    for (idx, d) in [&dud_low, &dud_bal].into_iter().enumerate() {
        let comma = if idx == 0 { "," } else { "" };
        let _ = writeln!(
            j,
            "      {{ \"label\": \"{}\", \"total_measurements\": {}, \"paired_trials\": {}, \"class0_mean_ns\": {}, \"class1_mean_ns\": {}, \"welch_t_cropped\": {}, \"welch_abs_t\": {}, \"welch_t_raw\": {}, \"passed_threshold_4_5\": {} }}{}",
            d.label,
            d.total_measurements,
            d.paired_trials,
            finite2(d.class0_mean_ns),
            finite2(d.class1_mean_ns),
            d.welch_t_cropped,
            d.welch_abs_t,
            d.welch_t_raw,
            d.passed_threshold_4_5,
            comma
        );
    }
    let _ = writeln!(j, "    ]");
    let _ = writeln!(j, "  }},");
    let _ = writeln!(j, "  \"total_wall_seconds\": {}", wall_secs);
    let _ = writeln!(j, "}}");

    let out_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../results/phase6_h4_4_noise_xx_benchmarks.json");

    if no_write {
        println!(
            "\n[NO-WRITE] Completed full suite in {:.2}s (skipped overwriting {}) | Dudect: {} trials, max |t| = {:.4}, all_passed = {}",
            wall_secs,
            out_path.display(),
            total_dudect,
            max_abs_t,
            all_dudect_pass
        );
    } else {
        fs::write(&out_path, &j)
            .expect("Failed to write results/phase6_h4_4_noise_xx_benchmarks.json");
        println!(
            "\n[DONE] Wrote {} in {:.2}s | Dudect: {} trials, max |t| = {:.4}, all_passed = {}",
            out_path.display(),
            wall_secs,
            total_dudect,
            max_abs_t,
            all_dudect_pass
        );
    }
    assert!(all_dudect_pass, "Dudect |t| < 4.5 threshold failed!");
}
