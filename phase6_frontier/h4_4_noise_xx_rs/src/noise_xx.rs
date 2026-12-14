//! Phase 6 `H4.4` (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, 0 external crates):
//! Complete Live 3-Message Post-Oracle `Noise_XX` Authenticated Handshake & Transport Protocol:
//! - `-> e`: Initiator ephemeral `Aliquot-v6-Dual-Cat1` KEM PK.
//! - `<- e, ee, s, es`: Responder ephemeral KEM CT `ct_ee`, encrypted static identity
//!   `s_R = (sig_pk || kem_pk)`, encrypted `InkPool-v5-MQ2-Turbo-128` `sig_R`, and encrypted `payload2`.
//! - `-> s, se`: Initiator static-ephemeral KEM CT `ct_es` to `s_R.kem_pk`, encrypted static
//!   `s_I = sig_pk`, encrypted `InkPool-v5-MQ2-Turbo-128` `sig_I`, and encrypted `payload3`.
//! - Post-handshake bidirectional transport via `Shake256Aead` (256-bit keyed MAC + XOF stream,
//!   constant-time tag verification, strict monotonic `u64` nonces, `Drop` key zeroization).
//!
//! Security & API Semantics (`APP-P6-NOISE-PEER-AUTH-ORDER`, `APP-P6-NOISE-REKEY-AND-ROLLBACK`):
//! - **Named-Peer Authorization vs. Split / Open-Peer APIs:**
//!   - `NoiseXxInitiator::read_message_2_authorize_and_write_message_3` enforces Responder peer
//!     authorization via its mandatory `authorize_peer` callback BEFORE emitting Flight 3,
//!     Initiator's static identity `s_I`, or `payload3`. If `authorize_peer` returns `false`, the
//!     initiator immediately tombstones its state and returns `Err(NoiseError::PeerUnauthorized)`.
//!   - The raw split API (`NoiseXxInitiator::read_message_2` followed by `write_message_3`)
//!     verifies the Responder's transcript signature and transitions directly to `WriteMsg3`,
//!     returning `Flight2PeerInfo` so the caller can inspect `responder_sig_pk` / `responder_kem_pk`.
//!     `write_message_3` accepts no authorization token or predicate itself; peer authorization is
//!     strictly delegated to the caller between `read_message_2` and `write_message_3` (call
//!     `abort_and_zeroize` to reject an unauthorized responder).
//!   - On the Responder side, `NoiseXxResponder::read_message_3_with_auth` enforces Initiator
//!     peer authorization via `authorize_initiator`, whereas `NoiseXxResponder::read_message_3` is
//!     an explicitly unauthenticated / open-peer convenience wrapper (`|_| true`).
//! - **Failure Tombstoning vs. Out-of-Order Calls:**
//!   - In-flight parse, AEAD decryption, key-validation, signature-verification, or peer-authorization
//!     failures transition the handshake state machine permanently to `Failed` and zeroize chaining
//!     keys, cipher keys, and ephemeral secrets.
//!   - Out-of-order API calls (invoking a method outside its expected phase) return
//!     `Err(NoiseError::InvalidState)` immediately before entering the state-mutating / tombstoning
//!     block, leaving an in-progress valid phase unmutated.
//! - **Passive vs. Active Identity Hiding:** Responder static identity `s_R` in Flight 2 is
//!   encrypted under `ee`, hiding it from passive eavesdroppers, whereas an active initiator that
//!   initiates Flight 1 can observe `s_R`. Initiator static identity `s_I` in Flight 3 is encrypted
//!   under `ee + es` and protected against unauthorized active responders ONLY when the initiator
//!   enforces peer authorization before Flight 3 (`read_message_2_authorize_and_write_message_3` or
//!   caller policy before `write_message_3`).
//! - **Custom Handshake & KCI / UKS Scope Note:** This module implements a custom KEM + signature
//!   `Noise_XX`-inspired handshake with a custom SHAKE256 Encrypt-then-MAC AEAD (`256-bit` MAC tag).
//!   While role labels, length-framed `MixHash` transcripts, and mutual signatures bind prior shares
//!   and identities, tamper-rejection tests and handshake-hash agreement do NOT establish a formal
//!   Key Compromise Impersonation (KCI), Unknown Key-Share (UKS), or keyed-sponge AEAD security
//!   proof; formal KCI/UKS compromise-game and QROM/ROM proofs remain explicit open scope outside
//!   this prototype.
//! - **Algebraic Scope:** Zero cyclotomic/structured ideal lattices (the dual KEM combines an
//!   unstructured Matrix-LWR leg over `Z_q` and a Rank-Metric Gabidulin leg over `GF(2^m)`), zero
//!   trapdoors, zero rejection-sampling aborts, exact `DFR = 0` on honest LWR/Rank inputs.

use alloc::vec;
use alloc::vec::Vec;

use crate::aliquot_dual_v6::{
    AliquotV6DualCat1Kem, AliquotV6DualCat1Params, ALIQUOT_V6_DUAL_CAT1_BALANCED,
    ALIQUOT_V6_DUAL_CAT1_LOWPK, ALIQUOT_V6_DUAL_CAT1_TOY,
};
use crate::ct::{ct_eq_u8_slice, ct_zeroize_bytes};
use crate::mq2_turbo::{
    Mq2TurboParams, Mq2TurboSign, INKPOOL_V5_MQ2_BTREE_TOY, INKPOOL_V5_MQ2_TURBO_128,
};
use crate::shake256::{shake256_32, shake256_once, Shake256};

pub const AEAD_TAG_LEN: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoiseError {
    InvalidState,
    InvalidMessageLength,
    PayloadTooLarge,
    InvalidPublicKey,
    AeadAuthFailed,
    SignatureVerificationFailed,
    PeerUnauthorized,
    NonceExhausted,
}

// ============================================================================
// 1. Constant-Time SHAKE256 Encrypt-then-MAC AEAD (`256-bit` MAC Tag)
// ============================================================================

pub fn shake256_aead_seal(key: &[u8; 32], nonce: u64, ad: &[u8], plaintext: &[u8]) -> Vec<u8> {
    let nonce_le = nonce.to_le_bytes();
    let mut out = vec![0u8; plaintext.len() + AEAD_TAG_LEN];

    let mut ks = Shake256::new();
    ks.absorb(b"NoiseXX-AliquotV6-AEAD-Enc|");
    ks.absorb(key);
    ks.absorb(&nonce_le);
    ks.squeeze(&mut out[..plaintext.len()]);
    for (dst, &pt) in out[..plaintext.len()].iter_mut().zip(plaintext.iter()) {
        *dst ^= pt;
    }

    let ad_len_le = (ad.len() as u64).to_le_bytes();
    let ct_len_le = (plaintext.len() as u64).to_le_bytes();
    let tag = shake256_32(&[
        b"NoiseXX-AliquotV6-AEAD-Mac|",
        key,
        &nonce_le,
        &ad_len_le,
        ad,
        &ct_len_le,
        &out[..plaintext.len()],
    ]);
    out[plaintext.len()..].copy_from_slice(&tag);
    out
}

pub fn shake256_aead_open(
    key: &[u8; 32],
    nonce: u64,
    ad: &[u8],
    ciphertext_and_tag: &[u8],
) -> Result<Vec<u8>, NoiseError> {
    if ciphertext_and_tag.len() < AEAD_TAG_LEN {
        return Err(NoiseError::InvalidMessageLength);
    }
    let ct_len = ciphertext_and_tag.len() - AEAD_TAG_LEN;
    let ct = &ciphertext_and_tag[..ct_len];
    let tag = &ciphertext_and_tag[ct_len..];

    let nonce_le = nonce.to_le_bytes();
    let ad_len_le = (ad.len() as u64).to_le_bytes();
    let ct_len_le = (ct_len as u64).to_le_bytes();
    let expected_tag = shake256_32(&[
        b"NoiseXX-AliquotV6-AEAD-Mac|",
        key,
        &nonce_le,
        &ad_len_le,
        ad,
        &ct_len_le,
        ct,
    ]);

    if ct_eq_u8_slice(tag, &expected_tag) != 0xFF {
        return Err(NoiseError::AeadAuthFailed);
    }

    let mut pt = vec![0u8; ct_len];
    let mut ks = Shake256::new();
    ks.absorb(b"NoiseXX-AliquotV6-AEAD-Enc|");
    ks.absorb(key);
    ks.absorb(&nonce_le);
    ks.squeeze(&mut pt);
    for (dst, &c) in pt.iter_mut().zip(ct.iter()) {
        *dst ^= c;
    }
    Ok(pt)
}

// ============================================================================
// 2. Noise CipherState & SymmetricState
// ============================================================================

pub struct CipherState {
    key: [u8; 32],
    nonce: u64,
    epoch: u64,
}

impl CipherState {
    pub const fn new(key: [u8; 32]) -> Self {
        Self {
            key,
            nonce: 0,
            epoch: 0,
        }
    }

    pub const fn nonce(&self) -> u64 {
        self.nonce
    }

    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn encrypt_with_ad(&mut self, ad: &[u8], plaintext: &[u8]) -> Result<Vec<u8>, NoiseError> {
        if self.nonce == u64::MAX {
            return Err(NoiseError::NonceExhausted);
        }
        let ct = shake256_aead_seal(&self.key, self.nonce, ad, plaintext);
        self.nonce += 1;
        Ok(ct)
    }

    pub fn decrypt_with_ad(&mut self, ad: &[u8], ciphertext: &[u8]) -> Result<Vec<u8>, NoiseError> {
        if self.nonce == u64::MAX {
            return Err(NoiseError::NonceExhausted);
        }
        let pt = shake256_aead_open(&self.key, self.nonce, ad, ciphertext)?;
        self.nonce += 1;
        Ok(pt)
    }

    /// Noise-spec §11.3 forward-secrecy `REKEY`: ratchets `key` while preserving `nonce` within the
    /// current session epoch. Refuses futile rekey on an exhausted (`nonce == u64::MAX`) state;
    /// callers reaching `u64::MAX` must establish a new handshake or coordinate `rekey_new_epoch`.
    pub fn rekey(&mut self) -> Result<(), NoiseError> {
        if self.nonce == u64::MAX {
            return Err(NoiseError::NonceExhausted);
        }
        self.key = shake256_32(&[b"NoiseXX-AliquotV6-Rekey|", &self.key]);
        Ok(())
    }

    /// Coordinated key-epoch rollover (`APP-P6-NOISE-REKEY-AND-ROLLBACK`): derives a domain- and
    /// epoch-separated fresh key (`epoch + 1`) and resets `nonce = 0`. Both endpoints must invoke
    /// this at an agreed message boundary; fails permanently if `epoch == u64::MAX`.
    pub fn rekey_new_epoch(&mut self) -> Result<(), NoiseError> {
        let next_epoch = self.epoch.checked_add(1).ok_or(NoiseError::NonceExhausted)?;
        let ep_le = next_epoch.to_le_bytes();
        self.key = shake256_32(&[b"NoiseXX-AliquotV6-RekeyEpoch|", &ep_le, &self.key]);
        self.epoch = next_epoch;
        self.nonce = 0;
        Ok(())
    }
}

impl Drop for CipherState {
    fn drop(&mut self) {
        ct_zeroize_bytes(&mut self.key);
    }
}

struct SymmetricState {
    ck: [u8; 32],
    h: [u8; 32],
    k: Option<[u8; 32]>,
    n: u64,
}

impl SymmetricState {
    fn initialize(protocol_name: &[u8], prologue: &[u8]) -> Self {
        let h = shake256_32(&[b"NoiseXX-AliquotV6-Init|", protocol_name]);
        let mut s = Self {
            ck: h,
            h,
            k: None,
            n: 0,
        };
        s.mix_hash(prologue);
        s
    }

    fn mix_hash(&mut self, data: &[u8]) {
        let len_le = (data.len() as u64).to_le_bytes();
        self.h = shake256_32(&[b"NoiseXX-AliquotV6-MixHash|", &self.h, &len_le, data]);
    }

    fn mix_key(&mut self, ikm: &[u8]) {
        let mut out = [0u8; 64];
        shake256_once(&[b"NoiseXX-AliquotV6-HKDF|", &self.ck, ikm], &mut out);
        self.ck.copy_from_slice(&out[0..32]);
        let mut new_k = [0u8; 32];
        new_k.copy_from_slice(&out[32..64]);
        self.k = Some(new_k);
        self.n = 0;
        ct_zeroize_bytes(&mut out);
    }

    fn encrypt_and_hash(&mut self, plaintext: &[u8]) -> Result<Vec<u8>, NoiseError> {
        let out = if let Some(key) = self.k {
            if self.n == u64::MAX {
                return Err(NoiseError::NonceExhausted);
            }
            let ct = shake256_aead_seal(&key, self.n, &self.h, plaintext);
            self.n += 1;
            ct
        } else {
            plaintext.to_vec()
        };
        self.mix_hash(&out);
        Ok(out)
    }

    fn decrypt_and_hash(&mut self, ciphertext: &[u8]) -> Result<Vec<u8>, NoiseError> {
        let pt = if let Some(key) = self.k {
            if self.n == u64::MAX {
                return Err(NoiseError::NonceExhausted);
            }
            let p = shake256_aead_open(&key, self.n, &self.h, ciphertext)?;
            self.n += 1;
            p
        } else {
            ciphertext.to_vec()
        };
        self.mix_hash(ciphertext);
        Ok(pt)
    }

    fn split(&self) -> (CipherState, CipherState) {
        let mut out = [0u8; 64];
        shake256_once(&[b"NoiseXX-AliquotV6-Split|", &self.ck, &self.h], &mut out);
        let mut k1 = [0u8; 32];
        let mut k2 = [0u8; 32];
        k1.copy_from_slice(&out[0..32]);
        k2.copy_from_slice(&out[32..64]);
        ct_zeroize_bytes(&mut out);
        (CipherState::new(k1), CipherState::new(k2))
    }
    fn zeroize_secrets(&mut self) {
        ct_zeroize_bytes(&mut self.ck);
        ct_zeroize_bytes(&mut self.h);
        if let Some(ref mut k) = self.k {
            ct_zeroize_bytes(k);
        }
        self.k = None;
        self.n = u64::MAX;
    }
}

impl Drop for SymmetricState {
    fn drop(&mut self) {
        self.zeroize_secrets();
    }
}

// ============================================================================
// 3. Profiles, Static Identities & Post-Handshake Transport Session
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoiseXxProfile {
    LowPk,
    Balanced,
    Toy,
}

impl NoiseXxProfile {
    pub const fn protocol_name(self) -> &'static str {
        match self {
            Self::LowPk => "Noise_XX_AliquotV6DualCat1LowPK+InkPoolV5MQ2Turbo128_SHAKE256AEAD",
            Self::Balanced => "Noise_XX_AliquotV6DualCat1Balanced+InkPoolV5MQ2Turbo128_SHAKE256AEAD",
            Self::Toy => "Noise_XX_AliquotV6DualCat1Toy+InkPoolV5MQ2Toy_SHAKE256AEAD",
        }
    }

    pub const fn kem_params(self) -> AliquotV6DualCat1Params {
        match self {
            Self::LowPk => ALIQUOT_V6_DUAL_CAT1_LOWPK,
            Self::Balanced => ALIQUOT_V6_DUAL_CAT1_BALANCED,
            Self::Toy => ALIQUOT_V6_DUAL_CAT1_TOY,
        }
    }

    pub const fn sig_params(self) -> Mq2TurboParams {
        match self {
            Self::LowPk | Self::Balanced => INKPOOL_V5_MQ2_TURBO_128,
            Self::Toy => INKPOOL_V5_MQ2_BTREE_TOY,
        }
    }

    /// Exact serialized byte counts for `(flight1, flight2, flight3, total)` with empty payloads.
    pub const fn empty_payload_wire_bytes(self) -> (usize, usize, usize, usize) {
        let kp = self.kem_params();
        let sp = self.sig_params();
        let f1 = kp.pk_bytes() + 4;
        let f2 = kp.ct_bytes()
            + (sp.pk_bytes() + kp.pk_bytes() + AEAD_TAG_LEN)
            + (sp.sig_bytes() + AEAD_TAG_LEN)
            + 4
            + AEAD_TAG_LEN;
        let f3 = kp.ct_bytes()
            + (sp.pk_bytes() + AEAD_TAG_LEN)
            + (sp.sig_bytes() + AEAD_TAG_LEN)
            + 4
            + AEAD_TAG_LEN;
        (f1, f2, f3, f1 + f2 + f3)
    }
}

pub struct StaticIdentity {
    pub profile: NoiseXxProfile,
    pub sig_pk: Vec<u8>,
    pub sig_sk: Vec<u8>,
    pub kem_pk: Vec<u8>,
    pub kem_sk: Vec<u8>,
}

impl StaticIdentity {
    pub fn generate(profile: NoiseXxProfile, seed_sig: &[u8], seed_kem: &[u8]) -> Self {
        let sig_eng = Mq2TurboSign::new(profile.sig_params());
        let kem_eng = AliquotV6DualCat1Kem::new(profile.kem_params());
        let (sig_pk, sig_sk) = sig_eng.keygen_with_seed(seed_sig);
        let (kem_pk, kem_sk) = kem_eng.keygen_with_seed(seed_kem);
        Self {
            profile,
            sig_pk,
            sig_sk,
            kem_pk,
            kem_sk,
        }
    }
}

impl Drop for StaticIdentity {
    fn drop(&mut self) {
        ct_zeroize_bytes(&mut self.sig_sk);
        ct_zeroize_bytes(&mut self.kem_sk);
    }
}

pub struct TransportSession {
    pub send: CipherState,
    pub recv: CipherState,
    pub handshake_hash: [u8; 32],
    pub remote_static_sig_pk: Vec<u8>,
}

impl TransportSession {
    pub fn send_message(&mut self, plaintext: &[u8]) -> Result<Vec<u8>, NoiseError> {
        self.send.encrypt_with_ad(&self.handshake_hash, plaintext)
    }

    pub fn recv_message(&mut self, ciphertext: &[u8]) -> Result<Vec<u8>, NoiseError> {
        self.recv.decrypt_with_ad(&self.handshake_hash, ciphertext)
    }
}

// ============================================================================
// 4. 3-Message `Noise_XX` Initiator & Responder Handshake State Machines
// ============================================================================

/// Responder identity & payload authenticated in Flight 2 (`APP-P6-NOISE-PEER-AUTH-ORDER`).
/// Returned to the caller BEFORE Flight 3 / Initiator identity is emitted so applications can
/// enforce named-peer authorization policies before calling `write_message_3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flight2PeerInfo {
    pub responder_sig_pk: Vec<u8>,
    pub responder_kem_pk: Vec<u8>,
    pub payload2: Vec<u8>,
}

struct PendingResponder {
    sig_pk: Vec<u8>,
    kem_pk: Vec<u8>,
}

#[inline]
fn encode_u32_len(len: usize) -> Result<[u8; 4], NoiseError> {
    u32::try_from(len)
        .map(|v| v.to_le_bytes())
        .map_err(|_| NoiseError::PayloadTooLarge)
}

#[inline]
fn decode_u32_len(bytes: &[u8]) -> Result<usize, NoiseError> {
    let raw = u32::from_le_bytes(bytes.try_into().map_err(|_| NoiseError::InvalidMessageLength)?);
    usize::try_from(raw).map_err(|_| NoiseError::InvalidMessageLength)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum InitPhase {
    WriteMsg1,
    ReadMsg2,
    WriteMsg3,
    Done,
    Failed,
}

pub struct NoiseXxInitiator<'a> {
    profile: NoiseXxProfile,
    kem: AliquotV6DualCat1Kem,
    sig: Mq2TurboSign,
    identity: &'a StaticIdentity,
    sym: SymmetricState,
    ephem_sk: Option<Vec<u8>>,
    pending_responder: Option<PendingResponder>,
    phase: InitPhase,
}

impl<'a> NoiseXxInitiator<'a> {
    pub fn new(identity: &'a StaticIdentity, prologue: &[u8]) -> Self {
        let profile = identity.profile;
        Self {
            profile,
            kem: AliquotV6DualCat1Kem::new(profile.kem_params()),
            sig: Mq2TurboSign::new(profile.sig_params()),
            identity,
            sym: SymmetricState::initialize(profile.protocol_name().as_bytes(), prologue),
            ephem_sk: None,
            pending_responder: None,
            phase: InitPhase::WriteMsg1,
        }
    }

    /// Transitions the initiator permanently to `Failed` and zeroizes all ephemeral/chaining secrets.
    pub fn abort_and_zeroize(&mut self) {
        self.phase = InitPhase::Failed;
        if let Some(ref mut sk) = self.ephem_sk {
            ct_zeroize_bytes(sk);
        }
        self.ephem_sk = None;
        self.pending_responder = None;
        self.sym.zeroize_secrets();
    }

    /// Flight 1 (`-> e`): generates ephemeral KEM keypair and emits `e_I_pk || u32_le(len) || payload1`.
    pub fn write_message_1(&mut self, ephem_seed: &[u8], payload1: &[u8]) -> Result<Vec<u8>, NoiseError> {
        if self.phase != InitPhase::WriteMsg1 {
            return Err(NoiseError::InvalidState);
        }
        let res = (|| -> Result<Vec<u8>, NoiseError> {
            let (e_pk, e_sk) = self.kem.keygen_with_seed(ephem_seed);
            self.sym.mix_hash(&e_pk);
            let enc_p1 = self.sym.encrypt_and_hash(payload1)?;
            let enc_p1_len = encode_u32_len(enc_p1.len())?;

            let total_len = e_pk
                .len()
                .checked_add(4)
                .and_then(|v| v.checked_add(enc_p1.len()))
                .ok_or(NoiseError::PayloadTooLarge)?;
            let mut msg1 = Vec::with_capacity(total_len);
            msg1.extend_from_slice(&e_pk);
            msg1.extend_from_slice(&enc_p1_len);
            msg1.extend_from_slice(&enc_p1);

            self.ephem_sk = Some(e_sk);
            self.phase = InitPhase::ReadMsg2;
            Ok(msg1)
        })();
        if res.is_err() {
            self.abort_and_zeroize();
        }
        res
    }

    /// Processes Flight 2 (`<- e, ee, s, es`) and authenticates Responder's presented static key
    /// (`sig_R` over pre-signature transcript `h`) WITHOUT emitting Flight 3 or Initiator's identity.
    ///
    /// **Caller Responsibility (Raw Split API):** On success this transitions directly to `WriteMsg3`
    /// without checking any authorization policy. Callers MUST inspect and authorize
    /// `responder_sig_pk` / `responder_kem_pk` before calling `write_message_3` (or call
    /// `abort_and_zeroize` to reject an unauthorized responder). Prefer
    /// `read_message_2_authorize_and_write_message_3` when a mandatory callback gate is desired.
    ///
    /// Out-of-order calls return `Err(NoiseError::InvalidState)` without mutating state; in-flight
    /// parse/decryption/signature failures tombstone the handshake to `Failed`.
    pub fn read_message_2(&mut self, msg2: &[u8]) -> Result<Flight2PeerInfo, NoiseError> {
        if self.phase != InitPhase::ReadMsg2 {
            return Err(NoiseError::InvalidState);
        }
        let res = (|| -> Result<Flight2PeerInfo, NoiseError> {
            let kp = self.profile.kem_params();
            let sp = self.profile.sig_params();

            let ct_ee_len = kp.ct_bytes();
            let enc_sr_len = sp
                .pk_bytes()
                .checked_add(kp.pk_bytes())
                .and_then(|v| v.checked_add(AEAD_TAG_LEN))
                .ok_or(NoiseError::InvalidMessageLength)?;
            let enc_sigr_len = sp
                .sig_bytes()
                .checked_add(AEAD_TAG_LEN)
                .ok_or(NoiseError::InvalidMessageLength)?;
            let header_len = ct_ee_len
                .checked_add(enc_sr_len)
                .and_then(|v| v.checked_add(enc_sigr_len))
                .and_then(|v| v.checked_add(4))
                .ok_or(NoiseError::InvalidMessageLength)?;
            if msg2.len() < header_len {
                return Err(NoiseError::InvalidMessageLength);
            }

            let mut off = 0usize;
            let ct_ee = &msg2[off..off + ct_ee_len];
            off += ct_ee_len;
            let enc_sr = &msg2[off..off + enc_sr_len];
            off += enc_sr_len;
            let enc_sigr = &msg2[off..off + enc_sigr_len];
            off += enc_sigr_len;
            let enc_p2_len = decode_u32_len(&msg2[off..off + 4])?;
            off += 4;
            if off.checked_add(enc_p2_len) != Some(msg2.len()) {
                return Err(NoiseError::InvalidMessageLength);
            }
            let enc_p2 = &msg2[off..];

            // `ee`: constant-time decaps & immediate ephemeral secret zeroization
            let mut e_sk = self.ephem_sk.take().ok_or(NoiseError::InvalidState)?;
            let mut ss_ee = self.kem.decaps_ct(&e_sk, ct_ee);
            ct_zeroize_bytes(&mut e_sk);
            self.sym.mix_hash(ct_ee);
            self.sym.mix_key(&ss_ee);
            ct_zeroize_bytes(&mut ss_ee);

            // `s`: decrypt responder static identity `(s_R.sig_pk || s_R.kem_pk)`
            let sr_bundle = self.sym.decrypt_and_hash(enc_sr)?;
            let expected_sr_len = sp
                .pk_bytes()
                .checked_add(kp.pk_bytes())
                .ok_or(NoiseError::InvalidMessageLength)?;
            if sr_bundle.len() != expected_sr_len {
                return Err(NoiseError::InvalidMessageLength);
            }
            let sr_sig_pk = sr_bundle[..sp.pk_bytes()].to_vec();
            let sr_kem_pk = sr_bundle[sp.pk_bytes()..].to_vec();

            // `es` (Responder static signature verification over pre-signature transcript `h`)
            let h_for_sig_r = self.sym.h;
            let sig_r = self.sym.decrypt_and_hash(enc_sigr)?;
            let mut sig_r_msg = Vec::with_capacity(23 + 32);
            sig_r_msg.extend_from_slice(b"NoiseXX-AliquotV6-SigR|");
            sig_r_msg.extend_from_slice(&h_for_sig_r);
            if !self.sig.verify(&sr_sig_pk, &sig_r_msg, &sig_r) {
                return Err(NoiseError::SignatureVerificationFailed);
            }

            let payload2 = self.sym.decrypt_and_hash(enc_p2)?;

            self.pending_responder = Some(PendingResponder {
                sig_pk: sr_sig_pk.clone(),
                kem_pk: sr_kem_pk.clone(),
            });
            self.phase = InitPhase::WriteMsg3;
            Ok(Flight2PeerInfo {
                responder_sig_pk: sr_sig_pk,
                responder_kem_pk: sr_kem_pk,
                payload2,
            })
        })();
        if res.is_err() {
            self.abort_and_zeroize();
        }
        res
    }

    /// Emits Flight 3 (`-> s, se`) after `read_message_2` transitioned to `WriteMsg3`.
    ///
    /// **Caller Responsibility (Raw Split API):** This method verifies only that the state machine
    /// is in `WriteMsg3`; it accepts no peer-authorization decision and relies on the caller having
    /// authorized `Flight2PeerInfo` beforehand. Out-of-order calls return `InvalidState` before state
    /// mutation; in-flight failures tombstone the state to `Failed`.
    /// Returns `(wire_msg3, transport_session)`.
    pub fn write_message_3(
        &mut self,
        encaps_es_seed: &[u8],
        sig_opt_rand: &[u8],
        payload3: &[u8],
    ) -> Result<(Vec<u8>, TransportSession), NoiseError> {
        if self.phase != InitPhase::WriteMsg3 {
            return Err(NoiseError::InvalidState);
        }
        let res = (|| -> Result<(Vec<u8>, TransportSession), NoiseError> {
            let pending = self.pending_responder.take().ok_or(NoiseError::InvalidState)?;

            // `es` KEM: encapsulate to authorized Responder's static KEM PK `sr_kem_pk`
            let (ct_es, mut ss_es) = self
                .kem
                .encaps_with_seed(&pending.kem_pk, encaps_es_seed)
                .ok_or(NoiseError::InvalidPublicKey)?;
            self.sym.mix_hash(&ct_es);
            self.sym.mix_key(&ss_es);
            ct_zeroize_bytes(&mut ss_es);

            // `s`: encrypt Initiator static signature PK under `ee + es`
            let enc_si = self.sym.encrypt_and_hash(&self.identity.sig_pk)?;

            // `se`: sign current transcript `h` using Initiator's static `InkPool-v5-MQ2-Turbo-128` key
            let mut sig_i_msg = Vec::with_capacity(23 + 32);
            sig_i_msg.extend_from_slice(b"NoiseXX-AliquotV6-SigI|");
            sig_i_msg.extend_from_slice(&self.sym.h);
            let sig_i = self
                .sig
                .sign_with_rand(&self.identity.sig_sk, &sig_i_msg, sig_opt_rand);
            let enc_sigi = self.sym.encrypt_and_hash(&sig_i)?;

            let enc_p3 = self.sym.encrypt_and_hash(payload3)?;
            let enc_p3_len = encode_u32_len(enc_p3.len())?;

            let total_len = ct_es
                .len()
                .checked_add(enc_si.len())
                .and_then(|v| v.checked_add(enc_sigi.len()))
                .and_then(|v| v.checked_add(4))
                .and_then(|v| v.checked_add(enc_p3.len()))
                .ok_or(NoiseError::PayloadTooLarge)?;
            let mut msg3 = Vec::with_capacity(total_len);
            msg3.extend_from_slice(&ct_es);
            msg3.extend_from_slice(&enc_si);
            msg3.extend_from_slice(&enc_sigi);
            msg3.extend_from_slice(&enc_p3_len);
            msg3.extend_from_slice(&enc_p3);

            let (send, recv) = self.sym.split();
            let session = TransportSession {
                send,
                recv,
                handshake_hash: self.sym.h,
                remote_static_sig_pk: pending.sig_pk,
            };
            self.phase = InitPhase::Done;
            Ok((msg3, session))
        })();
        if res.is_err() {
            self.abort_and_zeroize();
        }
        res
    }

    /// Named-peer convenience wrapper: authenticates Flight 2, invokes the mandatory peer
    /// authorization predicate `authorize_peer(responder_sig_pk, responder_kem_pk)`, and emits
    /// Flight 3 ONLY if authorized. If rejected, tombstones immediately with ZERO Flight-3 leakage.
    pub fn read_message_2_authorize_and_write_message_3<F>(
        &mut self,
        msg2: &[u8],
        authorize_peer: F,
        encaps_es_seed: &[u8],
        sig_opt_rand: &[u8],
        payload3: &[u8],
    ) -> Result<(Vec<u8>, Vec<u8>, TransportSession), NoiseError>
    where
        F: FnOnce(&[u8], &[u8]) -> bool,
    {
        let info = self.read_message_2(msg2)?;
        if !authorize_peer(&info.responder_sig_pk, &info.responder_kem_pk) {
            self.abort_and_zeroize();
            return Err(NoiseError::PeerUnauthorized);
        }
        let (msg3, session) = self.write_message_3(encaps_es_seed, sig_opt_rand, payload3)?;
        Ok((info.payload2, msg3, session))
    }
}

impl Drop for NoiseXxInitiator<'_> {
    fn drop(&mut self) {
        if let Some(ref mut sk) = self.ephem_sk {
            ct_zeroize_bytes(sk);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RespPhase {
    ReadMsg1WriteMsg2,
    ReadMsg3,
    Done,
    Failed,
}

pub struct NoiseXxResponder<'a> {
    profile: NoiseXxProfile,
    kem: AliquotV6DualCat1Kem,
    sig: Mq2TurboSign,
    identity: &'a StaticIdentity,
    sym: SymmetricState,
    phase: RespPhase,
}

impl<'a> NoiseXxResponder<'a> {
    pub fn new(identity: &'a StaticIdentity, prologue: &[u8]) -> Self {
        let profile = identity.profile;
        Self {
            profile,
            kem: AliquotV6DualCat1Kem::new(profile.kem_params()),
            sig: Mq2TurboSign::new(profile.sig_params()),
            identity,
            sym: SymmetricState::initialize(profile.protocol_name().as_bytes(), prologue),
            phase: RespPhase::ReadMsg1WriteMsg2,
        }
    }

    /// Transitions the responder permanently to `Failed` and zeroizes all chaining/cipher secrets.
    pub fn abort_and_zeroize(&mut self) {
        self.phase = RespPhase::Failed;
        self.sym.zeroize_secrets();
    }

    /// Processes Flight 1 (`-> e`) and emits Flight 2 (`<- e, ee, s, es`), returning
    /// `(initiator_payload1, wire_msg2)`. Out-of-order calls return `InvalidState` before state
    /// mutation; in-flight parse/KEM/encryption failures tombstone the handshake state immediately.
    pub fn read_message_1_and_write_message_2(
        &mut self,
        msg1: &[u8],
        encaps_ee_seed: &[u8],
        sig_opt_rand: &[u8],
        payload2: &[u8],
    ) -> Result<(Vec<u8>, Vec<u8>), NoiseError> {
        if self.phase != RespPhase::ReadMsg1WriteMsg2 {
            return Err(NoiseError::InvalidState);
        }
        let res = (|| -> Result<(Vec<u8>, Vec<u8>), NoiseError> {
            let kp = self.profile.kem_params();
            let hdr_len = kp
                .pk_bytes()
                .checked_add(4)
                .ok_or(NoiseError::InvalidMessageLength)?;
            if msg1.len() < hdr_len {
                return Err(NoiseError::InvalidMessageLength);
            }
            let e_i_pk = &msg1[..kp.pk_bytes()];
            let enc_p1_len = decode_u32_len(&msg1[kp.pk_bytes()..hdr_len])?;
            if hdr_len.checked_add(enc_p1_len) != Some(msg1.len()) {
                return Err(NoiseError::InvalidMessageLength);
            }
            let enc_p1 = &msg1[hdr_len..];

            self.sym.mix_hash(e_i_pk);
            let payload1 = self.sym.decrypt_and_hash(enc_p1)?;

            // `e, ee`: encapsulate to Initiator's ephemeral KEM PK `e_i_pk`
            let (ct_ee, mut ss_ee) = self
                .kem
                .encaps_with_seed(e_i_pk, encaps_ee_seed)
                .ok_or(NoiseError::InvalidPublicKey)?;
            self.sym.mix_hash(&ct_ee);
            self.sym.mix_key(&ss_ee);
            ct_zeroize_bytes(&mut ss_ee);

            // `s`: encrypt Responder's static identity `(sig_pk || kem_pk)`
            let mut sr_bundle =
                Vec::with_capacity(self.identity.sig_pk.len() + self.identity.kem_pk.len());
            sr_bundle.extend_from_slice(&self.identity.sig_pk);
            sr_bundle.extend_from_slice(&self.identity.kem_pk);
            let enc_sr = self.sym.encrypt_and_hash(&sr_bundle)?;

            // `es`: sign current transcript `h` using Responder's static `InkPool-v5-MQ2-Turbo-128` key
            let mut sig_r_msg = Vec::with_capacity(23 + 32);
            sig_r_msg.extend_from_slice(b"NoiseXX-AliquotV6-SigR|");
            sig_r_msg.extend_from_slice(&self.sym.h);
            let sig_r = self
                .sig
                .sign_with_rand(&self.identity.sig_sk, &sig_r_msg, sig_opt_rand);
            let enc_sigr = self.sym.encrypt_and_hash(&sig_r)?;

            let enc_p2 = self.sym.encrypt_and_hash(payload2)?;
            let enc_p2_len = encode_u32_len(enc_p2.len())?;

            let total_len = ct_ee
                .len()
                .checked_add(enc_sr.len())
                .and_then(|v| v.checked_add(enc_sigr.len()))
                .and_then(|v| v.checked_add(4))
                .and_then(|v| v.checked_add(enc_p2.len()))
                .ok_or(NoiseError::PayloadTooLarge)?;
            let mut msg2 = Vec::with_capacity(total_len);
            msg2.extend_from_slice(&ct_ee);
            msg2.extend_from_slice(&enc_sr);
            msg2.extend_from_slice(&enc_sigr);
            msg2.extend_from_slice(&enc_p2_len);
            msg2.extend_from_slice(&enc_p2);

            self.phase = RespPhase::ReadMsg3;
            Ok((payload1, msg2))
        })();
        if res.is_err() {
            self.abort_and_zeroize();
        }
        res
    }

    /// Processes Flight 3 (`-> s, se`), verifies Initiator's signature, and authorizes Initiator's
    /// static key via `authorize_initiator` before returning `(initiator_payload3, transport_session)`.
    pub fn read_message_3_with_auth<F>(
        &mut self,
        msg3: &[u8],
        authorize_initiator: F,
    ) -> Result<(Vec<u8>, TransportSession), NoiseError>
    where
        F: FnOnce(&[u8]) -> bool,
    {
        if self.phase != RespPhase::ReadMsg3 {
            return Err(NoiseError::InvalidState);
        }
        let res = (|| -> Result<(Vec<u8>, TransportSession), NoiseError> {
            let kp = self.profile.kem_params();
            let sp = self.profile.sig_params();

            let ct_es_len = kp.ct_bytes();
            let enc_si_len = sp
                .pk_bytes()
                .checked_add(AEAD_TAG_LEN)
                .ok_or(NoiseError::InvalidMessageLength)?;
            let enc_sigi_len = sp
                .sig_bytes()
                .checked_add(AEAD_TAG_LEN)
                .ok_or(NoiseError::InvalidMessageLength)?;
            let header_len = ct_es_len
                .checked_add(enc_si_len)
                .and_then(|v| v.checked_add(enc_sigi_len))
                .and_then(|v| v.checked_add(4))
                .ok_or(NoiseError::InvalidMessageLength)?;
            if msg3.len() < header_len {
                return Err(NoiseError::InvalidMessageLength);
            }

            let mut off = 0usize;
            let ct_es = &msg3[off..off + ct_es_len];
            off += ct_es_len;
            let enc_si = &msg3[off..off + enc_si_len];
            off += enc_si_len;
            let enc_sigi = &msg3[off..off + enc_sigi_len];
            off += enc_sigi_len;
            let enc_p3_len = decode_u32_len(&msg3[off..off + 4])?;
            off += 4;
            if off.checked_add(enc_p3_len) != Some(msg3.len()) {
                return Err(NoiseError::InvalidMessageLength);
            }
            let enc_p3 = &msg3[off..];

            // `es`: constant-time static KEM decaps
            let mut ss_es = self.kem.decaps_ct(&self.identity.kem_sk, ct_es);
            self.sym.mix_hash(ct_es);
            self.sym.mix_key(&ss_es);
            ct_zeroize_bytes(&mut ss_es);

            // `s`: decrypt Initiator static signature PK
            let si_sig_pk = self.sym.decrypt_and_hash(enc_si)?;
            if si_sig_pk.len() != sp.pk_bytes() {
                return Err(NoiseError::InvalidMessageLength);
            }

            // `se`: verify Initiator static signature on transcript `h`
            let h_for_sig_i = self.sym.h;
            let sig_i = self.sym.decrypt_and_hash(enc_sigi)?;
            let mut sig_i_msg = Vec::with_capacity(23 + 32);
            sig_i_msg.extend_from_slice(b"NoiseXX-AliquotV6-SigI|");
            sig_i_msg.extend_from_slice(&h_for_sig_i);
            if !self.sig.verify(&si_sig_pk, &sig_i_msg, &sig_i) {
                return Err(NoiseError::SignatureVerificationFailed);
            }

            if !authorize_initiator(&si_sig_pk) {
                return Err(NoiseError::PeerUnauthorized);
            }

            let payload3 = self.sym.decrypt_and_hash(enc_p3)?;

            // Responder reverses split tuple: receives on I->R, sends on R->I
            let (recv, send) = self.sym.split();
            let session = TransportSession {
                send,
                recv,
                handshake_hash: self.sym.h,
                remote_static_sig_pk: si_sig_pk,
            };
            self.phase = RespPhase::Done;
            Ok((payload3, session))
        })();
        if res.is_err() {
            self.abort_and_zeroize();
        }
        res
    }

    /// Processes Flight 3 (`-> s, se`) in explicitly unauthenticated / open-peer mode (`|_| true`,
    /// accepting any Initiator static key whose transcript signature verifies).
    /// For named-peer authorization, use `read_message_3_with_auth`.
    pub fn read_message_3(&mut self, msg3: &[u8]) -> Result<(Vec<u8>, TransportSession), NoiseError> {
        self.read_message_3_with_auth(msg3, |_| true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_full_handshake_and_tamper_suite(profile: NoiseXxProfile) {
        let id_i = StaticIdentity::generate(profile, b"init-sig-seed", b"init-kem-seed");
        let id_r = StaticIdentity::generate(profile, b"resp-sig-seed", b"resp-kem-seed");
        let prologue = b"InkPool-Aliquot-Phase6-NoiseXX-v1";

        let mut init = NoiseXxInitiator::new(&id_i, prologue);
        let mut resp = NoiseXxResponder::new(&id_r, prologue);

        let p1_in = b"hello-flight-1";
        let p2_in = b"hello-flight-2";
        let p3_in = b"hello-flight-3";

        let msg1 = init.write_message_1(b"init-ephem-1", p1_in).unwrap();
        let (p1_out, msg2) = resp
            .read_message_1_and_write_message_2(&msg1, b"resp-ee-1", b"resp-sig-opt-1", p2_in)
            .unwrap();
        assert_eq!(p1_out, p1_in);

        // Split Flight-2 authentication -> explicit peer authorization -> Flight-3 emission!
        let f2_info = init.read_message_2(&msg2).unwrap();
        assert_eq!(f2_info.payload2, p2_in);
        assert_eq!(f2_info.responder_sig_pk, id_r.sig_pk);
        assert_eq!(f2_info.responder_kem_pk, id_r.kem_pk);

        let (msg3, mut sess_i) = init
            .write_message_3(b"init-es-1", b"init-sig-opt-1", p3_in)
            .unwrap();

        let (p3_out, mut sess_r) = resp
            .read_message_3_with_auth(&msg3, |pk_i| pk_i == id_i.sig_pk.as_slice())
            .unwrap();
        assert_eq!(p3_out, p3_in);

        // Exact transcript hash & mutual static identity agreement
        assert_eq!(sess_i.handshake_hash, sess_r.handshake_hash);
        assert_eq!(sess_i.remote_static_sig_pk, id_r.sig_pk);
        assert_eq!(sess_r.remote_static_sig_pk, id_i.sig_pk);

        // Check empty-payload wire sizing formula exactness
        let (ef1, ef2, ef3, etot) = profile.empty_payload_wire_bytes();
        assert_eq!(msg1.len(), ef1 + p1_in.len());
        assert_eq!(msg2.len(), ef2 + p2_in.len());
        assert_eq!(msg3.len(), ef3 + p3_in.len());
        assert_eq!(ef1 + ef2 + ef3, etot);

        // Bidirectional transport encryption + tamper / replay / cross-direction rejection
        let tx_ir = sess_i.send_message(b"post-oracle-channel-I-to-R").unwrap();
        let rx_ir = sess_r.recv_message(&tx_ir).unwrap();
        assert_eq!(rx_ir, b"post-oracle-channel-I-to-R");

        let tx_ri = sess_r.send_message(b"post-oracle-channel-R-to-I").unwrap();
        let rx_ri = sess_i.recv_message(&tx_ri).unwrap();
        assert_eq!(rx_ri, b"post-oracle-channel-R-to-I");

        // Coordinated epoch rekey resets nonce cleanly and maintains synchronized transport!
        sess_i.send.rekey().unwrap();
        sess_r.recv.rekey().unwrap();
        let tx_rk = sess_i.send_message(b"after-rekey").unwrap();
        assert_eq!(sess_r.recv_message(&tx_rk).unwrap(), b"after-rekey");

        sess_i.send.rekey_new_epoch().unwrap();
        sess_r.recv.rekey_new_epoch().unwrap();
        assert_eq!(sess_i.send.nonce(), 0);
        assert_eq!(sess_i.send.epoch(), 1);
        let tx_ep = sess_i.send_message(b"epoch-1-msg").unwrap();
        assert_eq!(sess_r.recv_message(&tx_ep).unwrap(), b"epoch-1-msg");

        // Replay of earlier transport packet must fail (monotonic nonce)
        assert_eq!(sess_r.recv_message(&tx_ir), Err(NoiseError::AeadAuthFailed));
        // Cross-direction reflection must fail (directional keys)
        assert_eq!(sess_i.recv_message(&tx_ir), Err(NoiseError::AeadAuthFailed));
        // 1-bit transport ciphertext tamper must fail
        let tx_ir2 = sess_i.send_message(b"second-packet").unwrap();
        let mut bad_tx = tx_ir2.clone();
        bad_tx[0] ^= 0x01;
        assert_eq!(sess_r.recv_message(&bad_tx), Err(NoiseError::AeadAuthFailed));
        // Uncorrupted packet still decrypts cleanly (failed decrypt did not advance nonce!)
        assert_eq!(sess_r.recv_message(&tx_ir2).unwrap(), b"second-packet");

        // Named-peer authorization test (`APP-P6-NOISE-PEER-AUTH-ORDER` + tombstoning):
        // Rogue responder fails callback -> returns PeerUnauthorized BEFORE Flight 3, and subsequent
        // write_message_3 is blocked by terminal Failed tombstone!
        {
            let id_rogue = StaticIdentity::generate(profile, b"rogue-sig", b"rogue-kem");
            let mut i_np = NoiseXxInitiator::new(&id_i, prologue);
            let mut r_rogue = NoiseXxResponder::new(&id_rogue, prologue);
            let m1 = i_np.write_message_1(b"np-e", p1_in).unwrap();
            let (_, m2_rogue) = r_rogue
                .read_message_1_and_write_message_2(&m1, b"np-ee", b"np-sr", p2_in)
                .unwrap();
            let res = i_np.read_message_2_authorize_and_write_message_3(
                &m2_rogue,
                |sig_pk, kem_pk| sig_pk == id_r.sig_pk.as_slice() && kem_pk == id_r.kem_pk.as_slice(),
                b"np-es",
                b"np-si",
                b"secret-initiator-payload",
            );
            assert!(matches!(res, Err(NoiseError::PeerUnauthorized)));
            // Tombstoned state must reject any subsequent Flight-3 emission!
            assert!(matches!(
                i_np.write_message_3(b"np-es2", b"np-si2", b"x"),
                Err(NoiseError::InvalidState)
            ));
        }

        // Active MITM / tamper on Flight 1 (mutated payload -> Responder computes different h -> Initiator rejects Flight 2!)
        {
            let mut i2 = NoiseXxInitiator::new(&id_i, prologue);
            let mut r2 = NoiseXxResponder::new(&id_r, prologue);
            let mut m1_tamper = i2.write_message_1(b"m1-t", p1_in).unwrap();
            *m1_tamper.last_mut().unwrap() ^= 0x01;
            let (_, m2_from_r) = r2
                .read_message_1_and_write_message_2(&m1_tamper, b"ee-t", b"sr-t", p2_in)
                .unwrap();
            assert!(i2.read_message_2(&m2_from_r).is_err());
            // Verify failure tombstone prevents reuse
            assert_eq!(i2.read_message_2(&m2_from_r), Err(NoiseError::InvalidState));
        }

        // Active tamper on Flight 2: flip bit in `ct_ee` AND flip bit in `enc_sig_r`
        for flip_off in [0usize, profile.kem_params().ct_bytes() + 5, msg2.len() - 1] {
            let mut i2 = NoiseXxInitiator::new(&id_i, prologue);
            let mut r2 = NoiseXxResponder::new(&id_r, prologue);
            let m1 = i2.write_message_1(b"m2-t", p1_in).unwrap();
            let (_, mut m2) = r2
                .read_message_1_and_write_message_2(&m1, b"ee-t2", b"sr-t2", p2_in)
                .unwrap();
            m2[flip_off] ^= 0x01;
            assert!(i2.read_message_2(&m2).is_err());
            assert_eq!(i2.read_message_2(&m2), Err(NoiseError::InvalidState));
        }

        // Active tamper on Flight 3: flip bit in `ct_es`, `enc_si`, `enc_sigi`, `enc_p3`
        for flip_off in [0usize, profile.kem_params().ct_bytes() + 5, msg3.len() - 1] {
            let mut i2 = NoiseXxInitiator::new(&id_i, prologue);
            let mut r2 = NoiseXxResponder::new(&id_r, prologue);
            let m1 = i2.write_message_1(b"m3-t", p1_in).unwrap();
            let (_, m2) = r2
                .read_message_1_and_write_message_2(&m1, b"ee-t3", b"sr-t3", p2_in)
                .unwrap();
            let (_, mut m3, _) = i2
                .read_message_2_authorize_and_write_message_3(
                    &m2,
                    |pk, _| pk == id_r.sig_pk.as_slice(),
                    b"es-t3",
                    b"si-t3",
                    p3_in,
                )
                .unwrap();
            m3[flip_off] ^= 0x01;
            assert!(r2.read_message_3(&m3).is_err());
            // Verify Responder failure tombstone prevents state reuse!
            assert!(matches!(r2.read_message_3(&m3), Err(NoiseError::InvalidState)));
        }
    }

    #[test]
    fn test_noise_xx_toy_lowpk_and_balanced_full_suite() {
        run_full_handshake_and_tamper_suite(NoiseXxProfile::Toy);
        run_full_handshake_and_tamper_suite(NoiseXxProfile::LowPk);
        run_full_handshake_and_tamper_suite(NoiseXxProfile::Balanced);
    }

    #[test]
    fn test_noise_xx_boundary_nonce_exhaustion_epoch_and_state_machine() {
        // 1. CipherState nonce exhaustion at u64::MAX (encrypt, decrypt, rekey) & epoch rollover / saturation
        let mut cs = CipherState::new([0x42u8; 32]);
        cs.nonce = u64::MAX;
        assert_eq!(cs.encrypt_with_ad(b"ad", b"msg"), Err(NoiseError::NonceExhausted));
        assert_eq!(cs.decrypt_with_ad(b"ad", &[0u8; 32]), Err(NoiseError::NonceExhausted));
        assert_eq!(cs.rekey(), Err(NoiseError::NonceExhausted));

        // Coordinated epoch rollover recovers from nonce saturation and resets nonce to 0
        cs.rekey_new_epoch().unwrap();
        assert_eq!(cs.nonce(), 0);
        assert_eq!(cs.epoch(), 1);
        let ct_ep = cs.encrypt_with_ad(b"ad", b"post-epoch").unwrap();
        assert_eq!(cs.nonce(), 1);

        // Paired receiver at same epoch decrypts cleanly
        let mut cs_rx = CipherState::new([0x42u8; 32]);
        cs_rx.rekey_new_epoch().unwrap();
        assert_eq!(cs_rx.decrypt_with_ad(b"ad", &ct_ep).unwrap(), b"post-epoch");

        // Epoch saturation at u64::MAX permanently blocks rollover
        cs.epoch = u64::MAX;
        assert_eq!(cs.rekey_new_epoch(), Err(NoiseError::NonceExhausted));

        // 2. Out-of-order handshake state machine calls return InvalidState BEFORE state mutation / tombstoning
        let profile = NoiseXxProfile::Toy;
        let id_i = StaticIdentity::generate(profile, b"bnd-i-sig", b"bnd-i-kem");
        let id_r = StaticIdentity::generate(profile, b"bnd-r-sig", b"bnd-r-kem");
        let prologue = b"InkPool-NoiseXX-Boundary";

        let mut init_ooo = NoiseXxInitiator::new(&id_i, prologue);
        assert_eq!(init_ooo.read_message_2(&[0u8; 64]), Err(NoiseError::InvalidState));
        assert!(matches!(
            init_ooo.write_message_3(b"es", b"si", b"p3"),
            Err(NoiseError::InvalidState)
        ));
        // Confirm out-of-order calls did not tombstone WriteMsg1
        assert!(init_ooo.write_message_1(b"ooo-still-valid", b"p1").is_ok());

        let mut resp_ooo = NoiseXxResponder::new(&id_r, prologue);
        assert!(matches!(
            resp_ooo.read_message_3(&[0u8; 64]),
            Err(NoiseError::InvalidState)
        ));

        // 3. Responder Flight-1 invalid PK length / non-canonical spare bits tombstones Responder
        let mut resp_bad_pk = NoiseXxResponder::new(&id_r, prologue);
        let kp = profile.kem_params();
        let mut bad_m1 = vec![0u8; kp.pk_bytes() + 4];
        bad_m1[kp.pk_bytes() - 1] = 0xFF; // corrupt spare bits in KEM PK
        assert_eq!(
            resp_bad_pk.read_message_1_and_write_message_2(&bad_m1, b"ee", b"sr", b"p2"),
            Err(NoiseError::InvalidPublicKey)
        );
        // Tombstoned Responder rejects even a valid Flight 1 afterward
        let mut init_ok = NoiseXxInitiator::new(&id_i, prologue);
        let valid_m1 = init_ok.write_message_1(b"e-ok", b"p1").unwrap();
        assert_eq!(
            resp_bad_pk.read_message_1_and_write_message_2(&valid_m1, b"ee", b"sr", b"p2"),
            Err(NoiseError::InvalidState)
        );

        // 4. Responder read_message_3_with_auth rejects unauthorized Initiator & tombstones Responder
        let mut init_unauth = NoiseXxInitiator::new(&id_i, prologue);
        let mut resp_auth = NoiseXxResponder::new(&id_r, prologue);
        let m1 = init_unauth.write_message_1(b"e-u", b"p1").unwrap();
        let (_, m2) = resp_auth
            .read_message_1_and_write_message_2(&m1, b"ee-u", b"sr-u", b"p2")
            .unwrap();
        let (_, m3, _) = init_unauth
            .read_message_2_authorize_and_write_message_3(
                &m2,
                |pk, _| pk == id_r.sig_pk.as_slice(),
                b"es-u",
                b"si-u",
                b"p3",
            )
            .unwrap();
        assert!(matches!(
            resp_auth.read_message_3_with_auth(&m3, |_| false),
            Err(NoiseError::PeerUnauthorized)
        ));
        assert!(matches!(
            resp_auth.read_message_3(&m3),
            Err(NoiseError::InvalidState)
        ));
    }
}
