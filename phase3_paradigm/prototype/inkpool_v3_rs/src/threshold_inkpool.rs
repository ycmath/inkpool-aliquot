//! Axis Omega-3B (`Threshold-InkPool-Sign`): Abort-Free `t`-of-`N` (`3`-of-`5` Default, `7,061 B` sig, `73 B` PK)
//! Distributed Post-Quantum Threshold Signature with Zero-Interaction Trace-to-`F_2` Shamir Sharing (`alpha = 0x20`),
//! Shared-Challenge Complete-Heap BTree VOLEitH, and Zero-Leakage SPDZ-VOLE Cheater Attribution (`#50` Lemma P3-3B.2)!
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, 0 external crates), ZERO public linear share projections
//! (`ZD-P3-THRESH-HVER` `#49` eliminated 100%), constant-time party Round-1/Round-2 signing operations,
//! and bit-for-bit wire parity with `phase3_paradigm/prototype/python/threshold_inkpool.py`.

use crate::btree_ggm::{
    expand_complete_btree, extract_complete_btree_cover, pack_fixed_btree_cover,
    reconstruct_complete_btree_leaves, unpack_fixed_btree_cover, Seed16,
};
use crate::ct::{ct_bit_to_mask_u8, ct_eq_u8_slice};
use crate::gf2m_ct::{
    aes_inv_ct, aes_mul_ct, aes_trace_ct, gf2_136_mul_ct, tag_bits136_to_field_ct,
};
use crate::inkpool_rank_vole_sign::{
    check_single_pow_and_deltas, compute_q_raw_from_u_grid, compute_u_tilde_ct,
    expand_leaves_and_vole_prover_ct, f2_mat_mul_tags136_public, grind_pow_and_deltas_4x,
    reconstruct_leaves_into_u_buf, transpose_public_packed_bits, xor_tag17, xor_tag17_masked,
    InkPoolRankVoleParams, InkPoolRankVoleSign, BTREE_DOMAIN, INKPOOL_RANK_SIGN_128,
    INKPOOL_RANK_SIGN_TOY,
};
use crate::shake256::{shake128_once, shake256_32, shake256_once, Shake256};

pub const ALPHA_TR1: u8 = 0x20;

#[derive(Clone, Copy, Debug)]
pub struct ThresholdInkPoolParams {
    pub name: &'static str,
    pub t_thresh: usize,
    pub n_parties: usize,
    pub base: InkPoolRankVoleParams,
}

impl ThresholdInkPoolParams {
    #[inline]
    pub const fn pk_bytes(&self) -> usize {
        self.base.pk_bytes()
    }

    #[inline]
    pub const fn share_bytes(&self) -> usize {
        self.base.wit_bits()
    }

    #[inline]
    pub const fn per_party_btree_bytes(&self) -> usize {
        self.base.t_open * 16 + self.base.tau * 32
    }

    #[inline]
    pub const fn sig_bytes(&self) -> usize {
        self.t_thresh
            + 16
            + 4
            + 32
            + self.base.wit_bytes()
            + 17
            + 17
            + (self.base.tau - 1) * self.base.ell_bytes()
            + self.t_thresh * self.per_party_btree_bytes()
    }
}

pub const THRESHOLD_INKPOOL_TOY: ThresholdInkPoolParams = ThresholdInkPoolParams {
    name: "Threshold-InkPool-Sign-Toy",
    t_thresh: 3,
    n_parties: 5,
    base: INKPOOL_RANK_SIGN_TOY,
};

pub const THRESHOLD_INKPOOL_TOY_2OF3: ThresholdInkPoolParams = ThresholdInkPoolParams {
    name: "Threshold-InkPool-Sign-Toy-2of3",
    t_thresh: 2,
    n_parties: 3,
    base: INKPOOL_RANK_SIGN_TOY,
};

pub const THRESHOLD_INKPOOL_3OF5_128: ThresholdInkPoolParams = ThresholdInkPoolParams {
    name: "Threshold-InkPool-Sign-128",
    t_thresh: 3,
    n_parties: 5,
    base: INKPOOL_RANK_SIGN_128,
};

pub fn lagrange_coeffs_aes256(signer_ids: &[u8]) -> Vec<u8> {
    let mut coeffs = Vec::with_capacity(signer_ids.len());
    for (i, &xi) in signer_ids.iter().enumerate() {
        assert!(xi >= 1);
        let mut num = 1u8;
        let mut den = 1u8;
        for (j, &xj) in signer_ids.iter().enumerate() {
            if i == j {
                continue;
            }
            assert_ne!(xi, xj);
            num = aes_mul_ct(num, xj);
            den = aes_mul_ct(den, xi ^ xj);
        }
        coeffs.push(aes_mul_ct(num, aes_inv_ct(den)));
    }
    coeffs
}

fn generate_combinations(n: u8, k: usize) -> Vec<Vec<u8>> {
    let mut res = Vec::new();
    let mut cur = Vec::with_capacity(k);
    fn dfs(start: u8, n: u8, k: usize, cur: &mut Vec<u8>, res: &mut Vec<Vec<u8>>) {
        if cur.len() == k {
            res.push(cur.clone());
            return;
        }
        for v in start..=n {
            cur.push(v);
            dfs(v + 1, n, k, cur, res);
            cur.pop();
        }
    }
    dfs(1, n, k, &mut cur, &mut res);
    res
}

#[derive(Clone)]
pub struct QuorumSpdzEntry {
    pub quorum_ids: Vec<u8>,
    pub target_mac_shares: Vec<(u8, Vec<[u8; 17]>)>, // (target_party_id, wit_bits x 17B)
}

#[derive(Clone)]
pub struct ThresholdPartyShare {
    pub party_id: u8,
    pub shamir_share: Vec<u8>,
    pub pk: Vec<u8>,
    pub alpha_mac_shamir: [u8; 17],
    pub quorum_entries: Vec<QuorumSpdzEntry>,
}

#[derive(Clone)]
pub struct Round1CommitMsg {
    pub party_id: u8,
    pub com_r1_p: [u8; 32],
    pub h_com_p: [u8; 32],
    pub d0_p: Vec<u8>,
    pub c_corrs_p: Vec<u8>,
}

#[derive(Clone)]
pub struct Round1PrivateState {
    pub party_id: u8,
    pub alpha_j_s: [u8; 17],
    pub mac_shares_s: Vec<(u8, Vec<[u8; 17]>)>,
    pub w_p_bits: Vec<u8>,
    pub s_p_bits: Vec<u8>,
    pub cp_p_bits: Vec<u8>,
    pub tree_p: Vec<Seed16>,
    pub coms_p: Vec<[u8; 32]>,
    pub u0_p_bytes: Vec<u8>,
    pub v_tags_p: Vec<[u8; 17]>,
}

#[derive(Clone)]
pub struct PartialSignShare {
    pub party_id: u8,
    pub u_tilde_p: [u8; 17],
    pub a1_tilde_p: [u8; 17],
    pub a0_tilde_p: [u8; 17],
    pub v_tilde_chk_p: Vec<[u8; 17]>,
    pub hat_v_p: [u8; 17],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CorruptAttackKind {
    CorruptR1Share,
    CorruptD0,
    CorruptR2Vole,
    CorruptR3Btree,
}

pub struct ThresholdInkPoolSign {
    pub params: ThresholdInkPoolParams,
    pub base_scheme: InkPoolRankVoleSign,
}

impl ThresholdInkPoolSign {
    pub fn new(params: ThresholdInkPoolParams) -> Self {
        let base_scheme = InkPoolRankVoleSign::new(params.base);
        Self { params, base_scheme }
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<ThresholdPartyShare>) {
        let p = &self.params;
        let b = &p.base;
        let raw = shake256_32(&[b"ThreshInkPool-Seed|", seed]);
        let mut exp = [0u8; 128];
        shake256_once(&[b"ThreshInkPool-KG|", &raw], &mut exp);

        let mut seed_h = [0u8; 32];
        let mut seed_w = [0u8; 32];
        let mut seed_shamir = [0u8; 32];
        let mut seed_spdz = [0u8; 32];
        seed_h.copy_from_slice(&exp[0..32]);
        seed_w.copy_from_slice(&exp[32..64]);
        seed_shamir.copy_from_slice(&exp[64..96]);
        seed_spdz.copy_from_slice(&exp[96..128]);

        let (a_packed, a_stride, k_free) = self.base_scheme.expand_minrank_right_a(&seed_h);
        let (s_bits, cp_bits, w_bytes) = self.base_scheme.sample_minrank_witness_ct(&seed_w);
        let y_bytes = self
            .base_scheme
            .minrank_syndrome_ct(&a_packed, a_stride, k_free, &s_bits, &cp_bits);
        let mut pk = Vec::with_capacity(p.pk_bytes());
        pk.extend_from_slice(&seed_h);
        pk.extend_from_slice(&y_bytes);

        let wb = b.wit_bits();
        let mut secret_f256 = vec![0u8; wb];
        for idx in 0..wb {
            let bit = (w_bytes[idx >> 3] >> (idx & 7)) & 1;
            secret_f256[idx] = ct_bit_to_mask_u8(bit) & ALPHA_TR1;
        }

        let mut poly_coeffs = vec![0u8; (p.t_thresh - 1) * wb];
        shake256_once(&[b"ThreshInkPool-Poly|", &seed_shamir], &mut poly_coeffs);

        let mut raw_shares = vec![vec![0u8; wb]; p.n_parties];
        for pid in 1..=(p.n_parties as u8) {
            let sh = &mut raw_shares[(pid - 1) as usize];
            sh.copy_from_slice(&secret_f256);
            let mut x_pow = pid;
            for deg_i in 0..(p.t_thresh - 1) {
                let row = &poly_coeffs[deg_i * wb..(deg_i + 1) * wb];
                for c in 0..wb {
                    sh[c] ^= aes_mul_ct(row[c], x_pow);
                }
                x_pow = aes_mul_ct(x_pow, pid);
            }
        }

        let mut alpha_spdz = [0u8; 17];
        shake256_once(&[b"Thresh-SPDZ-Alpha|", &seed_spdz], &mut alpha_spdz);
        if alpha_spdz.iter().all(|&v| v == 0) {
            alpha_spdz[0] = 1;
        }
        let mut alpha_poly = vec![0u8; (p.t_thresh - 1) * 17];
        shake256_once(&[b"Thresh-SPDZ-AlphaPoly|", &seed_spdz], &mut alpha_poly);

        let mut alpha_shamir = vec![[0u8; 17]; p.n_parties];
        for pid in 1..=(p.n_parties as u8) {
            let ash = &mut alpha_shamir[(pid - 1) as usize];
            *ash = alpha_spdz;
            let mut x_pow = pid;
            for deg_i in 0..(p.t_thresh - 1) {
                let row = &alpha_poly[deg_i * 17..(deg_i + 1) * 17];
                for c in 0..17 {
                    ash[c] ^= aes_mul_ct(row[c], x_pow);
                }
                x_pow = aes_mul_ct(x_pow, pid);
            }
        }

        let mut per_party_entries: Vec<Vec<QuorumSpdzEntry>> = vec![Vec::new(); p.n_parties];
        let combos = generate_combinations(p.n_parties as u8, p.t_thresh);
        for q_list in combos {
            let lams = lagrange_coeffs_aes256(&q_list);
            let mut per_holder_targets: Vec<Vec<(u8, Vec<[u8; 17]>)>> =
                vec![Vec::with_capacity(p.t_thresh); p.t_thresh];

            for (idx_i, &target_i) in q_list.iter().enumerate() {
                let lam_i = lams[idx_i];
                let sh_i = &raw_shares[(target_i - 1) as usize];
                let mut true_mac_i = vec![[0u8; 17]; wb];
                for c in 0..wb {
                    let w_bit = aes_trace_ct(aes_mul_ct(lam_i, sh_i[c]));
                    let m_mask = ct_bit_to_mask_u8(w_bit);
                    xor_tag17_masked(&mut true_mac_i[c], &alpha_spdz, m_mask);
                }

                let mut acc_xor = vec![[0u8; 17]; wb];
                for (h_pos, &holder_j) in q_list[..p.t_thresh - 1].iter().enumerate() {
                    let mut rnd_raw = vec![0u8; wb * 17];
                    shake128_once(
                        &[
                            b"Thresh-SPDZ-M|",
                            &seed_spdz,
                            &q_list,
                            &[target_i, holder_j],
                        ],
                        &mut rnd_raw,
                    );
                    let rnd_tags: Vec<[u8; 17]> = rnd_raw
                        .chunks_exact(17)
                        .map(|ch| ch.try_into().unwrap())
                        .collect();
                    for c in 0..wb {
                        xor_tag17(&mut acc_xor[c], &rnd_tags[c]);
                    }
                    per_holder_targets[h_pos].push((target_i, rnd_tags));
                }
                for c in 0..wb {
                    xor_tag17(&mut true_mac_i[c], &acc_xor[c]);
                }
                per_holder_targets[p.t_thresh - 1].push((target_i, true_mac_i));
            }

            for (h_pos, &holder_j) in q_list.iter().enumerate() {
                per_party_entries[(holder_j - 1) as usize].push(QuorumSpdzEntry {
                    quorum_ids: q_list.clone(),
                    target_mac_shares: per_holder_targets[h_pos].clone(),
                });
            }
        }

        let shares = (1..=(p.n_parties as u8))
            .map(|pid| {
                let idx = (pid - 1) as usize;
                ThresholdPartyShare {
                    party_id: pid,
                    shamir_share: raw_shares[idx].clone(),
                    pk: pk.clone(),
                    alpha_mac_shamir: alpha_shamir[idx],
                    quorum_entries: per_party_entries[idx].clone(),
                }
            })
            .collect();
        (pk, shares)
    }

    pub fn sample_party_salt(
        &self,
        share: &ThresholdPartyShare,
        sorted_ids: &[u8],
        session_rand: &[u8; 32],
    ) -> [u8; 16] {
        let mut out = [0u8; 16];
        shake256_once(
            &[
                b"ThreshInkPool-SaltP|",
                &share.shamir_share,
                &[share.party_id],
                sorted_ids,
                session_rand,
            ],
            &mut out,
        );
        out
    }

    pub fn round1_commit_ct(
        &self,
        share: &ThresholdPartyShare,
        sorted_ids: &[u8],
        salt_joint: &[u8; 16],
        session_rand: &[u8],
        corrupt_w_bit0: bool,
    ) -> (Round1CommitMsg, Round1PrivateState) {
        let p = &self.params;
        let b = &p.base;
        let my_idx = sorted_ids
            .iter()
            .position(|&id| id == share.party_id)
            .expect("party_id must be in sorted_ids");
        let lams = lagrange_coeffs_aes256(sorted_ids);
        let lam_p = lams[my_idx];

        let wb = b.wit_bits();
        let mut w_p_bits = vec![0u8; wb];
        for c in 0..wb {
            w_p_bits[c] = aes_trace_ct(aes_mul_ct(lam_p, share.shamir_share[c]));
        }
        if corrupt_w_bit0 {
            w_p_bits[0] ^= 1;
        }

        let mut alpha_j_s = [0u8; 17];
        for i in 0..17 {
            alpha_j_s[i] = aes_mul_ct(lam_p, share.alpha_mac_shamir[i]);
        }
        let q_entry = share
            .quorum_entries
            .iter()
            .find(|e| e.quorum_ids == sorted_ids)
            .expect("missing quorum entry");
        let mac_shares_s = q_entry.target_mac_shares.clone();

        let mut w_p_bytes = vec![0u8; b.wit_bytes()];
        for c in 0..wb {
            w_p_bytes[c >> 3] |= w_p_bits[c] << (c & 7);
        }
        let (m, _n, r) = (b.m_dim, b.n_dim, b.r_rank);
        let s_p_bits = w_p_bits[..m * r].to_vec();
        let cp_p_bits = w_p_bits[m * r..].to_vec();

        let rnd = shake256_32(&[b"Thresh-SessRand|", session_rand]);
        let rho = shake256_32(&[
            b"ThreshInkPool-R1|",
            &share.shamir_share,
            salt_joint,
            &[share.party_id],
            sorted_ids,
            &rnd,
        ]);
        let mut root_p = [0u8; 16];
        root_p.copy_from_slice(&rho[0..16]);

        let n_leaves = b.btree_leaves();
        let tree_p = expand_complete_btree(
            BTREE_DOMAIN,
            salt_joint,
            share.party_id as u16,
            &root_p,
            n_leaves,
        );
        let raw_leaves = &tree_p[n_leaves..2 * n_leaves];

        let mut com_dom = Vec::with_capacity(19);
        com_dom.extend_from_slice(b"ThreshInkPool-Com|");
        com_dom.push(share.party_id);
        let (h_com_p, coms_p, u0_p, c_corrs_p, v_tags_p) = expand_leaves_and_vole_prover_ct(
            &com_dom,
            salt_joint,
            raw_leaves,
            b.tau,
            b.k_depth,
            b.ell_bytes(),
        );

        let mut d0_p = vec![0u8; b.wit_bytes()];
        for i in 0..b.wit_bytes() {
            d0_p[i] = w_p_bytes[i] ^ u0_p[i];
        }
        let com_r1_p = shake256_32(&[
            b"Thresh-R1Com|",
            salt_joint,
            &[share.party_id],
            &h_com_p,
            &d0_p,
            &c_corrs_p,
        ]);

        (
            Round1CommitMsg {
                party_id: share.party_id,
                com_r1_p,
                h_com_p,
                d0_p,
                c_corrs_p,
            },
            Round1PrivateState {
                party_id: share.party_id,
                alpha_j_s,
                mac_shares_s,
                w_p_bits,
                s_p_bits,
                cp_p_bits,
                tree_p,
                coms_p,
                u0_p_bytes: u0_p,
                v_tags_p,
            },
        )
    }

    pub fn sign_distributed_with_seed(
        &self,
        pk: &[u8],
        shares_sub: &[ThresholdPartyShare],
        message: &[u8],
        session_seed: &[u8],
        corrupt_hook: Option<(u8, CorruptAttackKind)>,
    ) -> (Option<Vec<u8>>, Vec<u8>) {
        let p = &self.params;
        let b = &p.base;
        assert_eq!(shares_sub.len(), p.t_thresh);

        let mut shares_sorted = shares_sub.to_vec();
        shares_sorted.sort_by_key(|s| s.party_id);
        let signer_ids: Vec<u8> = shares_sorted.iter().map(|s| s.party_id).collect();
        let base_rnd = shake256_32(&[b"Thresh-Sess|", session_seed]);

        let party_rnds: Vec<[u8; 32]> = shares_sorted
            .iter()
            .enumerate()
            .map(|(idx, sh)| shake256_32(&[b"PartyR1|", &base_rnd, &[sh.party_id, idx as u8]]))
            .collect();
        let mut salt_concat = Vec::with_capacity(p.t_thresh * 16);
        for (sh, pr) in shares_sorted.iter().zip(party_rnds.iter()) {
            salt_concat.extend_from_slice(&self.sample_party_salt(sh, &signer_ids, pr));
        }
        let mut salt_joint = [0u8; 16];
        shake256_once(&[b"Thresh-Salt|", &salt_concat], &mut salt_joint);

        let mut r1_msgs = Vec::with_capacity(p.t_thresh);
        let mut r1_states = Vec::with_capacity(p.t_thresh);
        for (sh, p_rnd) in shares_sorted.iter().zip(party_rnds.iter()) {
            let corrupt_w = corrupt_hook == Some((sh.party_id, CorruptAttackKind::CorruptR1Share));
            let (mut m1, st1) =
                self.round1_commit_ct(sh, &signer_ids, &salt_joint, p_rnd, corrupt_w);
            if corrupt_hook == Some((sh.party_id, CorruptAttackKind::CorruptD0)) {
                m1.d0_p[0] ^= 0x01;
                m1.com_r1_p = shake256_32(&[
                    b"Thresh-R1Com|",
                    &salt_joint,
                    &[sh.party_id],
                    &m1.h_com_p,
                    &m1.d0_p,
                    &m1.c_corrs_p,
                ]);
            }
            r1_msgs.push(m1);
            r1_states.push(st1);
        }

        let mut hcom_concat = Vec::with_capacity(p.t_thresh * 32);
        let mut d0_agg = vec![0u8; b.wit_bytes()];
        let c_corrs_len = (b.tau - 1) * b.ell_bytes();
        let mut c_corrs_agg = vec![0u8; c_corrs_len];
        for m1 in &r1_msgs {
            hcom_concat.extend_from_slice(&m1.h_com_p);
            for i in 0..b.wit_bytes() {
                d0_agg[i] ^= m1.d0_p[i];
            }
            for i in 0..c_corrs_len {
                c_corrs_agg[i] ^= m1.c_corrs_p[i];
            }
        }
        let h_com_joint = shake256_32(&[b"Thresh-Hcom|", &hcom_concat]);
        let tr = shake256_32(&[b"ThreshInkPool-PK|", pk]);
        let h_1 = shake256_32(&[
            b"ThreshInkPool-Ch1|",
            &tr,
            &signer_ids,
            message,
            &salt_joint,
            &h_com_joint,
            &d0_agg,
            &c_corrs_agg,
        ]);

        let wp = b.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 136 * main_bytes];
        shake128_once(&[b"InkPool-RV-Hchk|", &h_1], &mut h_chk_raw);

        let total_chi = b.syn_bits() + b.pad_zero_bits();
        let mut chi_raw = vec![0u8; total_chi * 17];
        shake256_once(&[b"InkPool-RV-Chi|", &h_1], &mut chi_raw);
        let chi_all: Vec<[u8; 17]> = chi_raw
            .chunks_exact(17)
            .map(|c| c.try_into().unwrap())
            .collect();
        let chi_mat = &chi_all[..b.syn_bits()];
        let chi_pad = &chi_all[b.syn_bits()..];

        let wb = b.wit_bits();
        let mut spdz_r_raw = vec![0u8; wb * 17];
        shake256_once(&[b"Thresh-SPDZ-R|", &h_1], &mut spdz_r_raw);
        let spdz_r: Vec<[u8; 17]> = spdz_r_raw
            .chunks_exact(17)
            .map(|c| c.try_into().unwrap())
            .collect();

        let mut alpha_rec = [0u8; 17];
        for st in &r1_states {
            xor_tag17(&mut alpha_rec, &st.alpha_j_s);
        }
        let mut session_r = vec![[0u8; 17]; p.t_thresh];
        let mut session_tau = vec![vec![[0u8; 17]; p.t_thresh]; p.t_thresh];
        for (i_idx, st) in r1_states.iter().enumerate() {
            shake256_once(
                &[b"Thresh-SPDZ-Ri|", &base_rnd, &[st.party_id, i_idx as u8]],
                &mut session_r[i_idx],
            );
            let alpha_ri = gf2_136_mul_ct(&alpha_rec, &session_r[i_idx]);
            let mut acc_t = [0u8; 17];
            for j_idx in 0..(p.t_thresh - 1) {
                shake256_once(
                    &[b"Thresh-SPDZ-Tau|", &base_rnd, &[i_idx as u8, j_idx as u8]],
                    &mut session_tau[i_idx][j_idx],
                );
                xor_tag17(&mut acc_t, &session_tau[i_idx][j_idx]);
            }
            let mut last_t = alpha_ri;
            xor_tag17(&mut last_t, &acc_t);
            session_tau[i_idx][p.t_thresh - 1] = last_t;
        }

        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk[0..32]);
        let (a_packed, a_stride, k_free) = self.base_scheme.expand_minrank_right_a(&seed_h);
        let (at_packed, at_stride) =
            transpose_public_packed_bits(&a_packed, b.k_par, a_stride, k_free);
        let (m, n, r) = (b.m_dim, b.n_dim, b.r_rank);
        let mut w_flat = Vec::with_capacity(m * n);
        w_flat.extend_from_slice(chi_mat);
        w_flat.extend(f2_mat_mul_tags136_public(
            &at_packed, k_free, at_stride, b.k_par, chi_mat,
        ));

        let mut zero_a0 = vec![[0u8; 17]; p.t_thresh];
        let mut zero_a1 = vec![[0u8; 17]; p.t_thresh];
        for idx in 0..(p.t_thresh - 1) {
            shake256_once(&[b"Thresh-ZA0|", &base_rnd, &[idx as u8]], &mut zero_a0[idx]);
            shake256_once(&[b"Thresh-ZA1|", &base_rnd, &[idx as u8]], &mut zero_a1[idx]);
            let z0 = zero_a0[idx];
            let z1 = zero_a1[idx];
            xor_tag17(&mut zero_a0[p.t_thresh - 1], &z0);
            xor_tag17(&mut zero_a1[p.t_thresh - 1], &z1);
        }

        let mut v_s_tot = vec![[0u8; 17]; m * r];
        let mut v_r_tot = vec![[0u8; 17]; m * r];
        let mut r_tot = vec![[0u8; 17]; m * r];
        let mut s_tot = vec![0u8; m * r];

        let mut u_tilde_parts = Vec::with_capacity(p.t_thresh);
        let mut v_tilde_chk_parts = Vec::with_capacity(p.t_thresh);
        let mut u_star_parts = Vec::with_capacity(p.t_thresh);
        let mut v_star_parts = Vec::with_capacity(p.t_thresh);
        let mut lin_parts = Vec::with_capacity(p.t_thresh);
        let mut hat_v_parts = Vec::with_capacity(p.t_thresh);

        for (i_idx, st) in r1_states.iter().enumerate() {
            let mut u_chk_17 = [0u8; 17];
            let mut u_qs_17 = [0u8; 17];
            u_chk_17.copy_from_slice(&st.u0_p_bytes[b.wit_bytes()..b.wit_bytes() + 17]);
            u_qs_17.copy_from_slice(&st.u0_p_bytes[b.wit_bytes() + 17..b.wit_bytes() + 34]);
            u_tilde_parts.push(compute_u_tilde_ct(
                &h_chk_raw,
                main_len,
                &st.u0_p_bytes[..b.wit_bytes()],
                &u_chk_17,
                &u_qs_17,
            ));

            let v_wit_padded = &st.v_tags_p[..wp];
            let v_wit = &v_wit_padded[..wb];
            let v_pad = &v_wit_padded[wb..];
            let v_chk = &st.v_tags_p[wp..wp + 136];
            let v_qs = &st.v_tags_p[wp + 136..];
            let mut v_main = Vec::with_capacity(main_len);
            v_main.extend_from_slice(v_wit_padded);
            v_main.extend_from_slice(v_qs);
            let mut vt_chk =
                f2_mat_mul_tags136_public(&h_chk_raw, 136, main_bytes, main_len, &v_main);
            for k_i in 0..136 {
                xor_tag17(&mut vt_chk[k_i], &v_chk[k_i]);
            }
            v_tilde_chk_parts.push(vt_chk);
            u_star_parts.push(u_qs_17);
            v_star_parts.push(tag_bits136_to_field_ct(v_qs));

            let mut hat_vi = session_r[i_idx];
            for c in 0..wb {
                xor_tag17(&mut hat_vi, &gf2_136_mul_ct(&spdz_r[c], &v_wit[c]));
            }
            hat_v_parts.push(hat_vi);

            let v_s_p = &v_wit[..m * r];
            let v_cp_p = &v_wit[m * r..];
            let mut lin_p = [0u8; 17];
            for r_i in 0..m {
                let w_row = &w_flat[r_i * n..(r_i + 1) * n];
                let w_left = &w_row[..r];
                let w_right = &w_row[r..];
                for a in 0..r {
                    let idx_ra = r_i * r + a;
                    xor_tag17(&mut v_s_tot[idx_ra], &v_s_p[idx_ra]);
                    s_tot[idx_ra] ^= st.s_p_bits[idx_ra];
                    xor_tag17(&mut lin_p, &gf2_136_mul_ct(&w_left[a], &v_s_p[idx_ra]));
                    for j in 0..(n - r) {
                        let cp_m = ct_bit_to_mask_u8(st.cp_p_bits[a * (n - r) + j]);
                        xor_tag17_masked(&mut r_tot[idx_ra], &w_right[j], cp_m);
                        xor_tag17(
                            &mut v_r_tot[idx_ra],
                            &gf2_136_mul_ct(&w_right[j], &v_cp_p[a * (n - r) + j]),
                        );
                    }
                }
            }
            for pad_i in 0..b.pad_zero_bits() {
                xor_tag17(&mut lin_p, &gf2_136_mul_ct(&chi_pad[pad_i], &v_pad[pad_i]));
            }
            lin_parts.push(lin_p);
        }

        let mut a0_tot = [0u8; 17];
        let mut a1_tot_quad = [0u8; 17];
        for idx_ra in 0..(m * r) {
            xor_tag17(&mut a0_tot, &gf2_136_mul_ct(&v_s_tot[idx_ra], &v_r_tot[idx_ra]));
            xor_tag17(&mut a1_tot_quad, &gf2_136_mul_ct(&v_s_tot[idx_ra], &r_tot[idx_ra]));
            xor_tag17_masked(
                &mut a1_tot_quad,
                &v_r_tot[idx_ra],
                ct_bit_to_mask_u8(s_tot[idx_ra]),
            );
        }

        let mut partial_shares = Vec::with_capacity(p.t_thresh);
        let mut u_tilde_agg = [0u8; 17];
        let mut a1_agg = [0u8; 17];
        let mut a0_agg = [0u8; 17];
        let mut v_tilde_chk_agg = vec![[0u8; 17]; 136];

        for (idx, st) in r1_states.iter().enumerate() {
            let mut a0_p = v_star_parts[idx];
            xor_tag17(&mut a0_p, &zero_a0[idx]);
            if idx == 0 {
                xor_tag17(&mut a0_p, &a0_tot);
            }
            let mut a1_p = u_star_parts[idx];
            xor_tag17(&mut a1_p, &lin_parts[idx]);
            xor_tag17(&mut a1_p, &zero_a1[idx]);
            if idx == 0 {
                xor_tag17(&mut a1_p, &a1_tot_quad);
            }
            let mut ps = PartialSignShare {
                party_id: st.party_id,
                u_tilde_p: u_tilde_parts[idx],
                a1_tilde_p: a1_p,
                a0_tilde_p: a0_p,
                v_tilde_chk_p: v_tilde_chk_parts[idx].clone(),
                hat_v_p: hat_v_parts[idx],
            };
            if corrupt_hook == Some((st.party_id, CorruptAttackKind::CorruptR2Vole)) {
                ps.u_tilde_p[0] ^= 0x04;
            }
            xor_tag17(&mut u_tilde_agg, &ps.u_tilde_p);
            xor_tag17(&mut a1_agg, &ps.a1_tilde_p);
            xor_tag17(&mut a0_agg, &ps.a0_tilde_p);
            for k_i in 0..136 {
                xor_tag17(&mut v_tilde_chk_agg[k_i], &ps.v_tilde_chk_p[k_i]);
            }
            partial_shares.push(ps);
        }

        let mut hv_xof = Shake256::new();
        hv_xof.absorb(b"InkPool-RV-Hv|");
        for row in &v_tilde_chk_agg {
            hv_xof.absorb(row);
        }
        hv_xof.absorb(&a0_agg);
        let mut h_v = [0u8; 32];
        hv_xof.squeeze(&mut h_v);

        let c_2 = shake256_32(&[b"ThreshInkPool-Ch2|", &h_1, &u_tilde_agg, &a1_agg, &h_v]);

        let n_leaves = b.btree_leaves();
        let (nonce, punctures, delta_17, expected_cov) =
            grind_pow_and_deltas_4x(&c_2, b.tau, b.k_depth, b.w_grind, n_leaves, b.t_open);

        let mut party_blobs = Vec::with_capacity(p.t_thresh * p.per_party_btree_bytes());
        let mut q_raw_per_party = Vec::with_capacity(p.t_thresh);
        let mut r3_cheaters = Vec::new();

        for ((m1, st), ps) in r1_msgs.iter().zip(r1_states.iter()).zip(partial_shares.iter()) {
            let cover_p = extract_complete_btree_cover(&st.tree_p, n_leaves, &punctures);
            let mut cover_bytes_p = pack_fixed_btree_cover(&cover_p, b.t_open);
            let mut unopened_p = Vec::with_capacity(b.tau * 32);
            for &pos in &punctures {
                unopened_p.extend_from_slice(&st.coms_p[pos as usize]);
            }
            if corrupt_hook == Some((st.party_id, CorruptAttackKind::CorruptR3Btree)) {
                cover_bytes_p[0] ^= 0x80;
            }

            match self.verify_single_party_opening(
                &salt_joint,
                m1,
                ps,
                &cover_bytes_p,
                &unopened_p,
                &punctures,
                &delta_17,
                expected_cov,
                &h_chk_raw,
            ) {
                Some(qr) => q_raw_per_party.push(qr),
                None => {
                    r3_cheaters.push(st.party_id);
                    q_raw_per_party.push(Vec::new());
                }
            }
            party_blobs.extend_from_slice(&cover_bytes_p);
            party_blobs.extend_from_slice(&unopened_p);
        }

        if !r3_cheaters.is_empty() {
            return (None, r3_cheaters);
        }

        let mut sig = Vec::with_capacity(p.sig_bytes());
        sig.extend_from_slice(&signer_ids);
        sig.extend_from_slice(&salt_joint);
        sig.extend_from_slice(&nonce.to_le_bytes());
        sig.extend_from_slice(&c_2);
        sig.extend_from_slice(&d0_agg);
        sig.extend_from_slice(&u_tilde_agg);
        sig.extend_from_slice(&a1_agg);
        sig.extend_from_slice(&c_corrs_agg);
        sig.extend_from_slice(&party_blobs);
        debug_assert_eq!(sig.len(), p.sig_bytes());

        if !self.verify(pk, message, &sig) {
            let blamed = self.spdz_vole_blame_attribution(
                &r1_msgs,
                &r1_states,
                &partial_shares,
                &q_raw_per_party,
                &spdz_r,
                &session_tau,
                &delta_17,
            );
            return (None, blamed);
        }
        (Some(sig), Vec::new())
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_single_party_opening(
        &self,
        salt_joint: &[u8; 16],
        m1: &Round1CommitMsg,
        ps: &PartialSignShare,
        cover_raw: &[u8],
        unopened_raw: &[u8],
        punctures: &[u32],
        delta_17: &[u8; 17],
        expected_cov: usize,
        h_chk_raw: &[u8],
    ) -> Option<Vec<[u8; 17]>> {
        let b = &self.params.base;
        let n_leaves = b.btree_leaves();
        let cover = unpack_fixed_btree_cover(cover_raw, expected_cov, b.t_open)?;
        let rec_leaves = reconstruct_complete_btree_leaves(
            BTREE_DOMAIN,
            salt_joint,
            m1.party_id as u16,
            n_leaves,
            punctures,
            &cover,
        )?;

        let mut com_dom = Vec::with_capacity(19);
        com_dom.extend_from_slice(b"ThreshInkPool-Com|");
        com_dom.push(m1.party_id);
        let mut u_all = vec![0u8; n_leaves * b.ell_bytes()];
        let h_com_hat = reconstruct_leaves_into_u_buf(
            &com_dom,
            salt_joint,
            &rec_leaves,
            unopened_raw,
            punctures,
            b.ell_bytes(),
            &mut u_all,
        )?;
        if ct_eq_u8_slice(&m1.h_com_p, &h_com_hat) != 0xFF {
            return None;
        }

        let q_raw_p = compute_q_raw_from_u_grid(
            &u_all,
            punctures,
            &m1.c_corrs_p,
            b.tau,
            b.k_depth,
            b.ell_bytes(),
        );
        let wp = b.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let mut q_main = Vec::with_capacity(main_len);
        q_main.extend_from_slice(&q_raw_p[..wp]);
        q_main.extend_from_slice(&q_raw_p[wp + 136..]);

        let mut v_chk_hat = f2_mat_mul_tags136_public(h_chk_raw, 136, main_bytes, main_len, &q_main);
        for r_i in 0..136 {
            xor_tag17(&mut v_chk_hat[r_i], &q_raw_p[wp + r_i]);
            if ((ps.u_tilde_p[r_i >> 3] >> (r_i & 7)) & 1) != 0 {
                xor_tag17(&mut v_chk_hat[r_i], delta_17);
            }
        }
        for r_i in 0..136 {
            if ct_eq_u8_slice(&ps.v_tilde_chk_p[r_i], &v_chk_hat[r_i]) != 0xFF {
                return None;
            }
        }
        Some(q_raw_p)
    }

    #[allow(clippy::too_many_arguments)]
    fn spdz_vole_blame_attribution(
        &self,
        r1_msgs: &[Round1CommitMsg],
        r1_states: &[Round1PrivateState],
        partial_shares: &[PartialSignShare],
        q_raw_per_party: &[Vec<[u8; 17]>],
        spdz_r: &[[u8; 17]],
        session_tau: &[Vec<[u8; 17]>],
        delta_17: &[u8; 17],
    ) -> Vec<u8> {
        let wb = self.params.base.wit_bits();
        let mut cheaters = Vec::new();
        for (i_idx, ((m1, ps), q_raw_i)) in r1_msgs
            .iter()
            .zip(partial_shares.iter())
            .zip(q_raw_per_party.iter())
            .enumerate()
        {
            let mut q_i_lin = [0u8; 17];
            let mut d_i = [0u8; 17];
            for c in 0..wb {
                xor_tag17(&mut q_i_lin, &gf2_136_mul_ct(&spdz_r[c], &q_raw_i[c]));
                if ((m1.d0_p[c >> 3] >> (c & 7)) & 1) != 0 {
                    xor_tag17(&mut d_i, &spdz_r[c]);
                }
            }
            let mut term_i = q_i_lin;
            xor_tag17(&mut term_i, &gf2_136_mul_ct(&d_i, delta_17));
            xor_tag17(&mut term_i, &ps.hat_v_p);

            let mut c_sum = [0u8; 17];
            for (j_idx, st_j) in r1_states.iter().enumerate() {
                let (_, m_ij_mat) = st_j
                    .mac_shares_s
                    .iter()
                    .find(|(tid, _)| *tid == m1.party_id)
                    .unwrap();
                let mut m_i_j = [0u8; 17];
                for c in 0..wb {
                    xor_tag17(&mut m_i_j, &gf2_136_mul_ct(&spdz_r[c], &m_ij_mat[c]));
                }
                let mut c_ij = gf2_136_mul_ct(&st_j.alpha_j_s, &term_i);
                xor_tag17(&mut c_ij, &gf2_136_mul_ct(&m_i_j, delta_17));
                xor_tag17(&mut c_ij, &session_tau[i_idx][j_idx]);
                xor_tag17(&mut c_sum, &c_ij);
            }
            if c_sum.iter().any(|&v| v != 0) {
                cheaters.push(m1.party_id);
            }
        }
        cheaters
    }

    pub fn verify(&self, pk: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let p = &self.params;
        let b = &p.base;
        if pk.len() != p.pk_bytes() || signature.len() != p.sig_bytes() {
            return false;
        }
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk[0..32]);
        let y_raw = &pk[32..];
        let rem_syn = b.syn_bits() & 7;
        if rem_syn != 0 && (y_raw[y_raw.len() - 1] & !((1u8 << rem_syn) - 1)) != 0 {
            return false;
        }

        let mut off = 0usize;
        let signer_ids = &signature[off..off + p.t_thresh];
        off += p.t_thresh;
        for w in signer_ids.windows(2) {
            if w[0] >= w[1] {
                return false;
            }
        }
        if signer_ids.iter().any(|&pid| pid == 0 || (pid as usize) > p.n_parties) {
            return false;
        }

        let mut salt_joint = [0u8; 16];
        salt_joint.copy_from_slice(&signature[off..off + 16]);
        off += 16;
        let nonce = u32::from_le_bytes(signature[off..off + 4].try_into().unwrap());
        off += 4;
        let mut c_2 = [0u8; 32];
        c_2.copy_from_slice(&signature[off..off + 32]);
        off += 32;
        let d0_agg = &signature[off..off + b.wit_bytes()];
        off += b.wit_bytes();
        let mut u_tilde_agg = [0u8; 17];
        u_tilde_agg.copy_from_slice(&signature[off..off + 17]);
        off += 17;
        let mut a1_agg = [0u8; 17];
        a1_agg.copy_from_slice(&signature[off..off + 17]);
        off += 17;
        let c_corrs_len = (b.tau - 1) * b.ell_bytes();
        let c_corrs_agg = &signature[off..off + c_corrs_len];
        off += c_corrs_len;
        let trees_blob = &signature[off..];

        let n_leaves = b.btree_leaves();
        let Some((punctures, delta_17, expected_cov)) =
            check_single_pow_and_deltas(&c_2, nonce, b.tau, b.k_depth, b.w_grind, n_leaves, b.t_open)
        else {
            return false;
        };

        let per_p = p.per_party_btree_bytes();
        let mut u_sum_all = vec![0u8; n_leaves * b.ell_bytes()];
        let mut hcom_concat = Vec::with_capacity(p.t_thresh * 32);

        for (idx, &pid) in signer_ids.iter().enumerate() {
            let p_slice = &trees_blob[idx * per_p..(idx + 1) * per_p];
            let cov_raw = &p_slice[..b.t_open * 16];
            let unop_raw = &p_slice[b.t_open * 16..];
            let Some(cover) = unpack_fixed_btree_cover(cov_raw, expected_cov, b.t_open) else {
                return false;
            };
            let Some(rec_leaves) = reconstruct_complete_btree_leaves(
                BTREE_DOMAIN,
                &salt_joint,
                pid as u16,
                n_leaves,
                &punctures,
                &cover,
            ) else {
                return false;
            };

            let mut com_dom = Vec::with_capacity(19);
            com_dom.extend_from_slice(b"ThreshInkPool-Com|");
            com_dom.push(pid);
            let Some(h_com_p) = reconstruct_leaves_into_u_buf(
                &com_dom,
                &salt_joint,
                &rec_leaves,
                unop_raw,
                &punctures,
                b.ell_bytes(),
                &mut u_sum_all,
            ) else {
                return false;
            };
            hcom_concat.extend_from_slice(&h_com_p);
        }

        let h_com_joint = shake256_32(&[b"Thresh-Hcom|", &hcom_concat]);
        let tr = shake256_32(&[b"ThreshInkPool-PK|", pk]);
        let h_1 = shake256_32(&[
            b"ThreshInkPool-Ch1|",
            &tr,
            signer_ids,
            message,
            &salt_joint,
            &h_com_joint,
            d0_agg,
            c_corrs_agg,
        ]);

        let q_raw = compute_q_raw_from_u_grid(
            &u_sum_all,
            &punctures,
            c_corrs_agg,
            b.tau,
            b.k_depth,
            b.ell_bytes(),
        );

        let wp = b.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 136 * main_bytes];
        shake128_once(&[b"InkPool-RV-Hchk|", &h_1], &mut h_chk_raw);

        let total_chi = b.syn_bits() + b.pad_zero_bits();
        let mut chi_raw = vec![0u8; total_chi * 17];
        shake256_once(&[b"InkPool-RV-Chi|", &h_1], &mut chi_raw);
        let chi_all: Vec<[u8; 17]> = chi_raw
            .chunks_exact(17)
            .map(|c| c.try_into().unwrap())
            .collect();
        let chi_mat = &chi_all[..b.syn_bits()];
        let chi_pad = &chi_all[b.syn_bits()..];

        let q_raw_wit_padded = &q_raw[..wp];
        let q_chk = &q_raw[wp..wp + 136];
        let q_qs = &q_raw[wp + 136..];
        let mut q_raw_main = Vec::with_capacity(main_len);
        q_raw_main.extend_from_slice(q_raw_wit_padded);
        q_raw_main.extend_from_slice(q_qs);

        let mut v_tilde_chk_hat =
            f2_mat_mul_tags136_public(&h_chk_raw, 136, main_bytes, main_len, &q_raw_main);
        for r_i in 0..136 {
            xor_tag17(&mut v_tilde_chk_hat[r_i], &q_chk[r_i]);
            if ((u_tilde_agg[r_i >> 3] >> (r_i & 7)) & 1) != 0 {
                xor_tag17(&mut v_tilde_chk_hat[r_i], &delta_17);
            }
        }

        let mut q_wit_padded = q_raw_wit_padded.to_vec();
        for bit_i in 0..wp {
            if ((d0_agg[bit_i >> 3] >> (bit_i & 7)) & 1) != 0 {
                xor_tag17(&mut q_wit_padded[bit_i], &delta_17);
            }
        }
        let q_wit = &q_wit_padded[..b.wit_bits()];
        let q_pad = &q_wit_padded[b.wit_bits()..];

        let mut y_chi = [0u8; 17];
        for bit_i in 0..b.syn_bits() {
            if ((y_raw[bit_i >> 3] >> (bit_i & 7)) & 1) != 0 {
                xor_tag17(&mut y_chi, &chi_mat[bit_i]);
            }
        }

        let (m, n, r) = (b.m_dim, b.n_dim, b.r_rank);
        let (a_packed, a_stride, k_free) = self.base_scheme.expand_minrank_right_a(&seed_h);
        let (at_packed, at_stride) =
            transpose_public_packed_bits(&a_packed, b.k_par, a_stride, k_free);
        let mut w_flat = Vec::with_capacity(m * n);
        w_flat.extend_from_slice(chi_mat);
        w_flat.extend(f2_mat_mul_tags136_public(
            &at_packed, k_free, at_stride, b.k_par, chi_mat,
        ));

        let q_s = &q_wit[..m * r];
        let q_cp = &q_wit[m * r..];
        let mut quad_sum = [0u8; 17];
        let mut lin_sum = [0u8; 17];

        for r_i in 0..m {
            let w_row = &w_flat[r_i * n..(r_i + 1) * n];
            let w_left = &w_row[..r];
            let w_right = &w_row[r..];
            for a in 0..r {
                let qs_ia = q_s[r_i * r + a];
                let mut q_r = [0u8; 17];
                for j in 0..(n - r) {
                    xor_tag17(
                        &mut q_r,
                        &gf2_136_mul_ct(&w_right[j], &q_cp[a * (n - r) + j]),
                    );
                }
                xor_tag17(&mut quad_sum, &gf2_136_mul_ct(&qs_ia, &q_r));
                xor_tag17(&mut lin_sum, &gf2_136_mul_ct(&w_left[a], &qs_ia));
            }
        }
        for pad_i in 0..b.pad_zero_bits() {
            xor_tag17(&mut lin_sum, &gf2_136_mul_ct(&chi_pad[pad_i], &q_pad[pad_i]));
        }

        let y_delta = gf2_136_mul_ct(&y_chi, &delta_17);
        let mut lin_xor_yd = lin_sum;
        xor_tag17(&mut lin_xor_yd, &y_delta);
        let mut b_rel = quad_sum;
        xor_tag17(&mut b_rel, &gf2_136_mul_ct(&delta_17, &lin_xor_yd));

        let q_star = tag_bits136_to_field_ct(q_qs);
        let mut a0_hat = q_star;
        xor_tag17(&mut a0_hat, &b_rel);
        xor_tag17(&mut a0_hat, &gf2_136_mul_ct(&a1_agg, &delta_17));

        let mut hv_xof = Shake256::new();
        hv_xof.absorb(b"InkPool-RV-Hv|");
        for row in &v_tilde_chk_hat {
            hv_xof.absorb(row);
        }
        hv_xof.absorb(&a0_hat);
        let mut h_v_hat = [0u8; 32];
        hv_xof.squeeze(&mut h_v_hat);

        let c_2_hat = shake256_32(&[b"ThreshInkPool-Ch2|", &h_1, &u_tilde_agg, &a1_agg, &h_v_hat]);
        ct_eq_u8_slice(&c_2, &c_2_hat) == 0xFF
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_threshold_inkpool_toy_subsets_and_spdz_cheater_attribution() {
        let th = ThresholdInkPoolSign::new(THRESHOLD_INKPOOL_TOY);
        let (pk, shares) = th.keygen_with_seed(b"thresh-toy-kg");
        assert_eq!(pk.len(), 40);
        let msg = b"zero-abort-threshold-spdz-test";

        let quorum = vec![shares[0].clone(), shares[2].clone(), shares[4].clone()];
        let (sig_opt, ch) = th.sign_distributed_with_seed(&pk, &quorum, msg, b"sess-1", None);
        let sig = sig_opt.unwrap();
        assert!(ch.is_empty());
        assert_eq!(sig.len(), 2131);
        assert!(th.verify(&pk, msg, &sig));

        for kind in [
            CorruptAttackKind::CorruptR1Share,
            CorruptAttackKind::CorruptD0,
            CorruptAttackKind::CorruptR2Vole,
            CorruptAttackKind::CorruptR3Btree,
        ] {
            let (bad_sig, blamed) = th.sign_distributed_with_seed(
                &pk,
                &quorum,
                msg,
                b"sess-attack",
                Some((3, kind)),
            );
            assert!(bad_sig.is_none());
            assert_eq!(blamed, vec![3], "Failed attribution on {:?}", kind);
        }
    }
}
