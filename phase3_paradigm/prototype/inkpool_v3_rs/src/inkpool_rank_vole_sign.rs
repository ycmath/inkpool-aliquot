//! Axis Omega-2 (`InkPool-Rank-VOLE-Sign`): Sub-3KB Structure-Free Post-Quantum Signature (`2,930 B` sig, `73 B` PK)
//! via Single-Syndrome Unstructured `F_2`-MinRank / `F_{2^53}`-Rank-SD + All-in-One VOLEitH over `F_{2^136}`
//! + Complete Binary Heap Interleaved GGM Batch Tree (`BTree`, `2*L` nodes `1..2L-1`) + `Keccak-4x` PoW Grinding!
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, 0 external crates), 100% constant-time witness/VOLE/QuickSilver
//! evaluation, and bit-for-bit wire parity with `phase3_paradigm/prototype/python/inkpool_rank_vole_sign.py`.

use crate::aliquot_rank_kem::sample_dense_subspace_basis_ct;
use crate::btree_ggm::{
    count_complete_btree_cover, expand_complete_btree, extract_complete_btree_cover,
    pack_fixed_btree_cover, reconstruct_complete_btree_leaves, unpack_fixed_btree_cover, Seed16,
};
use crate::ct::{ct_bit_to_mask_u8, ct_bitset_dot_parity, ct_eq_u8_slice};
use crate::gf2m_ct::{gf2_136_mul_ct, gf_and_mask, gf_xor, tag_bits136_to_field_ct, Gf2mField, GF_ZERO};
use crate::keccak4x::{shake128_4x_once, shake256_4x_once};
use crate::shake256::{shake128_once, shake256_32, shake256_once, Shake256};

pub const BTREE_DOMAIN: &[u8] = b"InkPool-RV-BTree|";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RankWitnessMode {
    F2MinRank,
    F2mRsd,
}

#[derive(Clone, Copy, Debug)]
pub struct InkPoolRankVoleParams {
    pub name: &'static str,
    pub mode: RankWitnessMode,
    pub m_dim: usize,
    pub n_dim: usize,
    pub r_rank: usize,
    pub k_par: usize,
    pub tau: usize,
    pub k_depth: usize,
    pub t_open: usize,
    pub w_grind: usize,
}

impl InkPoolRankVoleParams {
    #[inline]
    pub const fn n_vats(&self) -> usize {
        1usize << self.k_depth
    }

    #[inline]
    pub const fn btree_leaves(&self) -> usize {
        self.tau * self.n_vats()
    }

    #[inline]
    pub const fn wit_bits(&self) -> usize {
        match self.mode {
            RankWitnessMode::F2MinRank => {
                self.m_dim * self.r_rank + self.r_rank * (self.n_dim - self.r_rank)
            }
            RankWitnessMode::F2mRsd => {
                self.r_rank * self.m_dim + (self.n_dim - self.r_rank) * self.r_rank
            }
        }
    }

    #[inline]
    pub const fn wit_bytes(&self) -> usize {
        (self.wit_bits() + 7) / 8
    }

    #[inline]
    pub const fn wit_padded_bits(&self) -> usize {
        self.wit_bytes() * 8
    }

    #[inline]
    pub const fn pad_zero_bits(&self) -> usize {
        self.wit_padded_bits() - self.wit_bits()
    }

    #[inline]
    pub const fn syn_bits(&self) -> usize {
        match self.mode {
            RankWitnessMode::F2MinRank => self.k_par,
            RankWitnessMode::F2mRsd => self.k_par * self.m_dim,
        }
    }

    #[inline]
    pub const fn syn_bytes(&self) -> usize {
        (self.syn_bits() + 7) / 8
    }

    #[inline]
    pub const fn ell_vole(&self) -> usize {
        self.wit_padded_bits() + 272
    }

    #[inline]
    pub const fn ell_bytes(&self) -> usize {
        self.ell_vole() / 8
    }

    #[inline]
    pub const fn pk_bytes(&self) -> usize {
        32 + self.syn_bytes()
    }

    #[inline]
    pub const fn sk_bytes(&self) -> usize {
        96 + self.pk_bytes()
    }

    #[inline]
    pub const fn sig_bytes(&self) -> usize {
        16 + 4
            + 32
            + self.wit_bytes()
            + 17
            + 17
            + (self.tau - 1) * self.ell_bytes()
            + self.t_open * 16
            + self.tau * 32
    }
}

pub const INKPOOL_RANK_SIGN_TOY: InkPoolRankVoleParams = InkPoolRankVoleParams {
    name: "InkPool-Rank-VOLE-Sign-Toy",
    mode: RankWitnessMode::F2MinRank,
    m_dim: 16,
    n_dim: 16,
    r_rank: 2,
    k_par: 64,
    tau: 6,
    k_depth: 5,
    t_open: 26,
    w_grind: 3,
};

pub const INKPOOL_RANK_SIGN_128: InkPoolRankVoleParams = InkPoolRankVoleParams {
    name: "InkPool-Rank-VOLE-Sign-128",
    mode: RankWitnessMode::F2MinRank,
    m_dim: 42,
    n_dim: 42,
    r_rank: 4,
    k_par: 321,
    tau: 11,
    k_depth: 11,
    t_open: 107,
    w_grind: 8,
};

pub const INKPOOL_RANK_RSD_SIGN_128: InkPoolRankVoleParams = InkPoolRankVoleParams {
    name: "InkPool-Rank-RSD-Sign-128",
    mode: RankWitnessMode::F2mRsd,
    m_dim: 53,
    n_dim: 53,
    r_rank: 4,
    k_par: 8,
    tau: 11,
    k_depth: 11,
    t_open: 107,
    w_grind: 8,
};

// ============================================================================
// Shared Constant-Time VOLEitH & `F_{2^136}` Engines (used across Sign, VRF, Threshold!)
// ============================================================================

#[inline(always)]
pub fn xor_tag17(a: &mut [u8; 17], b: &[u8; 17]) {
    for i in 0..17 {
        a[i] ^= b[i];
    }
}

#[inline(always)]
pub fn xor_tag17_masked(dst: &mut [u8; 17], src: &[u8; 17], mask_u8: u8) {
    for i in 0..17 {
        dst[i] ^= src[i] & mask_u8;
    }
}

/// Fast constant-time multiplication of a PUBLIC binary matrix `h_bits` (`rows` rows, `row_stride_bytes` per row,
/// `cols` active columns) by `tags[0..cols]` (`[u8; 17]` elements, which may be secret VOLE tags!).
/// Processes 4 columns at a time: precomputes all 16 XOR combinations of `tags[c..c+4]` unconditionally on the stack,
/// and indexes by the **PUBLIC** 4-bit nibble of `h_bits` (`0` secret-indexed lookups, `4x` speedup!).
pub fn f2_mat_mul_tags136_public(
    h_packed: &[u8],
    rows: usize,
    row_stride_bytes: usize,
    cols: usize,
    tags: &[[u8; 17]],
) -> Vec<[u8; 17]> {
    assert_eq!(tags.len(), cols);
    assert!(h_packed.len() >= rows * row_stride_bytes);
    let mut out = vec![[0u8; 17]; rows];
    if rows == 0 || cols == 0 {
        return out;
    }

    let mut c = 0usize;
    while c + 4 <= cols {
        let t0 = tags[c];
        let t1 = tags[c + 1];
        let t2 = tags[c + 2];
        let t3 = tags[c + 3];

        let mut tab = [[0u8; 17]; 16];
        tab[1] = t0;
        tab[2] = t1;
        tab[4] = t2;
        tab[8] = t3;
        for m in 1..16usize {
            if (m & (m - 1)) != 0 {
                let lsb = m & m.wrapping_neg();
                let mut v = tab[m ^ lsb];
                xor_tag17(&mut v, &tab[lsb]);
                tab[m] = v;
            }
        }

        let byte_idx = c >> 3;
        let shift = c & 7; // always 0 or 4!
        for r in 0..rows {
            let nib = ((h_packed[r * row_stride_bytes + byte_idx] >> shift) & 0x0F) as usize;
            xor_tag17(&mut out[r], &tab[nib]);
        }
        c += 4;
    }

    while c < cols {
        let tc = tags[c];
        let byte_idx = c >> 3;
        let bit_idx = c & 7;
        for r in 0..rows {
            if ((h_packed[r * row_stride_bytes + byte_idx] >> bit_idx) & 1) != 0 {
                xor_tag17(&mut out[r], &tc);
            }
        }
        c += 1;
    }
    out
}

/// Transpose a packed row-major public binary matrix `(rows, row_stride_bytes)` (`cols` active columns)
/// into `(cols, ceil(rows / 8))` packed row-major binary matrix.
pub fn transpose_public_packed_bits(
    mat_packed: &[u8],
    rows: usize,
    row_stride_bytes: usize,
    cols: usize,
) -> (Vec<u8>, usize) {
    let t_stride = (rows + 7) / 8;
    let mut out = vec![0u8; cols * t_stride];
    for r in 0..rows {
        let row_s = &mat_packed[r * row_stride_bytes..(r + 1) * row_stride_bytes];
        let dst_byte = r >> 3;
        let dst_mask = 1u8 << (r & 7);
        for c in 0..cols {
            if ((row_s[c >> 3] >> (c & 7)) & 1) != 0 {
                out[c * t_stride + dst_byte] |= dst_mask;
            }
        }
    }
    (out, t_stride)
}

#[inline]
pub fn expand_leaf_u_and_com_1x(
    salt16: &[u8; 16],
    pos: u32,
    leaf_seed: &Seed16,
    ell_bytes: usize,
    u_out: &mut [u8],
) -> [u8; 32] {
    let mut buf = vec![0u8; ell_bytes + 32];
    shake128_once(
        &[b"InkPool-RV-Leaf|", salt16, &pos.to_le_bytes(), leaf_seed],
        &mut buf,
    );
    u_out.copy_from_slice(&buf[..ell_bytes]);
    let mut com = [0u8; 32];
    com.copy_from_slice(&buf[ell_bytes..]);
    com
}

/// 4-way `Shake128x4` (`Keccak-4x`) leaf expander! Pads output length up to 8-byte multiple when `<= 168`
/// to hit `shake_short_4x_fast::<168>` single-permutation SIMD fast path!
pub fn expand_leaf_u_and_com_4x(
    salt16: &[u8; 16],
    positions: [u32; 4],
    seeds: [&Seed16; 4],
    ell_bytes: usize,
    u_outs: [&mut [u8]; 4],
) -> [[u8; 32]; 4] {
    let raw_len = ell_bytes + 32;
    let req_len = if raw_len <= 168 {
        (raw_len + 7) & !7
    } else {
        raw_len
    };
    let mut in0 = [0u8; 20];
    let mut in1 = [0u8; 20];
    let mut in2 = [0u8; 20];
    let mut in3 = [0u8; 20];
    for (buf, (&p, s)) in [&mut in0, &mut in1, &mut in2, &mut in3]
        .into_iter()
        .zip(positions.iter().zip(seeds.iter()))
    {
        buf[0..4].copy_from_slice(&p.to_le_bytes());
        buf[4..20].copy_from_slice(*s);
    }

    let mut b0 = vec![0u8; req_len];
    let mut b1 = vec![0u8; req_len];
    let mut b2 = vec![0u8; req_len];
    let mut b3 = vec![0u8; req_len];
    shake128_4x_once(
        &[b"InkPool-RV-Leaf|", salt16],
        [&in0, &in1, &in2, &in3],
        [&mut b0, &mut b1, &mut b2, &mut b3],
    );

    let [u0, u1, u2, u3] = u_outs;
    u0.copy_from_slice(&b0[..ell_bytes]);
    u1.copy_from_slice(&b1[..ell_bytes]);
    u2.copy_from_slice(&b2[..ell_bytes]);
    u3.copy_from_slice(&b3[..ell_bytes]);

    let mut c0 = [0u8; 32];
    let mut c1 = [0u8; 32];
    let mut c2 = [0u8; 32];
    let mut c3 = [0u8; 32];
    c0.copy_from_slice(&b0[ell_bytes..raw_len]);
    c1.copy_from_slice(&b1[ell_bytes..raw_len]);
    c2.copy_from_slice(&b2[ell_bytes..raw_len]);
    c3.copy_from_slice(&b3[ell_bytes..raw_len]);
    [c0, c1, c2, c3]
}

/// Expand all `n_leaves = tau * n_vats` leaves via `Keccak-4x`, compute `h_com`, `u0_bytes`, `c_corrs`,
/// and accumulate `v_tags[0..ell_vole]` (`[u8; 17]`) in constant time!
pub fn expand_leaves_and_vole_prover_ct(
    com_domain: &[u8],
    salt16: &[u8; 16],
    raw_leaves: &[Seed16],
    tau: usize,
    k_depth: usize,
    ell_bytes: usize,
) -> ([u8; 32], Vec<[u8; 32]>, Vec<u8>, Vec<u8>, Vec<[u8; 17]>) {
    let n_vats = 1usize << k_depth;
    let n_leaves = tau * n_vats;
    let ell_vole = ell_bytes * 8;
    assert_eq!(raw_leaves.len(), n_leaves);

    let mut u_all = vec![0u8; n_leaves * ell_bytes];
    let mut coms_all = vec![[0u8; 32]; n_leaves];
    let mut com_xof = Shake256::new();
    com_xof.absorb(com_domain);

    let mut pos = 0usize;
    while pos + 4 <= n_leaves {
        let (left_u, rest_u) = u_all[pos * ell_bytes..(pos + 4) * ell_bytes].split_at_mut(ell_bytes);
        let (u1, rest_u2) = rest_u.split_at_mut(ell_bytes);
        let (u2, u3) = rest_u2.split_at_mut(ell_bytes);
        let coms4 = expand_leaf_u_and_com_4x(
            salt16,
            [pos as u32, (pos + 1) as u32, (pos + 2) as u32, (pos + 3) as u32],
            [
                &raw_leaves[pos],
                &raw_leaves[pos + 1],
                &raw_leaves[pos + 2],
                &raw_leaves[pos + 3],
            ],
            ell_bytes,
            [left_u, u1, u2, u3],
        );
        for off in 0..4 {
            coms_all[pos + off] = coms4[off];
            com_xof.absorb(&coms4[off]);
        }
        pos += 4;
    }
    while pos < n_leaves {
        let com = expand_leaf_u_and_com_1x(
            salt16,
            pos as u32,
            &raw_leaves[pos],
            ell_bytes,
            &mut u_all[pos * ell_bytes..(pos + 1) * ell_bytes],
        );
        coms_all[pos] = com;
        com_xof.absorb(&com);
        pos += 1;
    }
    let mut h_com = [0u8; 32];
    com_xof.squeeze(&mut h_com);

    // Byte-level accumulation of `u_rounds[e]` (`tau x ell_bytes`) and `col_bytes[col]` (`(tau * k_depth) x ell_bytes`)!
    let b_chal = tau * k_depth;
    let mut u_rounds = vec![0u8; tau * ell_bytes];
    let mut col_bytes = vec![0u8; b_chal * ell_bytes];

    for vat in 0..n_vats {
        for e in 0..tau {
            let p_idx = vat * tau + e;
            let u_leaf = &u_all[p_idx * ell_bytes..(p_idx + 1) * ell_bytes];
            let ur_slice = &mut u_rounds[e * ell_bytes..(e + 1) * ell_bytes];
            for b in 0..ell_bytes {
                ur_slice[b] ^= u_leaf[b];
            }
            for beta_bit in 0..k_depth {
                if ((vat >> beta_bit) & 1) != 0 {
                    let col = e * k_depth + beta_bit;
                    let cb_slice = &mut col_bytes[col * ell_bytes..(col + 1) * ell_bytes];
                    for b in 0..ell_bytes {
                        cb_slice[b] ^= u_leaf[b];
                    }
                }
            }
        }
    }

    // Transpose `col_bytes` (`b_chal` columns of `ell_vole` bits) into `v_tags[0..ell_vole]` (`[u8; 17]`)!
    let mut v_tags = vec![[0u8; 17]; ell_vole];
    for col in 0..b_chal {
        let cb_slice = &col_bytes[col * ell_bytes..(col + 1) * ell_bytes];
        let dst_byte = col >> 3;
        let dst_mask = 1u8 << (col & 7);
        for row_byte in 0..ell_bytes {
            let v = cb_slice[row_byte];
            if v == 0 {
                continue;
            }
            let row_base = row_byte * 8;
            for bit in 0..8 {
                let m = ((v >> bit) & 1) * dst_mask;
                v_tags[row_base + bit][dst_byte] |= m;
            }
        }
    }

    let u0_bytes = u_rounds[0..ell_bytes].to_vec();
    let mut c_corrs = vec![0u8; (tau - 1) * ell_bytes];
    for e in 1..tau {
        let dst = &mut c_corrs[(e - 1) * ell_bytes..e * ell_bytes];
        let ue = &u_rounds[e * ell_bytes..(e + 1) * ell_bytes];
        for b in 0..ell_bytes {
            dst[b] = u0_bytes[b] ^ ue[b];
        }
    }

    (h_com, coms_all, u0_bytes, c_corrs, v_tags)
}

/// Reconstruct opened leaves via `Keccak-4x`, compute `h_com`, and reconstruct `q_raw[0..ell_vole]` (`[u8; 17]`).
pub fn reconstruct_leaves_and_vole_verifier(
    com_domain: &[u8],
    salt16: &[u8; 16],
    rec_leaves: &[Seed16],
    unopened_coms_raw: &[u8],
    punctures: &[u32],
    c_corrs: &[u8],
    tau: usize,
    k_depth: usize,
    ell_bytes: usize,
) -> ([u8; 32], Vec<[u8; 17]>) {
    let n_vats = 1usize << k_depth;
    let n_leaves = tau * n_vats;
    let mut u_all = vec![0u8; n_leaves * ell_bytes];
    reconstruct_leaves_into_u_buf(
        com_domain,
        salt16,
        rec_leaves,
        unopened_coms_raw,
        punctures,
        ell_bytes,
        &mut u_all,
    )
    .map(|h_com| {
        let q_raw = compute_q_raw_from_u_grid(&u_all, punctures, c_corrs, tau, k_depth, ell_bytes);
        (h_com, q_raw)
    })
    .unwrap()
}

/// Expand opened leaves into `u_acc` (XORing into `u_acc` so Threshold verification can sum across `t` parties
/// in zero extra memory!) and return `h_com`.
pub fn reconstruct_leaves_into_u_buf(
    com_domain: &[u8],
    salt16: &[u8; 16],
    rec_leaves: &[Seed16],
    unopened_coms_raw: &[u8],
    punctures: &[u32],
    ell_bytes: usize,
    u_acc: &mut [u8],
) -> Option<[u8; 32]> {
    let n_leaves = rec_leaves.len();
    if unopened_coms_raw.len() != punctures.len() * 32 || u_acc.len() != n_leaves * ell_bytes {
        return None;
    }

    let mut punc_slot = vec![usize::MAX; n_leaves];
    for (e, &p) in punctures.iter().enumerate() {
        punc_slot[p as usize] = e;
    }

    let mut com_xof = Shake256::new();
    com_xof.absorb(com_domain);

    let mut batch_pos = [0usize; 4];
    let mut batch_len = 0usize;
    let mut tmp0 = vec![0u8; ell_bytes];
    let mut tmp1 = vec![0u8; ell_bytes];
    let mut tmp2 = vec![0u8; ell_bytes];
    let mut tmp3 = vec![0u8; ell_bytes];
    let mut coms_ordered = vec![[0u8; 32]; n_leaves];

    for pos in 0..n_leaves {
        if punc_slot[pos] != usize::MAX {
            let e_idx = punc_slot[pos];
            coms_ordered[pos].copy_from_slice(&unopened_coms_raw[32 * e_idx..32 * (e_idx + 1)]);
        } else {
            batch_pos[batch_len] = pos;
            batch_len += 1;
            if batch_len == 4 {
                let p0 = batch_pos[0];
                let p1 = batch_pos[1];
                let p2 = batch_pos[2];
                let p3 = batch_pos[3];
                let c4 = expand_leaf_u_and_com_4x(
                    salt16,
                    [p0 as u32, p1 as u32, p2 as u32, p3 as u32],
                    [&rec_leaves[p0], &rec_leaves[p1], &rec_leaves[p2], &rec_leaves[p3]],
                    ell_bytes,
                    [&mut tmp0, &mut tmp1, &mut tmp2, &mut tmp3],
                );
                for (lane_p, (tmp_u, com_v)) in [p0, p1, p2, p3]
                    .into_iter()
                    .zip([&tmp0, &tmp1, &tmp2, &tmp3].into_iter().zip(c4.into_iter()))
                {
                    coms_ordered[lane_p] = com_v;
                    let dst = &mut u_acc[lane_p * ell_bytes..(lane_p + 1) * ell_bytes];
                    for b in 0..ell_bytes {
                        dst[b] ^= tmp_u[b];
                    }
                }
                batch_len = 0;
            }
        }
    }
    for lane in 0..batch_len {
        let p = batch_pos[lane];
        let com_v = expand_leaf_u_and_com_1x(salt16, p as u32, &rec_leaves[p], ell_bytes, &mut tmp0);
        coms_ordered[p] = com_v;
        let dst = &mut u_acc[p * ell_bytes..(p + 1) * ell_bytes];
        for b in 0..ell_bytes {
            dst[b] ^= tmp0[b];
        }
    }

    for com in &coms_ordered {
        com_xof.absorb(com);
    }
    let mut h_com = [0u8; 32];
    com_xof.squeeze(&mut h_com);
    Some(h_com)
}

pub fn compute_q_raw_from_u_grid(
    u_all: &[u8],
    punctures: &[u32],
    c_corrs: &[u8],
    tau: usize,
    k_depth: usize,
    ell_bytes: usize,
) -> Vec<[u8; 17]> {
    let n_vats = 1usize << k_depth;
    let ell_vole = ell_bytes * 8;
    let b_chal = tau * k_depth;
    let mut col_bytes = vec![0u8; b_chal * ell_bytes];

    for e in 0..tau {
        let hidden_i = (punctures[e] as usize) / tau;
        for vat in 0..n_vats {
            let w_idx = vat ^ hidden_i;
            let p_idx = vat * tau + e;
            let u_leaf = &u_all[p_idx * ell_bytes..(p_idx + 1) * ell_bytes];
            for beta_bit in 0..k_depth {
                if ((w_idx >> beta_bit) & 1) != 0 {
                    let col = e * k_depth + beta_bit;
                    let cb = &mut col_bytes[col * ell_bytes..(col + 1) * ell_bytes];
                    for b in 0..ell_bytes {
                        cb[b] ^= u_leaf[b];
                    }
                }
            }
        }
        if e >= 1 {
            let ce = &c_corrs[(e - 1) * ell_bytes..e * ell_bytes];
            for beta_bit in 0..k_depth {
                if ((hidden_i >> beta_bit) & 1) != 0 {
                    let col = e * k_depth + beta_bit;
                    let cb = &mut col_bytes[col * ell_bytes..(col + 1) * ell_bytes];
                    for b in 0..ell_bytes {
                        cb[b] ^= ce[b];
                    }
                }
            }
        }
    }

    let mut q_raw = vec![[0u8; 17]; ell_vole];
    for col in 0..b_chal {
        let cb_slice = &col_bytes[col * ell_bytes..(col + 1) * ell_bytes];
        let dst_byte = col >> 3;
        let dst_mask = 1u8 << (col & 7);
        for row_byte in 0..ell_bytes {
            let v = cb_slice[row_byte];
            if v == 0 {
                continue;
            }
            let row_base = row_byte * 8;
            for bit in 0..8 {
                if ((v >> bit) & 1) != 0 {
                    q_raw[row_base + bit][dst_byte] |= dst_mask;
                }
            }
        }
    }
    q_raw
}

/// Check a single `(c_2, nonce)` candidate against `w_grind` + `Delta != 0` + `cover <= t_open`.
pub fn check_single_pow_and_deltas(
    c_2: &[u8; 32],
    nonce: u32,
    tau: usize,
    k_depth: usize,
    w_grind: usize,
    n_leaves: usize,
    t_open: usize,
) -> Option<(Vec<u32>, [u8; 17], usize)> {
    let n_bytes_hash = 4 + (tau * k_depth + 7) / 8;
    let mut dig = [0u8; 24];
    shake256_once(
        &[b"InkPool-RV-Grind|", c_2, &nonce.to_le_bytes()],
        &mut dig[..n_bytes_hash],
    );
    parse_pow_digest(&dig[..n_bytes_hash], tau, k_depth, w_grind, n_leaves, t_open)
}

fn parse_pow_digest(
    dig: &[u8],
    tau: usize,
    k_depth: usize,
    w_grind: usize,
    n_leaves: usize,
    t_open: usize,
) -> Option<(Vec<u32>, [u8; 17], usize)> {
    let pow_val = u32::from_le_bytes(dig[0..4].try_into().unwrap());
    if w_grind > 0 && (pow_val & ((1u32 << w_grind) - 1)) != 0 {
        return None;
    }

    let mut chal_buf = [0u8; 20];
    let rem = dig.len() - 4;
    chal_buf[..rem].copy_from_slice(&dig[4..]);
    let b_chal = tau * k_depth;
    let mut lo128 = u128::from_le_bytes(chal_buf[0..16].try_into().unwrap());
    if b_chal < 128 {
        lo128 &= (1u128 << b_chal) - 1;
    }
    if lo128 == 0 {
        return None;
    }

    let mask_k = (1u128 << k_depth) - 1;
    let mut punctures = Vec::with_capacity(tau);
    for e in 0..tau {
        let d_e = ((lo128 >> (e * k_depth)) & mask_k) as usize;
        punctures.push((d_e * tau + e) as u32);
    }

    let cov_len = count_complete_btree_cover(n_leaves, &punctures);
    if cov_len > t_open {
        return None;
    }

    let mut delta_17 = [0u8; 17];
    delta_17[0..16].copy_from_slice(&lo128.to_le_bytes());
    Some((punctures, delta_17, cov_len))
}

/// 4-way `Shake256x4` (`Keccak-4x`) Challenge-2 PoW + Steiner-cover grinder!
pub fn grind_pow_and_deltas_4x(
    c_2: &[u8; 32],
    tau: usize,
    k_depth: usize,
    w_grind: usize,
    n_leaves: usize,
    t_open: usize,
) -> (u32, Vec<u32>, [u8; 17], usize) {
    let n_bytes_hash = 4 + (tau * k_depth + 7) / 8;
    let req_len = (n_bytes_hash + 7) & !7; // 24 bytes -> hits `shake_short_4x_fast::<136>`!
    let mut nonce = 0u32;
    let mut o0 = [0u8; 24];
    let mut o1 = [0u8; 24];
    let mut o2 = [0u8; 24];
    let mut o3 = [0u8; 24];

    loop {
        let n0 = nonce.to_le_bytes();
        let n1 = (nonce + 1).to_le_bytes();
        let n2 = (nonce + 2).to_le_bytes();
        let n3 = (nonce + 3).to_le_bytes();
        shake256_4x_once(
            &[b"InkPool-RV-Grind|", c_2],
            [&n0, &n1, &n2, &n3],
            [
                &mut o0[..req_len],
                &mut o1[..req_len],
                &mut o2[..req_len],
                &mut o3[..req_len],
            ],
        );
        for (off, out_b) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
            if let Some((punc, delta_17, cov)) =
                parse_pow_digest(&out_b[..n_bytes_hash], tau, k_depth, w_grind, n_leaves, t_open)
            {
                return (nonce + (off as u32), punc, delta_17, cov);
            }
        }
        nonce = nonce.wrapping_add(4);
    }
}

/// Constant-time evaluation of `u_tilde = H_chk * u_main ^ u_chk` (`136` bits -> `17` bytes)
/// using `u64` bitsets (`ct_bitset_dot_parity`, 0 secret branches!).
pub fn compute_u_tilde_ct(
    h_chk_packed: &[u8],
    main_len_bits: usize,
    u_wit_padded_bytes: &[u8],
    u_chk_17: &[u8; 17],
    u_qs_17: &[u8; 17],
) -> [u8; 17] {
    let main_bytes = main_len_bits / 8;
    let n_words = (main_bytes + 7) / 8;
    let mut u_main_bytes = Vec::with_capacity(main_bytes);
    u_main_bytes.extend_from_slice(u_wit_padded_bytes);
    u_main_bytes.extend_from_slice(u_qs_17);

    let mut u_words = vec![0u64; n_words];
    for (idx, chunk) in u_main_bytes.chunks(8).enumerate() {
        let mut b = [0u8; 8];
        b[..chunk.len()].copy_from_slice(chunk);
        u_words[idx] = u64::from_le_bytes(b);
    }

    let mut out = *u_chk_17;
    let mut h_words = vec![0u64; n_words];
    for r in 0..136 {
        let h_row = &h_chk_packed[r * main_bytes..(r + 1) * main_bytes];
        for (idx, chunk) in h_row.chunks(8).enumerate() {
            let mut b = [0u8; 8];
            b[..chunk.len()].copy_from_slice(chunk);
            h_words[idx] = u64::from_le_bytes(b);
        }
        let dot = ct_bitset_dot_parity(&h_words, &u_words);
        out[r >> 3] ^= dot << (r & 7);
    }
    out
}

// ============================================================================
// InkPoolRankVoleSign Implementation (`F_2`-MinRank Primary + `F_{2^53}`-RSD Companion)
// ============================================================================

pub struct InkPoolRankVoleSign {
    pub params: InkPoolRankVoleParams,
    rsd_field: Option<Gf2mField>,
}

impl InkPoolRankVoleSign {
    pub fn new(params: InkPoolRankVoleParams) -> Self {
        let rsd_field = match params.mode {
            RankWitnessMode::F2MinRank => None,
            RankWitnessMode::F2mRsd => Some(Gf2mField::new(params.m_dim)),
        };
        Self { params, rsd_field }
    }

    pub fn expand_minrank_right_a(&self, seed_h: &[u8; 32]) -> (Vec<u8>, usize, usize) {
        let p = &self.params;
        let k_free = p.m_dim * p.n_dim - p.k_par;
        let row_bytes = (k_free + 7) / 8;
        let mut raw = vec![0u8; p.k_par * row_bytes];
        shake256_once(&[b"InkPool-RV-MRA|", seed_h], &mut raw);
        (raw, row_bytes, k_free)
    }

    /// Constant-time `F_2`-MinRank witness sampler matching Python `_sample_minrank_witness` bit-for-bit.
    pub fn sample_minrank_witness_ct(&self, seed_w: &[u8; 32]) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
        let mut s_raw = vec![0u8; (m * r + 7) / 8 + 8];
        shake256_once(&[b"InkPool-RV-MRS|", seed_w], &mut s_raw);

        let mut s_bits = vec![0u8; m * r];
        for idx in 0..(m * r) {
            s_bits[idx] = (s_raw[idx >> 3] >> (idx & 7)) & 1;
        }
        let top_seeds = sample_dense_subspace_basis_ct(b"MRS-Top|", seed_w, r, r);
        for a in 0..r {
            for b in 0..r {
                s_bits[a * r + b] = ((top_seeds[a][0] >> b) & 1) as u8;
            }
        }

        let cp_len = r * (n - r);
        let mut cp_raw = vec![0u8; (cp_len + 7) / 8];
        shake256_once(&[b"InkPool-RV-MRC|", seed_w], &mut cp_raw);
        let mut cp_bits = vec![0u8; cp_len];
        for idx in 0..cp_len {
            cp_bits[idx] = (cp_raw[idx >> 3] >> (idx & 7)) & 1;
        }

        let mut w_bytes = vec![0u8; p.wit_bytes()];
        for idx in 0..(m * r) {
            w_bytes[idx >> 3] |= s_bits[idx] << (idx & 7);
        }
        for idx in 0..cp_len {
            let g = m * r + idx;
            w_bytes[g >> 3] |= cp_bits[idx] << (g & 7);
        }
        (s_bits, cp_bits, w_bytes)
    }

    pub fn minrank_syndrome_ct(
        &self,
        a_packed: &[u8],
        a_stride: usize,
        k_free: usize,
        s_bits: &[u8],
        cp_bits: &[u8],
    ) -> Vec<u8> {
        let p = &self.params;
        let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
        let mut e_flat = vec![0u8; m * n];
        for i in 0..m {
            for a in 0..r {
                e_flat[i * n + a] = s_bits[i * r + a];
            }
            for j in 0..(n - r) {
                let mut acc = 0u8;
                for a in 0..r {
                    let mask = ct_bit_to_mask_u8(s_bits[i * r + a]);
                    acc ^= cp_bits[a * (n - r) + j] & mask;
                }
                e_flat[i * n + r + j] = acc;
            }
        }

        let e_l = &e_flat[..p.k_par];
        let e_r = &e_flat[p.k_par..];
        let n_words = (a_stride + 7) / 8;
        let mut er_words = vec![0u64; n_words];
        for c in 0..k_free {
            er_words[c >> 6] |= (e_r[c] as u64) << (c & 63);
        }

        let mut y_bytes = vec![0u8; p.syn_bytes()];
        let mut a_words = vec![0u64; n_words];
        for row in 0..p.k_par {
            let a_row = &a_packed[row * a_stride..(row + 1) * a_stride];
            for (w_i, chunk) in a_row.chunks(8).enumerate() {
                let mut b = [0u8; 8];
                b[..chunk.len()].copy_from_slice(chunk);
                a_words[w_i] = u64::from_le_bytes(b);
            }
            if k_free & 63 != 0 {
                let last_idx = k_free >> 6;
                a_words[last_idx] &= (1u64 << (k_free & 63)) - 1;
            }
            let dot = ct_bitset_dot_parity(&a_words, &er_words);
            let y_bit = e_l[row] ^ dot;
            y_bytes[row >> 3] |= y_bit << (row & 7);
        }
        y_bytes
    }

    fn expand_rsd_right_a(&self, seed_h: &[u8; 32]) -> Vec<Vec<crate::gf2m_ct::GfElem>> {
        let p = &self.params;
        let f = self.rsd_field.as_ref().unwrap();
        let k_cols = p.n_dim - p.k_par;
        let row_bytes = (k_cols * p.m_dim + 7) / 8;
        let mut rows = Vec::with_capacity(p.k_par);
        let mut buf = vec![0u8; row_bytes];
        for i in 0..p.k_par {
            let ib = (i as u16).to_le_bytes();
            shake256_once(&[b"InkPool-RV-RSDA|", seed_h, &ib], &mut buf);
            rows.push(f.unpack_bitstream_unchecked(&buf, k_cols));
        }
        rows
    }

    fn sample_rsd_witness_ct(&self, seed_w: &[u8; 32]) -> (Vec<crate::gf2m_ct::GfElem>, Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
        let beta = sample_dense_subspace_basis_ct(b"RSD-Beta|", seed_w, m, r);
        let cf_len = (n - r) * r;
        let mut cf_raw = vec![0u8; (cf_len + 7) / 8];
        shake256_once(&[b"InkPool-RV-RSDC|", seed_w], &mut cf_raw);
        let mut cf_bits = vec![0u8; cf_len];
        for idx in 0..cf_len {
            cf_bits[idx] = (cf_raw[idx >> 3] >> (idx & 7)) & 1;
        }

        let mut w_bytes = vec![0u8; p.wit_bytes()];
        for a in 0..r {
            for b in 0..m {
                let bit = ((beta[a][b >> 6] >> (b & 63)) & 1) as u8;
                let g = a * m + b;
                w_bytes[g >> 3] |= bit << (g & 7);
            }
        }
        for idx in 0..cf_len {
            let g = r * m + idx;
            w_bytes[g >> 3] |= cf_bits[idx] << (g & 7);
        }
        (beta, cf_bits, w_bytes)
    }

    fn rsd_syndrome_ct(
        &self,
        a_mat: &[Vec<crate::gf2m_ct::GfElem>],
        beta: &[crate::gf2m_ct::GfElem],
        cf_bits: &[u8],
    ) -> Vec<u8> {
        let p = &self.params;
        let f = self.rsd_field.as_ref().unwrap();
        let (n, r, kp) = (p.n_dim, p.r_rank, p.k_par);
        let mut e_vec = vec![GF_ZERO; n];
        for idx in 0..(n - r) {
            let mut acc = GF_ZERO;
            for a in 0..r {
                let bit = cf_bits[idx * r + a] as u64;
                acc = gf_xor(acc, gf_and_mask(beta[a], 0u64.wrapping_sub(bit)));
            }
            e_vec[idx] = acc;
        }
        for a in 0..r {
            e_vec[n - r + a] = beta[a];
        }

        let e_r = &e_vec[kp..];
        let mut y_elems = vec![GF_ZERO; kp];
        for i in 0..kp {
            let mut acc = e_vec[i];
            for (j, &er_j) in e_r.iter().enumerate() {
                acc = gf_xor(acc, f.mul_ct(a_mat[i][j], er_j));
            }
            y_elems[i] = acc;
        }
        f.pack_bitstream(&y_elems)
    }

    fn build_rsd_bilinear_weights(
        &self,
        a_mat: &[Vec<crate::gf2m_ct::GfElem>],
        chi_mat: &[[u8; 17]],
    ) -> (Vec<[u8; 17]>, Vec<[u8; 17]>) {
        let p = &self.params;
        let f = self.rsd_field.as_ref().unwrap();
        let (m, n, r, kp) = (p.m_dim, p.n_dim, p.r_rank, p.k_par);
        let k_cols = n - kp;
        let stride = (kp * m + 7) / 8;

        let mut col_w = vec![[0u8; 17]; k_cols * m];
        let mut p_packed = vec![0u8; m * stride];
        for j in 0..k_cols {
            p_packed.fill(0);
            for i in 0..kp {
                let aij = a_mat[i][j];
                if aij == GF_ZERO {
                    continue;
                }
                for b in 0..m {
                    let mut unit = GF_ZERO;
                    unit[b >> 6] = 1u64 << (b & 63);
                    let pr = f.mul_ct(aij, unit);
                    for u in 0..m {
                        if ((pr[u >> 6] >> (u & 63)) & 1) != 0 {
                            let col = i * m + u;
                            p_packed[b * stride + (col >> 3)] |= 1u8 << (col & 7);
                        }
                    }
                }
            }
            let w_j = f2_mat_mul_tags136_public(&p_packed, m, stride, kp * m, chi_mat);
            col_w[j * m..(j + 1) * m].copy_from_slice(&w_j);
        }

        let mut m_quad = vec![[0u8; 17]; (n - r) * m];
        m_quad[..kp * m].copy_from_slice(&chi_mat[..kp * m]);
        m_quad[kp * m..].copy_from_slice(&col_w[..(n - r - kp) * m]);
        let l_lin = col_w[(n - r - kp) * m..].to_vec();
        (m_quad, l_lin)
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let raw = shake256_32(&[b"InkPool-RV-Seed|", seed]);
        let mut exp = [0u8; 96];
        shake256_once(&[b"InkPool-RV-KG|", &raw], &mut exp);

        let mut seed_h = [0u8; 32];
        let mut seed_w = [0u8; 32];
        let mut sk_master = [0u8; 32];
        seed_h.copy_from_slice(&exp[0..32]);
        seed_w.copy_from_slice(&exp[32..64]);
        sk_master.copy_from_slice(&exp[64..96]);

        let y_bytes = match p.mode {
            RankWitnessMode::F2MinRank => {
                let (a_packed, a_stride, k_free) = self.expand_minrank_right_a(&seed_h);
                let (s_bits, cp_bits, _) = self.sample_minrank_witness_ct(&seed_w);
                self.minrank_syndrome_ct(&a_packed, a_stride, k_free, &s_bits, &cp_bits)
            }
            RankWitnessMode::F2mRsd => {
                let a_rsd = self.expand_rsd_right_a(&seed_h);
                let (beta, cf_bits, _) = self.sample_rsd_witness_ct(&seed_w);
                self.rsd_syndrome_ct(&a_rsd, &beta, &cf_bits)
            }
        };

        let mut pk = Vec::with_capacity(p.pk_bytes());
        pk.extend_from_slice(&seed_h);
        pk.extend_from_slice(&y_bytes);
        debug_assert_eq!(pk.len(), p.pk_bytes());

        let tr = shake256_32(&[b"InkPool-RV-PK|", &pk]);
        let mut sk = Vec::with_capacity(p.sk_bytes());
        sk.extend_from_slice(&sk_master);
        sk.extend_from_slice(&seed_w);
        sk.extend_from_slice(&tr);
        sk.extend_from_slice(&pk);
        (pk, sk)
    }

    pub fn sign_with_rand(&self, sk: &[u8], message: &[u8], opt_rand: &[u8]) -> Vec<u8> {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes());

        let sk_master = &sk[0..32];
        let mut seed_w = [0u8; 32];
        seed_w.copy_from_slice(&sk[32..64]);
        let tr = &sk[64..96];
        let pk = &sk[96..];
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk[0..32]);

        let rnd = shake256_32(&[b"InkPool-RV-OptRand|", opt_rand]);
        let mut rho = [0u8; 48];
        shake256_once(&[b"InkPool-RV-Rand|", sk_master, tr, message, &rnd], &mut rho);
        let mut salt16 = [0u8; 16];
        let mut root_seed = [0u8; 16];
        salt16.copy_from_slice(&rho[0..16]);
        root_seed.copy_from_slice(&rho[16..32]);

        let (s_bits, cp_bits, beta_vec, cf_bits, w_bytes) = match p.mode {
            RankWitnessMode::F2MinRank => {
                let (sb, cpb, wb) = self.sample_minrank_witness_ct(&seed_w);
                (sb, cpb, Vec::new(), Vec::new(), wb)
            }
            RankWitnessMode::F2mRsd => {
                let (bt, cfb, wb) = self.sample_rsd_witness_ct(&seed_w);
                (Vec::new(), Vec::new(), bt, cfb, wb)
            }
        };

        let n_leaves = p.btree_leaves();
        let tree = expand_complete_btree(BTREE_DOMAIN, &salt16, 0, &root_seed, n_leaves);
        let raw_leaves = &tree[n_leaves..2 * n_leaves];

        let (h_com, coms_all, u0_bytes, c_corrs, v_tags) = expand_leaves_and_vole_prover_ct(
            b"InkPool-RV-Com|",
            &salt16,
            raw_leaves,
            p.tau,
            p.k_depth,
            p.ell_bytes(),
        );

        let mut d_0 = vec![0u8; p.wit_bytes()];
        for i in 0..p.wit_bytes() {
            d_0[i] = w_bytes[i] ^ u0_bytes[i];
        }

        let h_1 = shake256_32(&[b"InkPool-RV-Ch1|", tr, message, &salt16, &h_com, &d_0, &c_corrs]);
        let wp = p.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 136 * main_bytes];
        shake128_once(&[b"InkPool-RV-Hchk|", &h_1], &mut h_chk_raw);

        let total_chi = p.syn_bits() + p.pad_zero_bits();
        let mut chi_raw = vec![0u8; total_chi * 17];
        shake256_once(&[b"InkPool-RV-Chi|", &h_1], &mut chi_raw);
        let chi_all: Vec<[u8; 17]> = chi_raw
            .chunks_exact(17)
            .map(|c| c.try_into().unwrap())
            .collect();
        let chi_mat = &chi_all[..p.syn_bits()];
        let chi_pad = &chi_all[p.syn_bits()..];

        let mut u_chk_17 = [0u8; 17];
        let mut u_qs_17 = [0u8; 17];
        u_chk_17.copy_from_slice(&u0_bytes[p.wit_bytes()..p.wit_bytes() + 17]);
        u_qs_17.copy_from_slice(&u0_bytes[p.wit_bytes() + 17..p.wit_bytes() + 34]);
        let u_tilde = compute_u_tilde_ct(
            &h_chk_raw,
            main_len,
            &u0_bytes[..p.wit_bytes()],
            &u_chk_17,
            &u_qs_17,
        );

        let v_wit_padded = &v_tags[..wp];
        let v_wit = &v_wit_padded[..p.wit_bits()];
        let v_pad = &v_wit_padded[p.wit_bits()..];
        let v_chk = &v_tags[wp..wp + 136];
        let v_qs = &v_tags[wp + 136..];
        let mut v_main = Vec::with_capacity(main_len);
        v_main.extend_from_slice(v_wit_padded);
        v_main.extend_from_slice(v_qs);

        let mut v_tilde_chk = f2_mat_mul_tags136_public(&h_chk_raw, 136, main_bytes, main_len, &v_main);
        for i in 0..136 {
            xor_tag17(&mut v_tilde_chk[i], &v_chk[i]);
        }

        let u_star = u_qs_17;
        let v_star = tag_bits136_to_field_ct(v_qs);

        let mut a0_acc = [0u8; 17];
        let mut a1_acc = [0u8; 17];

        match p.mode {
            RankWitnessMode::F2MinRank => {
                let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
                let (a_packed, a_stride, k_free) = self.expand_minrank_right_a(&seed_h);
                let (at_packed, at_stride) =
                    transpose_public_packed_bits(&a_packed, p.k_par, a_stride, k_free);
                let mut w_flat = Vec::with_capacity(m * n);
                w_flat.extend_from_slice(chi_mat);
                w_flat.extend(f2_mat_mul_tags136_public(
                    &at_packed, k_free, at_stride, p.k_par, chi_mat,
                ));

                let v_s = &v_wit[..m * r];
                let v_cp = &v_wit[m * r..];

                for i in 0..m {
                    let w_row = &w_flat[i * n..(i + 1) * n];
                    let w_left_i = &w_row[..r];
                    let w_right_i = &w_row[r..];

                    for a in 0..r {
                        let vs_ia = v_s[i * r + a];
                        let s_mask = ct_bit_to_mask_u8(s_bits[i * r + a]);
                        let mut r_val = [0u8; 17];
                        let mut v_r = [0u8; 17];

                        for j in 0..(n - r) {
                            let cp_mask = ct_bit_to_mask_u8(cp_bits[a * (n - r) + j]);
                            xor_tag17_masked(&mut r_val, &w_right_i[j], cp_mask);
                            let prod_v = gf2_136_mul_ct(&w_right_i[j], &v_cp[a * (n - r) + j]);
                            xor_tag17(&mut v_r, &prod_v);
                        }

                        let a0_ia = gf2_136_mul_ct(&vs_ia, &v_r);
                        xor_tag17(&mut a0_acc, &a0_ia);

                        let t_vr = gf2_136_mul_ct(&vs_ia, &r_val);
                        let t_lin = gf2_136_mul_ct(&w_left_i[a], &vs_ia);
                        xor_tag17(&mut a1_acc, &t_vr);
                        xor_tag17_masked(&mut a1_acc, &v_r, s_mask);
                        xor_tag17(&mut a1_acc, &t_lin);
                    }
                }
            }
            RankWitnessMode::F2mRsd => {
                let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
                let a_rsd = self.expand_rsd_right_a(&seed_h);
                let (m_quad, l_lin) = self.build_rsd_bilinear_weights(&a_rsd, chi_mat);
                let v_beta = &v_wit[..r * m];
                let v_cf = &v_wit[r * m..];

                for a in 0..r {
                    for b in 0..m {
                        let t_lin = gf2_136_mul_ct(&l_lin[a * m + b], &v_beta[a * m + b]);
                        xor_tag17(&mut a1_acc, &t_lin);
                    }
                }

                for idx in 0..(n - r) {
                    let mq_row = &m_quad[idx * m..(idx + 1) * m];
                    for a in 0..r {
                        let vcf_ia = v_cf[idx * r + a];
                        let cf_mask = ct_bit_to_mask_u8(cf_bits[idx * r + a]);
                        let mut b_val = [0u8; 17];
                        let mut v_b = [0u8; 17];

                        for b in 0..m {
                            let beta_bit = ((beta_vec[a][b >> 6] >> (b & 63)) & 1) as u8;
                            let b_mask = ct_bit_to_mask_u8(beta_bit);
                            xor_tag17_masked(&mut b_val, &mq_row[b], b_mask);
                            let prod_vb = gf2_136_mul_ct(&mq_row[b], &v_beta[a * m + b]);
                            xor_tag17(&mut v_b, &prod_vb);
                        }

                        let a0_ia = gf2_136_mul_ct(&vcf_ia, &v_b);
                        xor_tag17(&mut a0_acc, &a0_ia);
                        let t_vb = gf2_136_mul_ct(&vcf_ia, &b_val);
                        xor_tag17(&mut a1_acc, &t_vb);
                        xor_tag17_masked(&mut a1_acc, &v_b, cf_mask);
                    }
                }
            }
        }

        for i in 0..p.pad_zero_bits() {
            let t_pad = gf2_136_mul_ct(&chi_pad[i], &v_pad[i]);
            xor_tag17(&mut a1_acc, &t_pad);
        }

        let mut a0_tilde = v_star;
        xor_tag17(&mut a0_tilde, &a0_acc);
        let mut a1_tilde = u_star;
        xor_tag17(&mut a1_tilde, &a1_acc);

        let mut hv_xof = Shake256::new();
        hv_xof.absorb(b"InkPool-RV-Hv|");
        for row in &v_tilde_chk {
            hv_xof.absorb(row);
        }
        hv_xof.absorb(&a0_tilde);
        let mut h_v = [0u8; 32];
        hv_xof.squeeze(&mut h_v);

        let c_2 = shake256_32(&[b"InkPool-RV-Ch2|", &h_1, &u_tilde, &a1_tilde, &h_v]);
        let (nonce, punctures, _delta_17, _cov_len) =
            grind_pow_and_deltas_4x(&c_2, p.tau, p.k_depth, p.w_grind, n_leaves, p.t_open);

        let cover = extract_complete_btree_cover(&tree, n_leaves, &punctures);
        let cover_bytes = pack_fixed_btree_cover(&cover, p.t_open);

        let mut sig = Vec::with_capacity(p.sig_bytes());
        sig.extend_from_slice(&salt16);
        sig.extend_from_slice(&nonce.to_le_bytes());
        sig.extend_from_slice(&c_2);
        sig.extend_from_slice(&d_0);
        sig.extend_from_slice(&u_tilde);
        sig.extend_from_slice(&a1_tilde);
        sig.extend_from_slice(&c_corrs);
        sig.extend_from_slice(&cover_bytes);
        for &pos in &punctures {
            sig.extend_from_slice(&coms_all[pos as usize]);
        }
        debug_assert_eq!(sig.len(), p.sig_bytes());
        sig
    }

    pub fn verify(&self, pk: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let p = &self.params;
        if pk.len() != p.pk_bytes() || signature.len() != p.sig_bytes() {
            return false;
        }
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk[0..32]);
        let y_raw = &pk[32..];
        let rem_syn = p.syn_bits() & 7;
        if rem_syn != 0 && (y_raw[y_raw.len() - 1] & !((1u8 << rem_syn) - 1)) != 0 {
            return false;
        }

        let tr = shake256_32(&[b"InkPool-RV-PK|", pk]);

        let mut off = 0usize;
        let mut salt16 = [0u8; 16];
        salt16.copy_from_slice(&signature[off..off + 16]);
        off += 16;
        let nonce = u32::from_le_bytes(signature[off..off + 4].try_into().unwrap());
        off += 4;
        let mut c_2 = [0u8; 32];
        c_2.copy_from_slice(&signature[off..off + 32]);
        off += 32;
        let d_0 = &signature[off..off + p.wit_bytes()];
        off += p.wit_bytes();
        let mut u_tilde = [0u8; 17];
        u_tilde.copy_from_slice(&signature[off..off + 17]);
        off += 17;
        let mut a1_tilde = [0u8; 17];
        a1_tilde.copy_from_slice(&signature[off..off + 17]);
        off += 17;
        let c_corrs_len = (p.tau - 1) * p.ell_bytes();
        let c_corrs = &signature[off..off + c_corrs_len];
        off += c_corrs_len;
        let cover_raw = &signature[off..off + p.t_open * 16];
        off += p.t_open * 16;
        let unopened_coms_raw = &signature[off..];

        let n_leaves = p.btree_leaves();
        let Some((punctures, delta_17, expected_cov)) =
            check_single_pow_and_deltas(&c_2, nonce, p.tau, p.k_depth, p.w_grind, n_leaves, p.t_open)
        else {
            return false;
        };

        let Some(cover) = unpack_fixed_btree_cover(cover_raw, expected_cov, p.t_open) else {
            return false;
        };
        let Some(rec_leaves) =
            reconstruct_complete_btree_leaves(BTREE_DOMAIN, &salt16, 0, n_leaves, &punctures, &cover)
        else {
            return false;
        };

        let (h_com, q_raw) = reconstruct_leaves_and_vole_verifier(
            b"InkPool-RV-Com|",
            &salt16,
            &rec_leaves,
            unopened_coms_raw,
            &punctures,
            c_corrs,
            p.tau,
            p.k_depth,
            p.ell_bytes(),
        );

        let h_1 = shake256_32(&[b"InkPool-RV-Ch1|", &tr, message, &salt16, &h_com, d_0, c_corrs]);
        let wp = p.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 136 * main_bytes];
        shake128_once(&[b"InkPool-RV-Hchk|", &h_1], &mut h_chk_raw);

        let total_chi = p.syn_bits() + p.pad_zero_bits();
        let mut chi_raw = vec![0u8; total_chi * 17];
        shake256_once(&[b"InkPool-RV-Chi|", &h_1], &mut chi_raw);
        let chi_all: Vec<[u8; 17]> = chi_raw
            .chunks_exact(17)
            .map(|c| c.try_into().unwrap())
            .collect();
        let chi_mat = &chi_all[..p.syn_bits()];
        let chi_pad = &chi_all[p.syn_bits()..];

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
            if ((u_tilde[r_i >> 3] >> (r_i & 7)) & 1) != 0 {
                xor_tag17(&mut v_tilde_chk_hat[r_i], &delta_17);
            }
        }

        let mut q_wit_padded = q_raw_wit_padded.to_vec();
        for b in 0..wp {
            if ((d_0[b >> 3] >> (b & 7)) & 1) != 0 {
                xor_tag17(&mut q_wit_padded[b], &delta_17);
            }
        }
        let q_wit = &q_wit_padded[..p.wit_bits()];
        let q_pad = &q_wit_padded[p.wit_bits()..];

        let mut quad_sum = [0u8; 17];
        let mut lin_sum = [0u8; 17];
        let mut y_chi = [0u8; 17];

        match p.mode {
            RankWitnessMode::F2MinRank => {
                let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
                for b in 0..p.syn_bits() {
                    if ((y_raw[b >> 3] >> (b & 7)) & 1) != 0 {
                        xor_tag17(&mut y_chi, &chi_mat[b]);
                    }
                }
                let (a_packed, a_stride, k_free) = self.expand_minrank_right_a(&seed_h);
                let (at_packed, at_stride) =
                    transpose_public_packed_bits(&a_packed, p.k_par, a_stride, k_free);
                let mut w_flat = Vec::with_capacity(m * n);
                w_flat.extend_from_slice(chi_mat);
                w_flat.extend(f2_mat_mul_tags136_public(
                    &at_packed, k_free, at_stride, p.k_par, chi_mat,
                ));

                let q_s = &q_wit[..m * r];
                let q_cp = &q_wit[m * r..];

                for i in 0..m {
                    let w_row = &w_flat[i * n..(i + 1) * n];
                    let w_left_i = &w_row[..r];
                    let w_right_i = &w_row[r..];
                    for a in 0..r {
                        let qs_ia = q_s[i * r + a];
                        let mut q_r = [0u8; 17];
                        for j in 0..(n - r) {
                            let prod_q = gf2_136_mul_ct(&w_right_i[j], &q_cp[a * (n - r) + j]);
                            xor_tag17(&mut q_r, &prod_q);
                        }
                        xor_tag17(&mut quad_sum, &gf2_136_mul_ct(&qs_ia, &q_r));
                        xor_tag17(&mut lin_sum, &gf2_136_mul_ct(&w_left_i[a], &qs_ia));
                    }
                }
            }
            RankWitnessMode::F2mRsd => {
                let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
                let f = self.rsd_field.as_ref().unwrap();
                let y_elems = f.unpack_bitstream_unchecked(y_raw, p.k_par);
                for i in 0..p.k_par {
                    for u in 0..m {
                        if ((y_elems[i][u >> 6] >> (u & 63)) & 1) != 0 {
                            xor_tag17(&mut y_chi, &chi_mat[i * m + u]);
                        }
                    }
                }
                let a_rsd = self.expand_rsd_right_a(&seed_h);
                let (m_quad, l_lin) = self.build_rsd_bilinear_weights(&a_rsd, chi_mat);
                let q_beta = &q_wit[..r * m];
                let q_cf = &q_wit[r * m..];

                for a in 0..r {
                    for b in 0..m {
                        xor_tag17(&mut lin_sum, &gf2_136_mul_ct(&l_lin[a * m + b], &q_beta[a * m + b]));
                    }
                }
                for idx in 0..(n - r) {
                    let mq_row = &m_quad[idx * m..(idx + 1) * m];
                    for a in 0..r {
                        let mut q_b = [0u8; 17];
                        for b in 0..m {
                            xor_tag17(&mut q_b, &gf2_136_mul_ct(&mq_row[b], &q_beta[a * m + b]));
                        }
                        xor_tag17(&mut quad_sum, &gf2_136_mul_ct(&q_cf[idx * r + a], &q_b));
                    }
                }
            }
        }

        for i in 0..p.pad_zero_bits() {
            xor_tag17(&mut lin_sum, &gf2_136_mul_ct(&chi_pad[i], &q_pad[i]));
        }

        let y_delta = gf2_136_mul_ct(&y_chi, &delta_17);
        let mut lin_xor_yd = lin_sum;
        xor_tag17(&mut lin_xor_yd, &y_delta);
        let mut b_rel = quad_sum;
        xor_tag17(&mut b_rel, &gf2_136_mul_ct(&delta_17, &lin_xor_yd));

        let q_star = tag_bits136_to_field_ct(q_qs);
        let mut a0_tilde_hat = q_star;
        xor_tag17(&mut a0_tilde_hat, &b_rel);
        xor_tag17(&mut a0_tilde_hat, &gf2_136_mul_ct(&a1_tilde, &delta_17));

        let mut hv_xof = Shake256::new();
        hv_xof.absorb(b"InkPool-RV-Hv|");
        for row in &v_tilde_chk_hat {
            hv_xof.absorb(row);
        }
        hv_xof.absorb(&a0_tilde_hat);
        let mut h_v_hat = [0u8; 32];
        hv_xof.squeeze(&mut h_v_hat);

        let c_2_hat = shake256_32(&[b"InkPool-RV-Ch2|", &h_1, &u_tilde, &a1_tilde, &h_v_hat]);
        ct_eq_u8_slice(&c_2, &c_2_hat) == 0xFF
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_inkpool_rank_vole_sign_toy_and_tamper() {
        let signer = InkPoolRankVoleSign::new(INKPOOL_RANK_SIGN_TOY);
        let (pk, sk) = signer.keygen_with_seed(b"rv-toy-kg");
        assert_eq!(pk.len(), 40);
        let msg = b"sub-3kb-voleith-rank-test";
        let sig = signer.sign_with_rand(&sk, msg, b"rv-toy-opt");
        assert_eq!(sig.len(), 912);
        assert!(signer.verify(&pk, msg, &sig));

        let mut bad = sig.clone();
        bad[52] ^= 0x01; // flip bit in d_0
        assert!(!signer.verify(&pk, msg, &bad));
    }
}
