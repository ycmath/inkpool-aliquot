//! Phase 4 Leap 2 (`InkPool-v4-VOLE-Sign`): Sub-ML-DSA-44 Structure-Free Post-Quantum Signatures
//! (`2,364 B` / `2,300 B` `F_2`-MQ, `2,404 B` `F_16`-MQ, `2,484 B` `F_4`-MinRank; `53-68 B` PK)
//! over native `F_{2^128}` (`0x87`) with Mixed-Depth Interleaved `BTree` & `Keccak-4x` PoW Grinding!
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, 0 external crates), 100% constant-time witness/VOLE/
//! QuickSilver evaluation, and bit-for-bit parity with `phase4_leap/prototype/python/inkpool_v4_sign.py`.

use crate::btree_ggm::{
    count_complete_btree_cover, expand_complete_btree, extract_complete_btree_cover,
    pack_fixed_btree_cover, reconstruct_complete_btree_leaves, unpack_fixed_btree_cover,
};
use crate::ct::{ct_bit_to_mask_u128, ct_bit_to_mask_u8, ct_eq_u8_slice};
use crate::gf2m_ct::{
    emb4_ct, emb16_ct, gf128_mul_ct, gf128_sq_ct, tag_bits128_to_field_ct, EMB16, EMB4, OMEGA_1,
    OMEGA_2, OMEGA_3, ZETA_1,
};
use crate::keccak4x::{shake128_4x_once, shake256_4x_once};
use crate::shake256::{shake128_once, shake256_32, shake256_once, Shake256};

pub const BTREE_V4_DOMAIN: &[u8] = b"InkPool-V4-BTree|";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum V4SignMode {
    F2Mq,
    F16Mq,
    F4MinRank,
}

#[derive(Clone, Copy, Debug)]
pub struct InkPoolV4SignParams {
    pub name: &'static str,
    pub mode: V4SignMode,
    pub m_dim: usize,
    pub n_dim: usize,
    pub r_rank: usize,
    pub k_par: usize,
    pub tau: usize,
    pub k_depths: [usize; 8], // active slice is &k_depths[..tau]
    pub t_open: usize,
    pub w_grind: usize,
}

impl InkPoolV4SignParams {
    #[inline]
    pub fn k_slice(&self) -> &[usize] {
        &self.k_depths[..self.tau]
    }
    #[inline]
    pub fn b_chal_bits(&self) -> usize {
        self.k_slice().iter().sum()
    }
    #[inline]
    pub fn btree_leaves(&self) -> usize {
        self.k_slice().iter().map(|&k| 1usize << k).sum()
    }
    #[inline]
    pub fn k_lo(&self) -> usize {
        *self.k_slice().iter().min().unwrap()
    }
    #[inline]
    pub fn k_hi(&self) -> usize {
        *self.k_slice().iter().max().unwrap()
    }
    #[inline]
    pub fn leaf_pos(&self, rep_e: usize, vat_d: usize) -> usize {
        let k_lo = self.k_lo();
        let k_hi = self.k_hi();
        let n_lo = 1usize << k_lo;
        if k_lo == k_hi || vat_d < n_lo {
            return vat_d * self.tau + rep_e;
        }
        let mut n_hi = 0usize;
        let mut hi_rank = 0usize;
        for (idx, &k) in self.k_slice().iter().enumerate() {
            if k == k_hi {
                if idx == rep_e {
                    hi_rank = n_hi;
                }
                n_hi += 1;
            }
        }
        n_lo * self.tau + (vat_d - n_lo) * n_hi + hi_rank
    }
    #[inline]
    pub const fn wit_bits(&self) -> usize {
        match self.mode {
            V4SignMode::F2Mq => self.n_dim,
            V4SignMode::F16Mq => 4 * self.n_dim,
            V4SignMode::F4MinRank => 2 * (self.m_dim * self.r_rank + self.r_rank * (self.n_dim - self.r_rank)),
        }
    }
    #[inline]
    pub const fn wit_bytes(&self) -> usize {
        self.wit_bits().div_ceil(8)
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
            V4SignMode::F2Mq => self.m_dim,
            V4SignMode::F16Mq => 4 * self.m_dim,
            V4SignMode::F4MinRank => 2 * self.k_par,
        }
    }
    #[inline]
    pub const fn syn_bytes(&self) -> usize {
        self.syn_bits().div_ceil(8)
    }
    #[inline]
    pub const fn ell_vole(&self) -> usize {
        self.wit_padded_bits() + 256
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
            + 16
            + 16
            + (self.tau - 1) * self.ell_bytes()
            + self.t_open * 16
            + self.tau * 32
    }
}

pub const INKPOOL_V4_MQ2_TOY: InkPoolV4SignParams = InkPoolV4SignParams {
    name: "InkPool-v4-MQ2-VOLE-Sign-Toy",
    mode: V4SignMode::F2Mq,
    m_dim: 40,
    n_dim: 40,
    r_rank: 0,
    k_par: 40,
    tau: 6,
    k_depths: [5, 5, 5, 5, 4, 4, 0, 0],
    t_open: 25,
    w_grind: 3,
};

pub const INKPOOL_V4_MQ16_TOY: InkPoolV4SignParams = InkPoolV4SignParams {
    name: "InkPool-v4-MQ16-VOLE-Sign-Toy",
    mode: V4SignMode::F16Mq,
    m_dim: 12,
    n_dim: 12,
    r_rank: 0,
    k_par: 12,
    tau: 6,
    k_depths: [5, 5, 5, 5, 4, 4, 0, 0],
    t_open: 25,
    w_grind: 3,
};

pub const INKPOOL_V4_MR4_TOY: InkPoolV4SignParams = InkPoolV4SignParams {
    name: "InkPool-v4-MR4-VOLE-Sign-Toy",
    mode: V4SignMode::F4MinRank,
    m_dim: 10,
    n_dim: 10,
    r_rank: 2,
    k_par: 36,
    tau: 6,
    k_depths: [5, 5, 5, 5, 4, 4, 0, 0],
    t_open: 25,
    w_grind: 3,
};

pub const INKPOOL_V4_MQ2_128: InkPoolV4SignParams = InkPoolV4SignParams {
    name: "InkPool-v4-MQ2-VOLE-Sign-128",
    mode: V4SignMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 8,
    k_depths: [15, 15, 15, 15, 14, 14, 14, 14],
    t_open: 102,
    w_grind: 13,
};

pub const INKPOOL_V4_MQ2_128XS: InkPoolV4SignParams = InkPoolV4SignParams {
    name: "InkPool-v4-MQ2-VOLE-Sign-128xs",
    mode: V4SignMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 8,
    k_depths: [14, 14, 14, 14, 14, 14, 14, 14],
    t_open: 98,
    w_grind: 17,
};

pub const INKPOOL_V4_MQ16_128: InkPoolV4SignParams = InkPoolV4SignParams {
    name: "InkPool-v4-MQ16-VOLE-Sign-128",
    mode: V4SignMode::F16Mq,
    m_dim: 52,
    n_dim: 52,
    r_rank: 0,
    k_par: 52,
    tau: 8,
    k_depths: [15, 15, 15, 15, 14, 14, 14, 14],
    t_open: 102,
    w_grind: 13,
};

pub const INKPOOL_V4_MR4_128: InkPoolV4SignParams = InkPoolV4SignParams {
    name: "InkPool-v4-MR4-VOLE-Sign-128",
    mode: V4SignMode::F4MinRank,
    m_dim: 25,
    n_dim: 25,
    r_rank: 3,
    k_par: 141,
    tau: 8,
    k_depths: [15, 15, 15, 15, 14, 14, 14, 14],
    t_open: 102,
    w_grind: 13,
};

// ============================================================================
// Constant-Time Public-Matrix x Secret-u128-Tag & Small-Field Arithmetic
// ============================================================================

/// Branchless constant-time `F_16` (`X^4 + X + 1`, `0x13`) multiply (`0` tables!).
#[inline(always)]
fn f16_mul_ct(mut a: u8, b: u8) -> u8 {
    let mut res = 0u8;
    for bit in 0..4 {
        let m = ct_bit_to_mask_u8((b >> bit) & 1);
        res ^= a & m;
        let hi = ct_bit_to_mask_u8((a >> 3) & 1);
        a = ((a << 1) & 0x0F) ^ (0x03 & hi);
    }
    res
}

/// Branchless constant-time `F_4` (`X^2 + X + 1`, `0x7`) multiply (`0` tables!).
#[inline(always)]
fn f4_mul_ct(a: u8, b: u8) -> u8 {
    let a0 = a & 1;
    let a1 = (a >> 1) & 1;
    let b0 = b & 1;
    let b1 = (b >> 1) & 1;
    let r0 = (a0 & b0) ^ (a1 & b1);
    let r1 = (a0 & b1) ^ (a1 & b0) ^ (a1 & b1);
    r0 | (r1 << 1)
}

/// Constant-time multiplication of a PUBLIC packed binary matrix `h_packed` (`rows x cols`,
/// `row_stride_bytes` per row) by `tags[0..cols]` (`u128` elements, which may be secret!).
/// Uses 4-bit PUBLIC nibble table indexing (`0` secret lookups, `4x` speedup!).
pub fn f2_mat_mul_tags128_public(
    h_packed: &[u8],
    rows: usize,
    row_stride_bytes: usize,
    cols: usize,
    tags: &[u128],
) -> Vec<u128> {
    assert_eq!(tags.len(), cols);
    let mut out = vec![0u128; rows];
    if rows == 0 || cols == 0 {
        return out;
    }

    let mut c = 0usize;
    while c + 4 <= cols {
        let t0 = tags[c];
        let t1 = tags[c + 1];
        let t2 = tags[c + 2];
        let t3 = tags[c + 3];
        let tab = [
            0u128,
            t0,
            t1,
            t0 ^ t1,
            t2,
            t0 ^ t2,
            t1 ^ t2,
            t0 ^ t1 ^ t2,
            t3,
            t0 ^ t3,
            t1 ^ t3,
            t0 ^ t1 ^ t3,
            t2 ^ t3,
            t0 ^ t2 ^ t3,
            t1 ^ t2 ^ t3,
            t0 ^ t1 ^ t2 ^ t3,
        ];
        let byte_idx = c >> 3;
        let shift = c & 7;
        for r in 0..rows {
            let nib = ((h_packed[r * row_stride_bytes + byte_idx] >> shift) & 0x0F) as usize;
            out[r] ^= tab[nib];
        }
        c += 4;
    }
    while c < cols {
        let tc = tags[c];
        let byte_idx = c >> 3;
        let bit_idx = c & 7;
        for r in 0..rows {
            if ((h_packed[r * row_stride_bytes + byte_idx] >> bit_idx) & 1) != 0 {
                out[r] ^= tc;
            }
        }
        c += 1;
    }
    out
}

/// Fast PUBLIC `F_16` matrix (`rows x cols` packed 2 nibbles/byte) times `chi[0..cols]` in `F_{2^128}`!
fn f16_mat_mul_chi_public(mat_raw: &[u8], rows: usize, row_bytes: usize, cols: usize, chi: &[u128]) -> Vec<u128> {
    assert_eq!(chi.len(), cols);
    // Precompute `chi_tab[c][v] = phi16(v) * chi[c]` for PUBLIC nibble indexing!
    let mut chi_tab = vec![[0u128; 16]; cols];
    for c in 0..cols {
        let ck = chi[c];
        let c1 = gf128_mul_ct(OMEGA_1, ck);
        let c2 = gf128_mul_ct(OMEGA_2, ck);
        let c3 = gf128_mul_ct(OMEGA_3, ck);
        let t = &mut chi_tab[c];
        t[0] = 0;
        t[1] = ck;
        t[2] = c1;
        t[3] = ck ^ c1;
        t[4] = c2;
        t[5] = ck ^ c2;
        t[6] = c1 ^ c2;
        t[7] = ck ^ c1 ^ c2;
        t[8] = c3;
        t[9] = ck ^ c3;
        t[10] = c1 ^ c3;
        t[11] = ck ^ c1 ^ c3;
        t[12] = c2 ^ c3;
        t[13] = ck ^ c2 ^ c3;
        t[14] = c1 ^ c2 ^ c3;
        t[15] = ck ^ c1 ^ c2 ^ c3;
    }

    let mut out = vec![0u128; rows];
    for r in 0..rows {
        let row = &mat_raw[r * row_bytes..(r + 1) * row_bytes];
        let mut acc = 0u128;
        for c in 0..cols {
            let b = row[c >> 1];
            let nib = if (c & 1) == 0 { b & 0x0F } else { (b >> 4) & 0x0F } as usize;
            acc ^= chi_tab[c][nib];
        }
        out[r] = acc;
    }
    out
}

/// Fast PUBLIC `F_4` matrix `A` (`k_par x k_free`, packed 4 elems/byte per row) transposed times `chi[0..k_par]`!
fn f4_at_mul_chi_public(a_raw: &[u8], k_par: usize, row_bytes: usize, k_free: usize, chi: &[u128]) -> Vec<u128> {
    let mut out = vec![0u128; k_free];
    for r in 0..k_par {
        let ck = chi[r];
        let cz = gf128_mul_ct(ZETA_1, ck);
        let lut = [0u128, ck, cz, ck ^ cz];
        let row = &a_raw[r * row_bytes..(r + 1) * row_bytes];
        for c in 0..k_free {
            let b = row[c >> 2];
            let val = ((b >> (2 * (c & 3))) & 0x03) as usize;
            out[c] ^= lut[val];
        }
    }
    out
}

/// Constant-time `u_tilde = (H_chk * u_main) ^ u_chk` (`128` output bits -> `[u8; 16]`).
fn compute_u_tilde_ct(h_chk_raw: &[u8], main_bytes: usize, u_main_bytes: &[u8], u_chk_bytes: &[u8]) -> [u8; 16] {
    assert_eq!(u_main_bytes.len(), main_bytes);
    assert_eq!(u_chk_bytes.len(), 16);
    let mut out = [0u8; 16];
    for row in 0..128 {
        let h_row = &h_chk_raw[row * main_bytes..(row + 1) * main_bytes];
        let mut parity = 0u32;
        for j in 0..main_bytes {
            parity ^= (h_row[j] & u_main_bytes[j]).count_ones();
        }
        let u_chk_bit = ((u_chk_bytes[row >> 3] >> (row & 7)) & 1) as u32;
        let bit = ((parity ^ u_chk_bit) & 1) as u8;
        out[row >> 3] |= bit << (row & 7);
    }
    out
}

fn expand_leaves_4x(
    salt16: &[u8; 16],
    raw_leaves: &[[u8; 16]],
    ell_bytes: usize,
) -> (Vec<u8>, Vec<[u8; 32]>, [u8; 32]) {
    let n_leaves = raw_leaves.len();
    let out_len = ell_bytes + 32;
    let mut u_all = vec![0u8; n_leaves * ell_bytes];
    let mut coms_all = vec![[0u8; 32]; n_leaves];
    let mut com_xof = Shake256::new();
    com_xof.absorb(b"InkPool-V4-Com|");

    let mut o0 = vec![0u8; out_len];
    let mut o1 = vec![0u8; out_len];
    let mut o2 = vec![0u8; out_len];
    let mut o3 = vec![0u8; out_len];

    let mut pos = 0usize;
    while pos + 4 <= n_leaves {
        let mut s0 = [0u8; 20];
        let mut s1 = [0u8; 20];
        let mut s2 = [0u8; 20];
        let mut s3 = [0u8; 20];
        for (off, buf) in [&mut s0, &mut s1, &mut s2, &mut s3].into_iter().enumerate() {
            let p_idx = pos + off;
            buf[0..4].copy_from_slice(&(p_idx as u32).to_le_bytes());
            buf[4..20].copy_from_slice(&raw_leaves[p_idx]);
        }
        shake128_4x_once(
            &[b"InkPool-V4-Leaf|", salt16],
            [&s0, &s1, &s2, &s3],
            [&mut o0, &mut o1, &mut o2, &mut o3],
        );
        for (off, ob) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
            let p_idx = pos + off;
            u_all[p_idx * ell_bytes..(p_idx + 1) * ell_bytes].copy_from_slice(&ob[..ell_bytes]);
            coms_all[p_idx].copy_from_slice(&ob[ell_bytes..out_len]);
            com_xof.absorb(&coms_all[p_idx]);
        }
        pos += 4;
    }
    while pos < n_leaves {
        let pos_le = (pos as u32).to_le_bytes();
        shake128_once(&[b"InkPool-V4-Leaf|", salt16, &pos_le, &raw_leaves[pos]], &mut o0);
        u_all[pos * ell_bytes..(pos + 1) * ell_bytes].copy_from_slice(&o0[..ell_bytes]);
        coms_all[pos].copy_from_slice(&o0[ell_bytes..out_len]);
        com_xof.absorb(&coms_all[pos]);
        pos += 1;
    }
    let mut h_com = [0u8; 32];
    com_xof.squeeze(&mut h_com);
    (u_all, coms_all, h_com)
}

fn check_grind_digest(
    p: &InkPoolV4SignParams,
    dig: &[u8],
) -> Option<(Vec<usize>, Vec<u32>, u128, usize)> {
    let pow_val = u32::from_le_bytes(dig[0..4].try_into().unwrap());
    if p.w_grind > 0 && (pow_val & ((1u32 << p.w_grind) - 1)) != 0 {
        return None;
    }
    let mut chal_buf = [0u8; 16];
    let chal_bytes = dig.len() - 4;
    chal_buf[..chal_bytes].copy_from_slice(&dig[4..]);
    let b_chal = p.b_chal_bits();
    let mask128 = if b_chal == 128 { u128::MAX } else { (1u128 << b_chal) - 1 };
    let chal_int = u128::from_le_bytes(chal_buf) & mask128;
    if chal_int == 0 {
        return None;
    }
    let mut deltas = Vec::with_capacity(p.tau);
    let mut punctures = Vec::with_capacity(p.tau);
    let mut bit_off = 0usize;
    for (e, &k_e) in p.k_slice().iter().enumerate() {
        let d_e = ((chal_int >> bit_off) as usize) & ((1usize << k_e) - 1);
        deltas.push(d_e);
        punctures.push(p.leaf_pos(e, d_e) as u32);
        bit_off += k_e;
    }
    let cov_len = count_complete_btree_cover(p.btree_leaves(), &punctures);
    if cov_len > p.t_open {
        return None;
    }
    Some((deltas, punctures, chal_int, cov_len))
}

fn derive_deltas_v4_once(
    p: &InkPoolV4SignParams,
    c_2: &[u8; 32],
    nonce: u32,
) -> Option<(Vec<usize>, Vec<u32>, u128, usize)> {
    let n_bytes = 4 + p.b_chal_bits().div_ceil(8);
    let mut dig = vec![0u8; n_bytes];
    shake256_once(&[b"InkPool-V4-Grind|", c_2, &nonce.to_le_bytes()], &mut dig);
    check_grind_digest(p, &dig)
}

/// 4-way `Keccak-4x` parallel PoW + `T_open` grinding (returns exact lowest valid `nonce`!).
fn grind_pow_v4_4x(
    p: &InkPoolV4SignParams,
    c_2: &[u8; 32],
) -> (u32, Vec<usize>, Vec<u32>, u128, usize) {
    let n_bytes = 4 + p.b_chal_bits().div_ceil(8);
    let mut d0 = vec![0u8; n_bytes];
    let mut d1 = vec![0u8; n_bytes];
    let mut d2 = vec![0u8; n_bytes];
    let mut d3 = vec![0u8; n_bytes];
    let mut nonce = 0u32;
    loop {
        let n0 = nonce.to_le_bytes();
        let n1 = nonce.wrapping_add(1).to_le_bytes();
        let n2 = nonce.wrapping_add(2).to_le_bytes();
        let n3 = nonce.wrapping_add(3).to_le_bytes();
        shake256_4x_once(
            &[b"InkPool-V4-Grind|", c_2],
            [&n0, &n1, &n2, &n3],
            [&mut d0, &mut d1, &mut d2, &mut d3],
        );
        for (off, dig) in [&d0, &d1, &d2, &d3].into_iter().enumerate() {
            if let Some((deltas, puncs, delta_int, cov_len)) = check_grind_digest(p, dig) {
                return (nonce.wrapping_add(off as u32), deltas, puncs, delta_int, cov_len);
            }
        }
        nonce = nonce
            .checked_add(4)
            .expect("PoW grinding exhausted u32 nonce space");
    }
}

pub struct InkPoolV4Sign {
    pub params: InkPoolV4SignParams,
}

impl InkPoolV4Sign {
    pub const fn new(params: InkPoolV4SignParams) -> Self {
        Self { params }
    }

    fn expand_mq2(&self, seed_h: &[u8; 32]) -> (Vec<u8>, Vec<u8>, usize) {
        let p = &self.params;
        let n_pairs = (p.n_dim * (p.n_dim - 1)) / 2;
        let row_bytes = p.m_dim.div_ceil(8);
        let mut raw = vec![0u8; (n_pairs + p.n_dim) * row_bytes];
        shake256_once(&[b"InkPool-V4-MQ2F|", seed_h], &mut raw);
        let l_lin = raw.split_off(n_pairs * row_bytes);
        (raw, l_lin, row_bytes)
    }

    fn sample_mq2_witness(&self, seed_w: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let mut raw = vec![0u8; p.wit_bytes()];
        shake256_once(&[b"InkPool-V4-MQ2W|", seed_w], &mut raw);
        let rem = p.wit_bits() & 7;
        if rem != 0 {
            raw[p.wit_bytes() - 1] &= (1u8 << rem) - 1;
        }
        let mut x_bits = vec![0u8; p.n_dim];
        for i in 0..p.n_dim {
            x_bits[i] = (raw[i >> 3] >> (i & 7)) & 1;
        }
        (x_bits, raw)
    }

    fn eval_mq2_ct(&self, f_pairs: &[u8], l_lin: &[u8], row_bytes: usize, x_bits: &[u8]) -> Vec<u8> {
        let p = &self.params;
        let mut y = vec![0u8; row_bytes];
        let mut idx = 0usize;
        for i in 0..p.n_dim {
            let xi = x_bits[i];
            let m_i = ct_bit_to_mask_u8(xi);
            let l_row = &l_lin[i * row_bytes..(i + 1) * row_bytes];
            for b in 0..row_bytes {
                y[b] ^= l_row[b] & m_i;
            }
            for &xj in &x_bits[(i + 1)..p.n_dim] {
                let m_ij = ct_bit_to_mask_u8(xi & xj);
                let f_row = &f_pairs[idx * row_bytes..(idx + 1) * row_bytes];
                for b in 0..row_bytes {
                    y[b] ^= f_row[b] & m_ij;
                }
                idx += 1;
            }
        }
        let rem = p.m_dim & 7;
        if rem != 0 {
            y[row_bytes - 1] &= (1u8 << rem) - 1;
        }
        y
    }

    fn expand_mq16(&self, seed_h: &[u8; 32]) -> (Vec<u8>, Vec<u8>, usize) {
        let p = &self.params;
        let n_pairs = (p.n_dim * (p.n_dim + 1)) / 2;
        let row_bytes = p.m_dim.div_ceil(2);
        let mut raw = vec![0u8; (n_pairs + p.n_dim) * row_bytes];
        shake256_once(&[b"InkPool-V4-MQ16F|", seed_h], &mut raw);
        let l_lin = raw.split_off(n_pairs * row_bytes);
        (raw, l_lin, row_bytes)
    }

    fn sample_mq16_witness(&self, seed_w: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let mut raw = vec![0u8; p.wit_bytes()];
        shake256_once(&[b"InkPool-V4-MQ16W|", seed_w], &mut raw);
        if (p.n_dim & 1) != 0 {
            raw[p.wit_bytes() - 1] &= 0x0F;
        }
        let mut elems = vec![0u8; p.n_dim];
        for i in 0..p.n_dim {
            let b = raw[i >> 1];
            elems[i] = if (i & 1) == 0 { b & 0x0F } else { (b >> 4) & 0x0F };
        }
        (elems, raw)
    }

    fn eval_mq16_ct(&self, f_pairs: &[u8], l_lin: &[u8], row_bytes: usize, x_elems: &[u8]) -> Vec<u8> {
        let p = &self.params;
        let mut y = vec![0u8; p.m_dim];
        let mut idx = 0usize;
        for i in 0..p.n_dim {
            let xi = x_elems[i];
            let l_row = &l_lin[i * row_bytes..(i + 1) * row_bytes];
            for k in 0..p.m_dim {
                let b = l_row[k >> 1];
                let lk = if (k & 1) == 0 { b & 0x0F } else { (b >> 4) & 0x0F };
                y[k] ^= f16_mul_ct(lk, xi);
            }
            for &xj in &x_elems[i..p.n_dim] {
                let xij = f16_mul_ct(xi, xj);
                let f_row = &f_pairs[idx * row_bytes..(idx + 1) * row_bytes];
                for k in 0..p.m_dim {
                    let b = f_row[k >> 1];
                    let fk = if (k & 1) == 0 { b & 0x0F } else { (b >> 4) & 0x0F };
                    y[k] ^= f16_mul_ct(fk, xij);
                }
                idx += 1;
            }
        }
        let mut out = vec![0u8; row_bytes];
        for k in 0..p.m_dim {
            if (k & 1) == 0 {
                out[k >> 1] |= y[k];
            } else {
                out[k >> 1] |= y[k] << 4;
            }
        }
        out
    }

    fn expand_mr4_right_a(&self, seed_h: &[u8; 32]) -> (Vec<u8>, usize, usize) {
        let p = &self.params;
        let k_free = p.m_dim * p.n_dim - p.k_par;
        let row_bytes = (2 * k_free).div_ceil(8);
        let mut raw = vec![0u8; p.k_par * row_bytes];
        shake256_once(&[b"InkPool-V4-MR4A|", seed_h], &mut raw);
        (raw, row_bytes, k_free)
    }

    fn sample_mr4_witness(&self, seed_w: &[u8; 32]) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
        let s_cnt = m * r;
        let cp_cnt = r * (n - r);
        let mut raw_s = vec![0u8; (2 * s_cnt).div_ceil(8)];
        let mut raw_cp = vec![0u8; (2 * cp_cnt).div_ceil(8)];
        shake256_once(&[b"InkPool-V4-MR4S|", seed_w], &mut raw_s);
        shake256_once(&[b"InkPool-V4-MR4C|", seed_w], &mut raw_cp);

        // Sample S uniformly over F_4^{m x r} (NO fixed top r x r entries: C = [I_r | C'] already
        // exhausts the GL_r(F_4) gauge, so forcing S[0..r,0..r] leaks r(r+1)/2 linear equations on E!).
        let mut s_mat = vec![0u8; s_cnt];
        for idx in 0..s_cnt {
            let b0 = (raw_s[(2 * idx) >> 3] >> ((2 * idx) & 7)) & 1;
            let b1 = (raw_s[(2 * idx + 1) >> 3] >> ((2 * idx + 1) & 7)) & 1;
            s_mat[idx] = b0 | (b1 << 1);
        }
        let mut cp_mat = vec![0u8; cp_cnt];
        for idx in 0..cp_cnt {
            let b0 = (raw_cp[(2 * idx) >> 3] >> ((2 * idx) & 7)) & 1;
            let b1 = (raw_cp[(2 * idx + 1) >> 3] >> ((2 * idx + 1) & 7)) & 1;
            cp_mat[idx] = b0 | (b1 << 1);
        }

        let mut w_bytes = vec![0u8; p.wit_bytes()];
        let mut bit_pos = 0usize;
        for &v in s_mat.iter().chain(cp_mat.iter()) {
            let b0 = v & 1;
            let b1 = (v >> 1) & 1;
            w_bytes[bit_pos >> 3] |= b0 << (bit_pos & 7);
            bit_pos += 1;
            w_bytes[bit_pos >> 3] |= b1 << (bit_pos & 7);
            bit_pos += 1;
        }
        (s_mat, cp_mat, w_bytes)
    }

    fn eval_mr4_syndrome_ct(
        &self,
        a_raw: &[u8],
        row_bytes: usize,
        k_free: usize,
        s_mat: &[u8],
        cp_mat: &[u8],
    ) -> Vec<u8> {
        let p = &self.params;
        let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
        let mut e_flat = vec![0u8; m * n];
        for i in 0..m {
            for a in 0..r {
                e_flat[i * n + a] = s_mat[i * r + a];
            }
            for j in 0..(n - r) {
                let mut acc = 0u8;
                for a in 0..r {
                    acc ^= f4_mul_ct(s_mat[i * r + a], cp_mat[a * (n - r) + j]);
                }
                e_flat[i * n + r + j] = acc;
            }
        }
        let mut y_bytes = vec![0u8; p.syn_bytes()];
        for row_i in 0..p.k_par {
            let mut acc = e_flat[row_i];
            let a_row = &a_raw[row_i * row_bytes..(row_i + 1) * row_bytes];
            for c_i in 0..k_free {
                let av = (a_row[c_i >> 2] >> (2 * (c_i & 3))) & 0x03;
                acc ^= f4_mul_ct(av, e_flat[p.k_par + c_i]);
            }
            let b0 = acc & 1;
            let b1 = (acc >> 1) & 1;
            y_bytes[(2 * row_i) >> 3] |= b0 << ((2 * row_i) & 7);
            y_bytes[(2 * row_i + 1) >> 3] |= b1 << ((2 * row_i + 1) & 7);
        }
        y_bytes
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let raw = shake256_32(&[b"InkPool-V4-Seed|", seed]);
        let mut exp = [0u8; 96];
        shake256_once(&[b"InkPool-V4-KG|", &raw], &mut exp);

        let mut seed_h = [0u8; 32];
        let mut seed_w = [0u8; 32];
        let mut sk_master = [0u8; 32];
        seed_h.copy_from_slice(&exp[0..32]);
        seed_w.copy_from_slice(&exp[32..64]);
        sk_master.copy_from_slice(&exp[64..96]);

        let y_bytes = match p.mode {
            V4SignMode::F2Mq => {
                let (fp, ll, rb) = self.expand_mq2(&seed_h);
                let (xb, _) = self.sample_mq2_witness(&seed_w);
                self.eval_mq2_ct(&fp, &ll, rb, &xb)
            }
            V4SignMode::F16Mq => {
                let (fp, ll, rb) = self.expand_mq16(&seed_h);
                let (xe, _) = self.sample_mq16_witness(&seed_w);
                self.eval_mq16_ct(&fp, &ll, rb, &xe)
            }
            V4SignMode::F4MinRank => {
                let (ar, rb, kf) = self.expand_mr4_right_a(&seed_h);
                let (sm, cm, _) = self.sample_mr4_witness(&seed_w);
                self.eval_mr4_syndrome_ct(&ar, rb, kf, &sm, &cm)
            }
        };

        let mut pk = Vec::with_capacity(p.pk_bytes());
        pk.extend_from_slice(&seed_h);
        pk.extend_from_slice(&y_bytes);
        let tr = shake256_32(&[b"InkPool-V4-PK|", &pk]);

        let mut sk = Vec::with_capacity(p.sk_bytes());
        sk.extend_from_slice(&sk_master);
        sk.extend_from_slice(&seed_w);
        sk.extend_from_slice(&tr);
        sk.extend_from_slice(&pk);
        (pk, sk)
    }

    /// Standalone secret-dependent QuickSilver core for 5,000-trial 128-bit Dudect auditing!
    pub fn quicksilver_core_ct(
        &self,
        seed_h: &[u8; 32],
        seed_w: &[u8; 32],
        chi_all: &[u128],
        v_wit_tags: &[u128],
        u_star: u128,
        v_star: u128,
    ) -> (u128, u128) {
        let p = &self.params;
        let mut a0_acc = v_star;
        let mut a1_acc = u_star;
        let n_eq_chi = match p.mode {
            V4SignMode::F2Mq | V4SignMode::F16Mq => p.m_dim,
            V4SignMode::F4MinRank => p.k_par,
        };
        let chi_eq = &chi_all[..n_eq_chi];
        let chi_pad = &chi_all[n_eq_chi..];

        match p.mode {
            V4SignMode::F2Mq => {
                let (f_pairs, l_lin, rb) = self.expand_mq2(seed_h);
                let (x_bits, _) = self.sample_mq2_witness(seed_w);
                let n = p.n_dim;
                let n_pairs = (n * (n - 1)) / 2;
                let w_pairs = f2_mat_mul_tags128_public(&f_pairs, n_pairs, rb, p.m_dim, chi_eq);
                let l_w = f2_mat_mul_tags128_public(&l_lin, n, rb, p.m_dim, chi_eq);
                let mut idx = 0usize;
                for i in 0..n {
                    let mut r_i = 0u128;
                    let mut vr_i = 0u128;
                    for j in (i + 1)..n {
                        let wij = w_pairs[idx];
                        idx += 1;
                        let mj = ct_bit_to_mask_u128(x_bits[j] as u64);
                        r_i ^= wij & mj;
                        vr_i ^= gf128_mul_ct(wij, v_wit_tags[j]);
                    }
                    let vi = v_wit_tags[i];
                    let mi = ct_bit_to_mask_u128(x_bits[i] as u64);
                    a0_acc ^= gf128_mul_ct(vi, vr_i);
                    a1_acc ^= gf128_mul_ct(vi, r_i) ^ (vr_i & mi) ^ gf128_mul_ct(l_w[i], vi);
                }
            }
            V4SignMode::F16Mq => {
                let (f_pairs, l_lin, rb) = self.expand_mq16(seed_h);
                let (x_elems, _) = self.sample_mq16_witness(seed_w);
                let n = p.n_dim;
                let n_pairs = (n * (n + 1)) / 2;
                let w_pairs = f16_mat_mul_chi_public(&f_pairs, n_pairs, rb, p.m_dim, chi_eq);
                let l_w = f16_mat_mul_chi_public(&l_lin, n, rb, p.m_dim, chi_eq);
                let mut v_elem = vec![0u128; n];
                let mut x_emb = vec![0u128; n];
                for i in 0..n {
                    v_elem[i] = v_wit_tags[4 * i]
                        ^ gf128_mul_ct(OMEGA_1, v_wit_tags[4 * i + 1])
                        ^ gf128_mul_ct(OMEGA_2, v_wit_tags[4 * i + 2])
                        ^ gf128_mul_ct(OMEGA_3, v_wit_tags[4 * i + 3]);
                    x_emb[i] = emb16_ct(x_elems[i]);
                }
                let mut idx = 0usize;
                for i in 0..n {
                    let wii = w_pairs[idx];
                    idx += 1;
                    let vi = v_elem[i];
                    a0_acc ^= gf128_mul_ct(wii, gf128_sq_ct(vi));
                    let mut r_i = 0u128;
                    let mut vr_i = 0u128;
                    for j in (i + 1)..n {
                        let wij = w_pairs[idx];
                        idx += 1;
                        r_i ^= gf128_mul_ct(wij, x_emb[j]);
                        vr_i ^= gf128_mul_ct(wij, v_elem[j]);
                    }
                    a0_acc ^= gf128_mul_ct(vi, vr_i);
                    a1_acc ^= gf128_mul_ct(vi, r_i)
                        ^ gf128_mul_ct(x_emb[i], vr_i)
                        ^ gf128_mul_ct(l_w[i], vi);
                }
            }
            V4SignMode::F4MinRank => {
                let (a_raw, rb, k_free) = self.expand_mr4_right_a(seed_h);
                let (s_mat, cp_mat, _) = self.sample_mr4_witness(seed_w);
                let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
                let mut w_flat = Vec::with_capacity(m * n);
                w_flat.extend_from_slice(chi_eq);
                w_flat.extend_from_slice(&f4_at_mul_chi_public(&a_raw, p.k_par, rb, k_free, chi_eq));

                let mut v_s = vec![0u128; m * r];
                for idx in 0..(m * r) {
                    v_s[idx] = v_wit_tags[2 * idx] ^ gf128_mul_ct(ZETA_1, v_wit_tags[2 * idx + 1]);
                }
                let cp_base = 2 * m * r;
                let mut v_cp = vec![0u128; r * (n - r)];
                for idx in 0..(r * (n - r)) {
                    v_cp[idx] = v_wit_tags[cp_base + 2 * idx]
                        ^ gf128_mul_ct(ZETA_1, v_wit_tags[cp_base + 2 * idx + 1]);
                }
                for i in 0..m {
                    let w_row = i * n;
                    for a in 0..r {
                        let mut r_ia = 0u128;
                        let mut vr_ia = 0u128;
                        for j in 0..(n - r) {
                            let wij = w_flat[w_row + r + j];
                            let cp_emb = emb4_ct(cp_mat[a * (n - r) + j]);
                            r_ia ^= gf128_mul_ct(wij, cp_emb);
                            vr_ia ^= gf128_mul_ct(wij, v_cp[a * (n - r) + j]);
                        }
                        let vs_ia = v_s[i * r + a];
                        let s_emb = emb4_ct(s_mat[i * r + a]);
                        a0_acc ^= gf128_mul_ct(vs_ia, vr_ia);
                        a1_acc ^= gf128_mul_ct(vs_ia, r_ia)
                            ^ gf128_mul_ct(s_emb, vr_ia)
                            ^ gf128_mul_ct(w_flat[w_row + a], vs_ia);
                    }
                }
            }
        }

        for pb in 0..p.pad_zero_bits() {
            a1_acc ^= gf128_mul_ct(chi_pad[pb], v_wit_tags[p.wit_bits() + pb]);
        }
        (a0_acc, a1_acc)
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

        let rnd = shake256_32(&[b"InkPool-V4-OptRand|", opt_rand]);
        let mut rho = [0u8; 48];
        shake256_once(&[b"InkPool-V4-Rand|", sk_master, tr, message, &rnd], &mut rho);
        let mut salt16 = [0u8; 16];
        let mut root_seed = [0u8; 16];
        salt16.copy_from_slice(&rho[0..16]);
        root_seed.copy_from_slice(&rho[16..32]);

        let w_bytes = match p.mode {
            V4SignMode::F2Mq => self.sample_mq2_witness(&seed_w).1,
            V4SignMode::F16Mq => self.sample_mq16_witness(&seed_w).1,
            V4SignMode::F4MinRank => self.sample_mr4_witness(&seed_w).2,
        };

        let n_leaves = p.btree_leaves();
        let tree = expand_complete_btree(BTREE_V4_DOMAIN, &salt16, 0, &root_seed, n_leaves);
        let raw_leaves = &tree[n_leaves..2 * n_leaves];
        let (u_all, coms_all, h_com) = expand_leaves_4x(&salt16, raw_leaves, p.ell_bytes());

        let ell_b = p.ell_bytes();
        let ell_v = p.ell_vole();
        let mut u_rounds = vec![0u8; p.tau * ell_b];
        let mut v_tags = vec![0u128; ell_v];
        let mut bit_off = 0usize;

        for (e, &k_e) in p.k_slice().iter().enumerate() {
            let n_v = 1usize << k_e;
            let ur = &mut u_rounds[e * ell_b..(e + 1) * ell_b];
            // Accumulate u_rounds[e] and per-beta XOR sums in one cache-friendly pass over n_v leaves!
            let mut beta_xors = vec![0u8; k_e * ell_b];
            for d in 0..n_v {
                let pos = p.leaf_pos(e, d);
                let leaf_u = &u_all[pos * ell_b..(pos + 1) * ell_b];
                for b in 0..ell_b {
                    ur[b] ^= leaf_u[b];
                }
                for beta in 0..k_e {
                    if ((d >> beta) & 1) != 0 {
                        let dst = &mut beta_xors[beta * ell_b..(beta + 1) * ell_b];
                        for b in 0..ell_b {
                            dst[b] ^= leaf_u[b];
                        }
                    }
                }
            }
            for beta in 0..k_e {
                let col = &beta_xors[beta * ell_b..(beta + 1) * ell_b];
                let shift = bit_off + beta;
                for w in 0..ell_v {
                    let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
                    v_tags[w] |= bit << shift;
                }
            }
            bit_off += k_e;
        }

        let u0 = &u_rounds[0..ell_b];
        let mut d_0 = vec![0u8; p.wit_bytes()];
        for i in 0..p.wit_bytes() {
            d_0[i] = w_bytes[i] ^ u0[i];
        }
        let mut c_corrs = vec![0u8; (p.tau - 1) * ell_b];
        for e in 1..p.tau {
            let ue = &u_rounds[e * ell_b..(e + 1) * ell_b];
            let dst = &mut c_corrs[(e - 1) * ell_b..e * ell_b];
            for i in 0..ell_b {
                dst[i] = u0[i] ^ ue[i];
            }
        }

        let h_1 = shake256_32(&[b"InkPool-V4-Ch1|", tr, message, &salt16, &h_com, &d_0, &c_corrs]);
        let wp = p.wit_padded_bits();
        let main_len = wp + 128;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 128 * main_bytes];
        shake128_once(&[b"InkPool-V4-Hchk|", &h_1], &mut h_chk_raw);

        let n_eq_chi = match p.mode {
            V4SignMode::F2Mq | V4SignMode::F16Mq => p.m_dim,
            V4SignMode::F4MinRank => p.k_par,
        };
        let total_chi = n_eq_chi + p.pad_zero_bits();
        let mut chi_raw = vec![0u8; total_chi * 16];
        shake256_once(&[b"InkPool-V4-Chi|", &h_1], &mut chi_raw);
        let chi_all: Vec<u128> = (0..total_chi)
            .map(|i| u128::from_le_bytes(chi_raw[16 * i..16 * (i + 1)].try_into().unwrap()))
            .collect();

        let mut u_main_bytes = Vec::with_capacity(main_bytes);
        u_main_bytes.extend_from_slice(&u0[..p.wit_bytes()]);
        u_main_bytes.extend_from_slice(&u0[p.wit_bytes() + 16..p.wit_bytes() + 32]);
        let u_chk_bytes = &u0[p.wit_bytes()..p.wit_bytes() + 16];
        let u_tilde = compute_u_tilde_ct(&h_chk_raw, main_bytes, &u_main_bytes, u_chk_bytes);

        let mut v_main = Vec::with_capacity(main_len);
        v_main.extend_from_slice(&v_tags[..wp]);
        v_main.extend_from_slice(&v_tags[wp + 128..wp + 256]);
        let mut v_tilde_chk = f2_mat_mul_tags128_public(&h_chk_raw, 128, main_bytes, main_len, &v_main);
        for r in 0..128 {
            v_tilde_chk[r] ^= v_tags[wp + r];
        }

        let u_star = u128::from_le_bytes(u0[p.wit_bytes() + 16..p.wit_bytes() + 32].try_into().unwrap());
        let v_star = tag_bits128_to_field_ct(&v_tags[wp + 128..wp + 256]);

        let (a0_acc, a1_acc) = self.quicksilver_core_ct(&seed_h, &seed_w, &chi_all, &v_tags[..wp], u_star, v_star);
        let a0_bytes = a0_acc.to_le_bytes();
        let a1_bytes = a1_acc.to_le_bytes();

        let mut v_chk_bytes = [0u8; 128 * 16];
        for r in 0..128 {
            v_chk_bytes[16 * r..16 * (r + 1)].copy_from_slice(&v_tilde_chk[r].to_le_bytes());
        }
        let h_v = shake256_32(&[b"InkPool-V4-Hv|", &v_chk_bytes, &a0_bytes]);
        let c_2 = shake256_32(&[b"InkPool-V4-Ch2|", &h_1, &u_tilde, &a1_bytes, &h_v]);

        let (nonce, _deltas, punctures, _delta_int, _cov_len) = grind_pow_v4_4x(p, &c_2);

        let cover = extract_complete_btree_cover(&tree, n_leaves, &punctures);
        let cover_bytes = pack_fixed_btree_cover(&cover, p.t_open);

        let mut sig = Vec::with_capacity(p.sig_bytes());
        sig.extend_from_slice(&salt16);
        sig.extend_from_slice(&nonce.to_le_bytes());
        sig.extend_from_slice(&c_2);
        sig.extend_from_slice(&d_0);
        sig.extend_from_slice(&u_tilde);
        sig.extend_from_slice(&a1_bytes);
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
        let tr = shake256_32(&[b"InkPool-V4-PK|", pk]);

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
        let u_tilde = &signature[off..off + 16];
        off += 16;
        let a1_bytes = &signature[off..off + 16];
        off += 16;
        let c_corrs_len = (p.tau - 1) * p.ell_bytes();
        let c_corrs = &signature[off..off + c_corrs_len];
        off += c_corrs_len;
        let cover_raw = &signature[off..off + p.t_open * 16];
        off += p.t_open * 16;
        let unopened_coms = &signature[off..];

        let Some((deltas, punctures, delta_int, expected_cov_len)) = derive_deltas_v4_once(p, &c_2, nonce) else {
            return false;
        };
        let Some(cover) = unpack_fixed_btree_cover(cover_raw, expected_cov_len, p.t_open) else {
            return false;
        };
        let n_leaves = p.btree_leaves();
        let Some(rec_leaves) = reconstruct_complete_btree_leaves(
            BTREE_V4_DOMAIN,
            &salt16,
            0,
            n_leaves,
            &punctures,
            &cover,
        ) else {
            return false;
        };

        let ell_b = p.ell_bytes();
        let out_len = ell_b + 32;
        let mut is_punc = vec![-1i8; n_leaves];
        for (e, &pos) in punctures.iter().enumerate() {
            is_punc[pos as usize] = e as i8;
        }

        let mut u_all = vec![0u8; n_leaves * ell_b];
        let mut coms_all = vec![[0u8; 32]; n_leaves];

        // Batch-expand all non-punctured leaves 4 at a time via `Keccak-4x`!
        let mut b_pos = [0usize; 4];
        let mut b_len = 0usize;
        let mut o0 = vec![0u8; out_len];
        let mut o1 = vec![0u8; out_len];
        let mut o2 = vec![0u8; out_len];
        let mut o3 = vec![0u8; out_len];

        for pos in 0..n_leaves {
            if is_punc[pos] >= 0 {
                let e_idx = is_punc[pos] as usize;
                coms_all[pos].copy_from_slice(&unopened_coms[32 * e_idx..32 * (e_idx + 1)]);
                continue;
            }
            b_pos[b_len] = pos;
            b_len += 1;
            if b_len == 4 {
                let mut s0 = [0u8; 20];
                let mut s1 = [0u8; 20];
                let mut s2 = [0u8; 20];
                let mut s3 = [0u8; 20];
                for (j, buf) in [&mut s0, &mut s1, &mut s2, &mut s3].into_iter().enumerate() {
                    let pi = b_pos[j];
                    buf[0..4].copy_from_slice(&(pi as u32).to_le_bytes());
                    buf[4..20].copy_from_slice(&rec_leaves[pi]);
                }
                shake128_4x_once(
                    &[b"InkPool-V4-Leaf|", &salt16],
                    [&s0, &s1, &s2, &s3],
                    [&mut o0, &mut o1, &mut o2, &mut o3],
                );
                for (j, ob) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                    let pi = b_pos[j];
                    u_all[pi * ell_b..(pi + 1) * ell_b].copy_from_slice(&ob[..ell_b]);
                    coms_all[pi].copy_from_slice(&ob[ell_b..out_len]);
                }
                b_len = 0;
            }
        }
        for &pi in &b_pos[..b_len] {
            let pos_le = (pi as u32).to_le_bytes();
            shake128_once(&[b"InkPool-V4-Leaf|", &salt16, &pos_le, &rec_leaves[pi]], &mut o0);
            u_all[pi * ell_b..(pi + 1) * ell_b].copy_from_slice(&o0[..ell_b]);
            coms_all[pi].copy_from_slice(&o0[ell_b..out_len]);
        }

        let mut com_xof = Shake256::new();
        com_xof.absorb(b"InkPool-V4-Com|");
        for c_b in &coms_all {
            com_xof.absorb(c_b);
        }
        let mut h_com = [0u8; 32];
        com_xof.squeeze(&mut h_com);

        let ell_v = p.ell_vole();
        let mut q_raw = vec![0u128; ell_v];
        let mut bit_off = 0usize;
        for (e, &k_e) in p.k_slice().iter().enumerate() {
            let n_v = 1usize << k_e;
            let hidden_d = deltas[e];
            let mut beta_xors = vec![0u8; k_e * ell_b];
            for d in 0..n_v {
                let w_d = d ^ hidden_d;
                if w_d == 0 {
                    continue;
                }
                let pos = p.leaf_pos(e, d);
                let leaf_u = &u_all[pos * ell_b..(pos + 1) * ell_b];
                for beta in 0..k_e {
                    if ((w_d >> beta) & 1) != 0 {
                        let dst = &mut beta_xors[beta * ell_b..(beta + 1) * ell_b];
                        for b in 0..ell_b {
                            dst[b] ^= leaf_u[b];
                        }
                    }
                }
            }
            if e >= 1 {
                let c_e = &c_corrs[(e - 1) * ell_b..e * ell_b];
                for beta in 0..k_e {
                    if ((hidden_d >> beta) & 1) != 0 {
                        let dst = &mut beta_xors[beta * ell_b..(beta + 1) * ell_b];
                        for b in 0..ell_b {
                            dst[b] ^= c_e[b];
                        }
                    }
                }
            }
            for beta in 0..k_e {
                let col = &beta_xors[beta * ell_b..(beta + 1) * ell_b];
                let shift = bit_off + beta;
                for w in 0..ell_v {
                    let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
                    q_raw[w] |= bit << shift;
                }
            }
            bit_off += k_e;
        }

        let h_1 = shake256_32(&[b"InkPool-V4-Ch1|", &tr, message, &salt16, &h_com, d_0, c_corrs]);
        let wp = p.wit_padded_bits();
        let main_len = wp + 128;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 128 * main_bytes];
        shake128_once(&[b"InkPool-V4-Hchk|", &h_1], &mut h_chk_raw);

        let n_eq_chi = match p.mode {
            V4SignMode::F2Mq | V4SignMode::F16Mq => p.m_dim,
            V4SignMode::F4MinRank => p.k_par,
        };
        let total_chi = n_eq_chi + p.pad_zero_bits();
        let mut chi_raw = vec![0u8; total_chi * 16];
        shake256_once(&[b"InkPool-V4-Chi|", &h_1], &mut chi_raw);
        let chi_all: Vec<u128> = (0..total_chi)
            .map(|i| u128::from_le_bytes(chi_raw[16 * i..16 * (i + 1)].try_into().unwrap()))
            .collect();
        let chi_eq = &chi_all[..n_eq_chi];
        let chi_pad = &chi_all[n_eq_chi..];

        let mut q_main = Vec::with_capacity(main_len);
        q_main.extend_from_slice(&q_raw[..wp]);
        q_main.extend_from_slice(&q_raw[wp + 128..wp + 256]);
        let mut v_tilde_chk = f2_mat_mul_tags128_public(&h_chk_raw, 128, main_bytes, main_len, &q_main);
        for r in 0..128 {
            let ut_bit = (u_tilde[r >> 3] >> (r & 7)) & 1;
            v_tilde_chk[r] ^= q_raw[wp + r];
            if ut_bit != 0 {
                v_tilde_chk[r] ^= delta_int;
            }
        }

        let mut q_wit = vec![0u128; wp];
        for j in 0..wp {
            let d0_b = (d_0[j >> 3] >> (j & 7)) & 1;
            q_wit[j] = q_raw[j] ^ (if d0_b != 0 { delta_int } else { 0 });
        }
        let q_star = tag_bits128_to_field_ct(&q_raw[wp + 128..wp + 256]);
        let delta_sq = gf128_sq_ct(delta_int);
        let mut q_eval = q_star;

        match p.mode {
            V4SignMode::F2Mq => {
                let (f_pairs, l_lin, rb) = self.expand_mq2(&seed_h);
                let n = p.n_dim;
                let n_pairs = (n * (n - 1)) / 2;
                let w_pairs = f2_mat_mul_tags128_public(&f_pairs, n_pairs, rb, p.m_dim, chi_eq);
                let l_w = f2_mat_mul_tags128_public(&l_lin, n, rb, p.m_dim, chi_eq);
                let mut idx = 0usize;
                let mut lin_acc = 0u128;
                for i in 0..n {
                    let mut qr_i = 0u128;
                    for &qj in &q_wit[(i + 1)..n] {
                        qr_i ^= gf128_mul_ct(w_pairs[idx], qj);
                        idx += 1;
                    }
                    let qi = q_wit[i];
                    q_eval ^= gf128_mul_ct(qi, qr_i);
                    lin_acc ^= gf128_mul_ct(l_w[i], qi);
                }
                let mut y_chi = 0u128;
                for k in 0..p.m_dim {
                    if ((y_raw[k >> 3] >> (k & 7)) & 1) != 0 {
                        y_chi ^= chi_eq[k];
                    }
                }
                q_eval ^= gf128_mul_ct(delta_int, lin_acc) ^ gf128_mul_ct(delta_sq, y_chi);
            }
            V4SignMode::F16Mq => {
                let (f_pairs, l_lin, rb) = self.expand_mq16(&seed_h);
                let n = p.n_dim;
                let n_pairs = (n * (n + 1)) / 2;
                let w_pairs = f16_mat_mul_chi_public(&f_pairs, n_pairs, rb, p.m_dim, chi_eq);
                let l_w = f16_mat_mul_chi_public(&l_lin, n, rb, p.m_dim, chi_eq);
                let mut q_elem = vec![0u128; n];
                for i in 0..n {
                    q_elem[i] = q_wit[4 * i]
                        ^ gf128_mul_ct(OMEGA_1, q_wit[4 * i + 1])
                        ^ gf128_mul_ct(OMEGA_2, q_wit[4 * i + 2])
                        ^ gf128_mul_ct(OMEGA_3, q_wit[4 * i + 3]);
                }
                let mut idx = 0usize;
                let mut lin_acc = 0u128;
                for i in 0..n {
                    let qi = q_elem[i];
                    q_eval ^= gf128_mul_ct(w_pairs[idx], gf128_sq_ct(qi));
                    idx += 1;
                    let mut qr_i = 0u128;
                    for &qj in &q_elem[(i + 1)..n] {
                        qr_i ^= gf128_mul_ct(w_pairs[idx], qj);
                        idx += 1;
                    }
                    q_eval ^= gf128_mul_ct(qi, qr_i);
                    lin_acc ^= gf128_mul_ct(l_w[i], qi);
                }
                let mut y_chi = 0u128;
                for k in 0..p.m_dim {
                    let yb = y_raw[k >> 1];
                    let yv = if (k & 1) == 0 { yb & 0x0F } else { (yb >> 4) & 0x0F } as usize;
                    if yv != 0 {
                        y_chi ^= gf128_mul_ct(EMB16[yv], chi_eq[k]);
                    }
                }
                q_eval ^= gf128_mul_ct(delta_int, lin_acc) ^ gf128_mul_ct(delta_sq, y_chi);
            }
            V4SignMode::F4MinRank => {
                let (a_raw, rb, k_free) = self.expand_mr4_right_a(&seed_h);
                let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
                let mut w_flat = Vec::with_capacity(m * n);
                w_flat.extend_from_slice(chi_eq);
                w_flat.extend_from_slice(&f4_at_mul_chi_public(&a_raw, p.k_par, rb, k_free, chi_eq));

                let mut q_s = vec![0u128; m * r];
                for idx in 0..(m * r) {
                    q_s[idx] = q_wit[2 * idx] ^ gf128_mul_ct(ZETA_1, q_wit[2 * idx + 1]);
                }
                let cp_base = 2 * m * r;
                let mut q_cp = vec![0u128; r * (n - r)];
                for idx in 0..(r * (n - r)) {
                    q_cp[idx] = q_wit[cp_base + 2 * idx]
                        ^ gf128_mul_ct(ZETA_1, q_wit[cp_base + 2 * idx + 1]);
                }
                let mut lin_acc = 0u128;
                for i in 0..m {
                    let w_row = i * n;
                    for a in 0..r {
                        let mut qr_ia = 0u128;
                        for j in 0..(n - r) {
                            qr_ia ^= gf128_mul_ct(w_flat[w_row + r + j], q_cp[a * (n - r) + j]);
                        }
                        let qs_ia = q_s[i * r + a];
                        q_eval ^= gf128_mul_ct(qs_ia, qr_ia);
                        lin_acc ^= gf128_mul_ct(w_flat[w_row + a], qs_ia);
                    }
                }
                let mut y_chi = 0u128;
                for k in 0..p.k_par {
                    let b0 = (y_raw[(2 * k) >> 3] >> ((2 * k) & 7)) & 1;
                    let b1 = (y_raw[(2 * k + 1) >> 3] >> ((2 * k + 1) & 7)) & 1;
                    let yv = (b0 | (b1 << 1)) as usize;
                    if yv != 0 {
                        y_chi ^= gf128_mul_ct(EMB4[yv], chi_eq[k]);
                    }
                }
                q_eval ^= gf128_mul_ct(delta_int, lin_acc) ^ gf128_mul_ct(delta_sq, y_chi);
            }
        }

        if p.pad_zero_bits() > 0 {
            let mut pad_lin = 0u128;
            for pb in 0..p.pad_zero_bits() {
                pad_lin ^= gf128_mul_ct(chi_pad[pb], q_wit[p.wit_bits() + pb]);
            }
            q_eval ^= gf128_mul_ct(delta_int, pad_lin);
        }

        let a1_int = u128::from_le_bytes(a1_bytes.try_into().unwrap());
        let a0_hat = q_eval ^ gf128_mul_ct(delta_int, a1_int);

        let mut v_chk_bytes = [0u8; 128 * 16];
        for r in 0..128 {
            v_chk_bytes[16 * r..16 * (r + 1)].copy_from_slice(&v_tilde_chk[r].to_le_bytes());
        }
        let h_v_hat = shake256_32(&[b"InkPool-V4-Hv|", &v_chk_bytes, &a0_hat.to_le_bytes()]);
        let c_2_hat = shake256_32(&[b"InkPool-V4-Ch2|", &h_1, u_tilde, a1_bytes, &h_v_hat]);
        ct_eq_u8_slice(&c_2, &c_2_hat) == 0xFF
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_inkpool_v4_sign_all_three_toy_modes() {
        for sp in [INKPOOL_V4_MQ2_TOY, INKPOOL_V4_MQ16_TOY, INKPOOL_V4_MR4_TOY] {
            let sg = InkPoolV4Sign::new(sp);
            let (pk, sk) = sg.keygen_with_seed(b"rs-v4-sign-toy-kg");
            let sig = sg.sign_with_rand(&sk, b"phase4-unit-msg", b"rs-v4-opt");
            assert!(sg.verify(&pk, b"phase4-unit-msg", &sig), "Verify failed on {}", sp.name);
            assert!(!sg.verify(&pk, b"phase4-unit-msg!", &sig));
            let mut bad = sig.clone();
            bad[35] ^= 1;
            assert!(!sg.verify(&pk, b"phase4-unit-msg", &bad));
        }
    }

    #[test]
    fn test_mr4_128_uniform_s_and_spare_bit_malleability_rejection() {
        let sg = InkPoolV4Sign::new(INKPOOL_V4_MR4_128);
        // Verify S[0..r, 0..r] is uniformly sampled (NOT hardcoded unit upper-triangular!)
        let mut saw_non_unit_top = false;
        for i in 0..8u8 {
            let seed_w = [i.wrapping_add(1); 32];
            let (s_mat, _, _) = sg.sample_mr4_witness(&seed_w);
            if s_mat[0] != 1 || s_mat[3] != 0 || s_mat[4] != 1 || s_mat[6] != 0 || s_mat[7] != 0 || s_mat[8] != 1 {
                saw_non_unit_top = true;
                break;
            }
        }
        assert!(saw_non_unit_top, "MR4 S[0..r,0..r] must not be fixed to unit upper-triangular");

        let (pk, sk) = sg.keygen_with_seed(b"rs-edge-mr4-128-kg");
        let sig = sg.sign_with_rand(&sk, b"rs-edge-mr4-128-msg", b"rs-edge-mr4-128-op");
        assert!(sg.verify(&pk, b"rs-edge-mr4-128-msg", &sig));

        // Flip every one of the 6 trailing spare bits in d_0[35] (offset 52 + 35 = 87)
        for bit in 2..8u8 {
            let mut bad = sig.clone();
            bad[52 + 35] ^= 1u8 << bit;
            assert!(!sg.verify(&pk, b"rs-edge-mr4-128-msg", &bad));
        }
        // Flip every one of the 6 trailing spare bits in y_pk[35] (offset 32 + 35 = 67)
        for bit in 2..8u8 {
            let mut bad_pk = pk.clone();
            bad_pk[32 + 35] ^= 1u8 << bit;
            assert!(!sg.verify(&bad_pk, b"rs-edge-mr4-128-msg", &sig));
        }
        // Empty/short/oversized PK & signature must cleanly return false without panic
        assert!(!sg.verify(&[], b"m", &sig));
        assert!(!sg.verify(&pk, b"m", &[]));
        let mut over_sig = sig.clone();
        over_sig.push(0);
        assert!(!sg.verify(&pk, b"rs-edge-mr4-128-msg", &over_sig));
    }
}
