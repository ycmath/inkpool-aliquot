//! Phase 5 Axis 5C (`axis5c_privacy`): Zero-Ring, Zero-Lattice, Zero-Trapdoor, Zero-Abort
//! Constant-Time Post-Quantum Privacy Stack (`#![forbid(unsafe_code)]`, 0 external crates):
//!   1. `InkPool-LRS-128` (`H3.4` `InkPool-LRS-Tensor-128`: `53 B` MQ2 `264->424` PK + `32 B`
//!      3-round `Rain256DM` coupled-`GL_256(F_2)` Davies-Meyer Link Tag + 4D tensor one-hot
//!      degree-4 QuickSilver batched over two independently weighted `GF(2^128)` lanes
//!      (`6` VOLE masks = `96 B`) & Four-Russians LUT contraction — constant `3,890 B` compact
//!      (`tau=7`, `12.53x` vs extrapolated `48,756 B` Merkle at `R = 2^20`, `7.24x` at `R = 1,024`)
//!      / `5,162 B` fast (`tau=11`) signature for ALL `2 <= R <= 2^20 = 1,048,576`, `100%`
//!      oblivious ring scan).
//!   2. `InkPool-Blind-Sign-128` (`53 B` PK, 2-move abort-free ROS-immune blind issuance +
//!      `Rain-128` WOTS + `RainWide` 16-to-2 + `RainJive-256` + User-VOLEitH Unblind/Verify).
//!
//! 100% bit-exact parity with `phase5_horizon/analysis/axis5c_privacy_design.py`.

use crate::axis5a_sign::f2_mat_mul_tags128_public;
use crate::btree_ggm::{
    count_complete_btree_cover, expand_complete_btree, extract_complete_btree_cover,
    pack_fixed_btree_cover, reconstruct_complete_btree_leaves, unpack_fixed_btree_cover,
    BTREE_V4_DOMAIN,
};
use crate::ct::{
    ct_barrier_u128, ct_barrier_u8, ct_bit_to_mask_u128, ct_bit_to_mask_u64, ct_bit_to_mask_u8,
    ct_eq_u32, ct_eq_u8_slice, u32_mod_small_nodiv,
};
use crate::gf_ct::{
    gf128_inv_ct, gf128_mul_ct, gf128_sq_ct, tag_bits128_to_field_ct, Gf128Plan,
};
use crate::keccak_simd::ShortPrefix4x;
use crate::shake256::{shake128_once, shake256_32, shake256_once, Shake256};

// ============================================================================
// 1. Packed Binary Matrix & Public Sampling Utilities (ZERO `div`, Constant-Time)
// ============================================================================

/// Packed binary matrix over `F_2` (`rows x cols`), stored row-major with `row_bytes = cols.div_ceil(8)`.
#[derive(Clone)]
pub struct F2Matrix {
    pub rows: usize,
    pub cols: usize,
    pub row_bytes: usize,
    pub data: Vec<u8>,
}

impl F2Matrix {
    pub fn zeros(rows: usize, cols: usize) -> Self {
        let row_bytes = cols.div_ceil(8);
        Self {
            rows,
            cols,
            row_bytes,
            data: vec![0u8; rows * row_bytes],
        }
    }

    #[inline(always)]
    pub fn get_bit(&self, r: usize, c: usize) -> u8 {
        (self.data[r * self.row_bytes + (c >> 3)] >> (c & 7)) & 1
    }

    #[inline(always)]
    pub fn set_bit(&mut self, r: usize, c: usize) {
        self.data[r * self.row_bytes + (c >> 3)] |= 1u8 << (c & 7);
    }

    /// Constant-time `self * x_bits` (returns `rows` bits in `{0, 1}`).
    pub fn mul_vec_bits_ct(&self, x_bits: &[u8]) -> Vec<u8> {
        debug_assert_eq!(x_bits.len(), self.cols);
        let mut x_packed = vec![0u8; self.row_bytes];
        for (i, &b) in x_bits.iter().enumerate() {
            x_packed[i >> 3] |= (b & 1) << (i & 7);
        }
        let mut out = vec![0u8; self.rows];
        for (r, slot) in out.iter_mut().enumerate() {
            let row = &self.data[r * self.row_bytes..(r + 1) * self.row_bytes];
            let mut parity = 0u32;
            for j in 0..self.row_bytes {
                parity ^= (row[j] & x_packed[j]).count_ones();
            }
            *slot = (parity & 1) as u8;
        }
        out
    }

    /// Constant-time `self * tags` (`tags.len() == self.cols`, PUBLIC matrix x secret `u128` tags).
    pub fn mul_tags128_public(&self, tags: &[u128]) -> Vec<u128> {
        f2_mat_mul_tags128_public(&self.data, self.rows, self.row_bytes, self.cols, tags)
    }

    pub fn transpose(&self) -> Self {
        let mut t = Self::zeros(self.cols, self.rows);
        for r in 0..self.rows {
            for c in 0..self.cols {
                if self.get_bit(r, c) != 0 {
                    t.set_bit(c, r);
                }
            }
        }
        t
    }

    /// Extract submatrix containing columns `col_start..self.cols`.
    pub fn slice_cols(&self, col_start: usize) -> Self {
        let new_cols = self.cols - col_start;
        let mut out = Self::zeros(self.rows, new_cols);
        for r in 0..self.rows {
            for c in 0..new_cols {
                if self.get_bit(r, col_start + c) != 0 {
                    out.set_bit(r, c);
                }
            }
        }
        out
    }
}

/// Branchless word-level `U_2 * L * U_1` invertible binary matrix in `GL_{dim}(F_2)` (`det == 1`).
/// Matches `axis5c_privacy_design.py::sample_gl_f2_u2lu1` bit-for-bit!
pub fn sample_gl_f2_u2lu1(domain_parts: &[&[u8]], dim: usize) -> F2Matrix {
    let row_bytes = dim.div_ceil(8);
    let words_per_row = dim.div_ceil(64);
    let mut raw = vec![0u8; 3 * dim * row_bytes];
    let mut parts: Vec<&[u8]> = Vec::with_capacity(domain_parts.len() + 1);
    parts.push(b"InkPool-P5C-GL|");
    parts.extend_from_slice(domain_parts);
    shake128_once(&parts, &mut raw);

    let read_words = |r_idx: usize| -> Vec<u64> {
        let s = &raw[r_idx * row_bytes..(r_idx + 1) * row_bytes];
        let mut w = vec![0u64; words_per_row];
        for (wi, slot) in w.iter_mut().enumerate() {
            let bo = wi * 8;
            if bo < row_bytes {
                let take = (row_bytes - bo).min(8);
                let mut tmp = [0u8; 8];
                tmp[..take].copy_from_slice(&s[bo..bo + take]);
                *slot = u64::from_le_bytes(tmp);
            }
        }
        let rem = dim & 63;
        if rem != 0 {
            w[words_per_row - 1] &= (1u64 << rem) - 1;
        }
        w
    };

    let mask_strict_upper = |w: &mut [u64], r: usize| {
        let wr = r >> 6;
        let br = r & 63;
        for slot in w.iter_mut().take(wr) {
            *slot = 0;
        }
        w[wr] &= !((1u64 << br) - 1);
        w[wr] |= 1u64 << br;
    };

    let mask_strict_lower = |w: &mut [u64], r: usize| {
        let wr = r >> 6;
        let br = r & 63;
        for slot in w.iter_mut().skip(wr + 1) {
            *slot = 0;
        }
        w[wr] &= (1u64 << br) - 1;
        w[wr] |= 1u64 << br;
    };

    let mut u2 = Vec::with_capacity(dim);
    let mut l_m = Vec::with_capacity(dim);
    let mut u1 = Vec::with_capacity(dim);
    for r in 0..dim {
        let mut w2 = read_words(r);
        mask_strict_upper(&mut w2, r);
        u2.push(w2);

        let mut wl = read_words(dim + r);
        mask_strict_lower(&mut wl, r);
        l_m.push(wl);

        let mut w1 = read_words(2 * dim + r);
        mask_strict_upper(&mut w1, r);
        u1.push(w1);
    }

    // `lu1 = l_m * u1`
    let mut lu1 = vec![vec![0u64; words_per_row]; dim];
    for r in 0..dim {
        let mut acc = u1[r].clone();
        let lr = &l_m[r];
        for (k, u1_k) in u1.iter().enumerate().take(r) {
            if ((lr[k >> 6] >> (k & 63)) & 1) != 0 {
                for wi in 0..words_per_row {
                    acc[wi] ^= u1_k[wi];
                }
            }
        }
        lu1[r] = acc;
    }

    // `out = u2 * lu1`
    let mut out = F2Matrix::zeros(dim, dim);
    let mut acc = vec![0u64; words_per_row];
    for r in 0..dim {
        acc.copy_from_slice(&lu1[r]);
        let ur = &u2[r];
        for (k, lu1_k) in lu1.iter().enumerate().skip(r + 1) {
            if ((ur[k >> 6] >> (k & 63)) & 1) != 0 {
                for wi in 0..words_per_row {
                    acc[wi] ^= lu1_k[wi];
                }
            }
        }
        let dst = &mut out.data[r * row_bytes..(r + 1) * row_bytes];
        for (wi, &word) in acc.iter().enumerate() {
            let bo = wi * 8;
            if bo < row_bytes {
                let take = (row_bytes - bo).min(8);
                dst[bo..bo + take].copy_from_slice(&word.to_le_bytes()[..take]);
            }
        }
    }
    out
}

/// Deterministic public Fisher-Yates distinct subset sampler with ZERO hardware `div`!
pub fn sample_distinct_subsets_public(
    seed_parts: &[&[u8]],
    count_rows: usize,
    n_pool: usize,
    subset_size: usize,
) -> Vec<usize> {
    let total_u32 = count_rows * subset_size;
    let mut raw = vec![0u8; 4 * total_u32];
    shake128_once(seed_parts, &mut raw);
    let mut out = Vec::with_capacity(total_u32);
    let mut cur = 0usize;
    let mut perm = vec![0usize; n_pool];
    for _ in 0..count_rows {
        for (i, slot) in perm.iter_mut().enumerate() {
            *slot = i;
        }
        for i in 0..subset_size {
            let rem = n_pool - i;
            let w = u32::from_le_bytes(raw[4 * cur..4 * cur + 4].try_into().unwrap());
            cur += 1;
            let j = i + u32_mod_small_nodiv(w, rem);
            perm.swap(i, j);
        }
        out.extend_from_slice(&perm[..subset_size]);
    }
    out
}

#[inline]
pub fn bytes_to_bits_le(bytes: &[u8], n_bits: usize) -> Vec<u8> {
    let mut out = vec![0u8; n_bits];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = (bytes[i >> 3] >> (i & 7)) & 1;
    }
    out
}

#[inline]
pub fn bits_le_to_bytes(bits: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; bits.len().div_ceil(8)];
    for (i, &b) in bits.iter().enumerate() {
        out[i >> 3] |= (b & 1) << (i & 7);
    }
    out
}

#[inline]
fn xor_bytes_inplace(dst: &mut [u8], src: &[u8]) {
    let n = dst.len();
    debug_assert_eq!(src.len(), n);
    let mut i = 0usize;
    while i + 32 <= n {
        let mut da = [0u64; 4];
        let mut sb = [0u64; 4];
        for k in 0..4 {
            let o = i + 8 * k;
            da[k] = u64::from_le_bytes(dst[o..o + 8].try_into().unwrap());
            sb[k] = u64::from_le_bytes(src[o..o + 8].try_into().unwrap());
        }
        for k in 0..4 {
            da[k] ^= sb[k];
        }
        for (k, &v) in da.iter().enumerate() {
            let o = i + 8 * k;
            dst[o..o + 8].copy_from_slice(&v.to_le_bytes());
        }
        i += 32;
    }
    while i + 8 <= n {
        let a = u64::from_le_bytes(dst[i..i + 8].try_into().unwrap());
        let b = u64::from_le_bytes(src[i..i + 8].try_into().unwrap());
        dst[i..i + 8].copy_from_slice(&(a ^ b).to_le_bytes());
        i += 8;
    }
    while i < n {
        dst[i] ^= src[i];
        i += 1;
    }
}

#[inline(always)]
fn xor_and_mask_bytes_ct(dst: &mut [u8], src: &[u8], bit: u8) {
    let n = dst.len();
    debug_assert_eq!(src.len(), n);
    let m64 = ct_bit_to_mask_u64(bit as u64);
    let mut i = 0usize;
    while i + 8 <= n {
        let a = u64::from_le_bytes(dst[i..i + 8].try_into().unwrap());
        let b = u64::from_le_bytes(src[i..i + 8].try_into().unwrap());
        dst[i..i + 8].copy_from_slice(&(a ^ (b & m64)).to_le_bytes());
        i += 8;
    }
    let m8 = m64 as u8;
    while i < n {
        dst[i] ^= src[i] & m8;
        i += 1;
    }
}

// ============================================================================
// 2. Constant-Time QuickSilver Wire & Degree-2 Constraint Engine
// ============================================================================

#[derive(Clone)]
struct BitWireVec {
    is_verifier: bool,
    vals: Vec<u8>,
    tags: Vec<u128>,
    delta: u128,
}

#[derive(Clone)]
struct FieldWireVec {
    is_verifier: bool,
    vals: Vec<u128>,
    tags: Vec<u128>,
    delta: u128,
}

impl BitWireVec {
    fn len(&self) -> usize {
        self.tags.len()
    }

    fn zero(len: usize, is_verifier: bool, delta: u128) -> Self {
        Self {
            is_verifier,
            vals: if is_verifier { Vec::new() } else { vec![0u8; len] },
            tags: vec![0u128; len],
            delta,
        }
    }

    fn slice(&self, start: usize, end: usize) -> Self {
        Self {
            is_verifier: self.is_verifier,
            vals: if self.is_verifier {
                Vec::new()
            } else {
                self.vals[start..end].to_vec()
            },
            tags: self.tags[start..end].to_vec(),
            delta: self.delta,
        }
    }

    fn index(&self, idx: &[usize]) -> Self {
        let tags: Vec<u128> = idx.iter().map(|&i| self.tags[i]).collect();
        let vals = if self.is_verifier {
            Vec::new()
        } else {
            idx.iter().map(|&i| self.vals[i]).collect()
        };
        Self {
            is_verifier: self.is_verifier,
            vals,
            tags,
            delta: self.delta,
        }
    }

    fn xor_wire(&self, other: &Self) -> Self {
        debug_assert_eq!(self.len(), other.len());
        let tags: Vec<u128> = self
            .tags
            .iter()
            .zip(other.tags.iter())
            .map(|(&a, &b)| a ^ b)
            .collect();
        let vals = if self.is_verifier {
            Vec::new()
        } else {
            self.vals
                .iter()
                .zip(other.vals.iter())
                .map(|(&a, &b)| a ^ b)
                .collect()
        };
        Self {
            is_verifier: self.is_verifier,
            vals,
            tags,
            delta: self.delta,
        }
    }

    fn xor_const(&self, const_bits: &[u8]) -> Self {
        debug_assert_eq!(self.len(), const_bits.len());
        if self.is_verifier {
            let tags: Vec<u128> = self
                .tags
                .iter()
                .zip(const_bits.iter())
                .map(|(&t, &c)| t ^ (self.delta & ct_bit_to_mask_u128(c as u64)))
                .collect();
            Self {
                is_verifier: true,
                vals: Vec::new(),
                tags,
                delta: self.delta,
            }
        } else {
            let vals: Vec<u8> = self
                .vals
                .iter()
                .zip(const_bits.iter())
                .map(|(&v, &c)| v ^ c)
                .collect();
            Self {
                is_verifier: false,
                vals,
                tags: self.tags.clone(),
                delta: 0,
            }
        }
    }

    fn matmul_f2(&self, mat: &F2Matrix) -> Self {
        let new_tags = mat.mul_tags128_public(&self.tags);
        if self.is_verifier {
            Self {
                is_verifier: true,
                vals: Vec::new(),
                tags: new_tags,
                delta: self.delta,
            }
        } else {
            let new_vals = mat.mul_vec_bits_ct(&self.vals);
            Self {
                is_verifier: false,
                vals: new_vals,
                tags: new_tags,
                delta: 0,
            }
        }
    }

    fn apply_shared_mat_to_blocks(&self, mat: &F2Matrix, n_blocks: usize, blk_bits: usize) -> Self {
        debug_assert_eq!(self.len(), n_blocks * blk_bits);
        let mut new_tags = Vec::with_capacity(self.len());
        let mut new_vals = if self.is_verifier {
            Vec::new()
        } else {
            Vec::with_capacity(self.len())
        };
        for b in 0..n_blocks {
            let sl = b * blk_bits..(b + 1) * blk_bits;
            new_tags.extend_from_slice(&mat.mul_tags128_public(&self.tags[sl.clone()]));
            if !self.is_verifier {
                new_vals.extend_from_slice(&mat.mul_vec_bits_ct(&self.vals[sl]));
            }
        }
        Self {
            is_verifier: self.is_verifier,
            vals: new_vals,
            tags: new_tags,
            delta: self.delta,
        }
    }

    fn pack_gf128_lanes(&self) -> FieldWireVec {
        debug_assert_eq!(self.len() % 128, 0);
        let m_lanes = self.len() / 128;
        let mut packed_tags = Vec::with_capacity(m_lanes);
        for l in 0..m_lanes {
            packed_tags.push(tag_bits128_to_field_ct(&self.tags[128 * l..128 * (l + 1)]));
        }
        if self.is_verifier {
            FieldWireVec {
                is_verifier: true,
                vals: Vec::new(),
                tags: packed_tags,
                delta: self.delta,
            }
        } else {
            let mut packed_vals = Vec::with_capacity(m_lanes);
            for l in 0..m_lanes {
                let mut v = 0u128;
                for b in 0..128 {
                    v |= (self.vals[128 * l + b] as u128) << b;
                }
                packed_vals.push(v);
            }
            FieldWireVec {
                is_verifier: false,
                vals: packed_vals,
                tags: packed_tags,
                delta: 0,
            }
        }
    }

    fn as_gf128_scalars(&self) -> FieldWireVec {
        if self.is_verifier {
            FieldWireVec {
                is_verifier: true,
                vals: Vec::new(),
                tags: self.tags.clone(),
                delta: self.delta,
            }
        } else {
            let vals: Vec<u128> = self.vals.iter().map(|&b| b as u128).collect();
            FieldWireVec {
                is_verifier: false,
                vals,
                tags: self.tags.clone(),
                delta: 0,
            }
        }
    }

    fn concat(parts: &[&Self]) -> Self {
        let first = parts[0];
        let tot: usize = parts.iter().map(|p| p.len()).sum();
        let mut tags = Vec::with_capacity(tot);
        let mut vals = if first.is_verifier {
            Vec::new()
        } else {
            Vec::with_capacity(tot)
        };
        for p in parts {
            tags.extend_from_slice(&p.tags);
            if !first.is_verifier {
                vals.extend_from_slice(&p.vals);
            }
        }
        Self {
            is_verifier: first.is_verifier,
            vals,
            tags,
            delta: first.delta,
        }
    }

    fn pad_zero(&self, pad_len: usize) -> Self {
        if pad_len == 0 {
            return self.clone();
        }
        let z = Self::zero(pad_len, self.is_verifier, self.delta);
        Self::concat(&[self, &z])
    }

    fn xor_range_single_bit(&self, start: usize, end: usize) -> Self {
        let mut tag_acc = 0u128;
        for &t in &self.tags[start..end] {
            tag_acc ^= t;
        }
        let vals = if self.is_verifier {
            Vec::new()
        } else {
            let mut v_acc = 0u8;
            for &v in &self.vals[start..end] {
                v_acc ^= v;
            }
            vec![v_acc]
        };
        Self {
            is_verifier: self.is_verifier,
            vals,
            tags: vec![tag_acc],
            delta: self.delta,
        }
    }
}

impl FieldWireVec {
    fn len(&self) -> usize {
        self.tags.len()
    }

    fn xor_wire(&self, other: &Self) -> Self {
        debug_assert_eq!(self.len(), other.len());
        let tags: Vec<u128> = self
            .tags
            .iter()
            .zip(other.tags.iter())
            .map(|(&a, &b)| a ^ b)
            .collect();
        let vals = if self.is_verifier {
            Vec::new()
        } else {
            self.vals
                .iter()
                .zip(other.vals.iter())
                .map(|(&a, &b)| a ^ b)
                .collect()
        };
        Self {
            is_verifier: self.is_verifier,
            vals,
            tags,
            delta: self.delta,
        }
    }
}

struct QuickSilverBuilder {
    is_verifier: bool,
    delta: u128,
    x_vals: Vec<u128>,
    x_tags: Vec<u128>,
    y_vals: Vec<u128>,
    y_tags: Vec<u128>,
    l_vals: Vec<u128>,
    l_tags: Vec<u128>,
    c_consts: Vec<u128>,
}

impl QuickSilverBuilder {
    fn new(is_verifier: bool, delta: u128) -> Self {
        Self {
            is_verifier,
            delta,
            x_vals: Vec::new(),
            x_tags: Vec::new(),
            y_vals: Vec::new(),
            y_tags: Vec::new(),
            l_vals: Vec::new(),
            l_tags: Vec::new(),
            c_consts: Vec::new(),
        }
    }

    fn total_constraints(&self) -> usize {
        self.l_tags.len()
    }

    fn add_quad_batch(
        &mut self,
        x_w: &FieldWireVec,
        y_w: &FieldWireVec,
        l_w: Option<&FieldWireVec>,
        c_const: Option<&[u128]>,
    ) {
        let n = x_w.len();
        debug_assert_eq!(y_w.len(), n);
        self.x_tags.extend_from_slice(&x_w.tags);
        self.y_tags.extend_from_slice(&y_w.tags);
        if let Some(lw) = l_w {
            self.l_tags.extend_from_slice(&lw.tags);
        } else {
            self.l_tags.resize(self.l_tags.len() + n, 0);
        }
        if let Some(cc) = c_const {
            self.c_consts.extend_from_slice(cc);
        } else {
            self.c_consts.resize(self.c_consts.len() + n, 0);
        }
        if !self.is_verifier {
            self.x_vals.extend_from_slice(&x_w.vals);
            self.y_vals.extend_from_slice(&y_w.vals);
            if let Some(lw) = l_w {
                self.l_vals.extend_from_slice(&lw.vals);
            } else {
                self.l_vals.resize(self.l_vals.len() + n, 0);
            }
        }
    }

    fn add_linear_zero_batch(&mut self, l_w: &FieldWireVec, c_const: Option<&[u128]>) {
        let n = l_w.len();
        if n == 0 {
            return;
        }
        self.x_tags.resize(self.x_tags.len() + n, 0);
        self.y_tags.resize(self.y_tags.len() + n, 0);
        self.l_tags.extend_from_slice(&l_w.tags);
        if let Some(cc) = c_const {
            self.c_consts.extend_from_slice(cc);
        } else {
            self.c_consts.resize(self.c_consts.len() + n, 0);
        }
        if !self.is_verifier {
            self.x_vals.resize(self.x_vals.len() + n, 0);
            self.y_vals.resize(self.y_vals.len() + n, 0);
            self.l_vals.extend_from_slice(&l_w.vals);
        }
    }

    fn finalize_prover(
        &self,
        chi: &[u128],
        u_star: u128,
        v_star: u128,
        extra_a0: u128,
        extra_a1: u128,
    ) -> ([u8; 16], [u8; 16]) {
        let n = self.total_constraints();
        debug_assert_eq!(chi.len(), n);
        let mut a0 = v_star ^ extra_a0;
        let mut a1 = u_star ^ extra_a1;
        for (i, &c_i) in chi.iter().enumerate().take(n) {
            let term_a0 = gf128_mul_ct(self.x_tags[i], self.y_tags[i]);
            let term_a1 = gf128_mul_ct(self.x_tags[i], self.y_vals[i])
                ^ gf128_mul_ct(self.x_vals[i], self.y_tags[i])
                ^ self.l_tags[i];
            let plan_c = Gf128Plan::new(c_i);
            a0 ^= plan_c.mul_ct(term_a0);
            a1 ^= plan_c.mul_ct(term_a1);
        }
        (a0.to_le_bytes(), a1.to_le_bytes())
    }

    fn finalize_verifier(
        &self,
        chi: &[u128],
        q_star: u128,
        a1_bytes: &[u8; 16],
        extra_q_eval: u128,
    ) -> [u8; 16] {
        let n = self.total_constraints();
        debug_assert_eq!(chi.len(), n);
        let plan_d1 = Gf128Plan::new(self.delta);
        let plan_d2 = Gf128Plan::new(gf128_sq_ct(self.delta));
        let mut q_acc = q_star ^ extra_q_eval;
        for (i, &c_i) in chi.iter().enumerate().take(n) {
            let e_i = gf128_mul_ct(self.x_tags[i], self.y_tags[i])
                ^ plan_d1.mul_ct(self.l_tags[i])
                ^ plan_d2.mul_ct(self.c_consts[i]);
            q_acc ^= gf128_mul_ct(c_i, e_i);
        }
        let a1 = u128::from_le_bytes(*a1_bytes);
        let a0_hat = q_acc ^ plan_d1.mul_ct(a1);
        a0_hat.to_le_bytes()
    }
}

// ============================================================================
// 3. Arithmetized Symmetric Gadgets (`RainJive-256`, `Rain-128`, `RainWide`)
// ============================================================================

fn eval_nyberg_sbox_batch_ct(x_bits_flat: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let m_sbox = x_bits_flat.len() / 128;
    let mut y_bits = vec![0u8; 128 * m_sbox];
    let mut z_bits = vec![0u8; m_sbox];
    for s in 0..m_sbox {
        let mut xv = 0u128;
        for b in 0..128 {
            xv |= (x_bits_flat[128 * s + b] as u128) << b;
        }
        let (yv, zv) = gf128_inv_ct(xv);
        for b in 0..128 {
            y_bits[128 * s + b] = ((yv >> b) & 1) as u8;
        }
        z_bits[s] = zv;
    }
    let mut wit = Vec::with_capacity(129 * m_sbox);
    wit.extend_from_slice(&y_bits);
    wit.extend_from_slice(&z_bits);
    (y_bits, wit)
}

fn add_nyberg_sbox_batch_qs(
    cb: &mut QuickSilverBuilder,
    x_lanes: &FieldWireVec,
    sbox_wit_bits: &BitWireVec,
) -> BitWireVec {
    let m_sbox = x_lanes.len();
    debug_assert_eq!(sbox_wit_bits.len(), 129 * m_sbox);
    let y_bits = sbox_wit_bits.slice(0, 128 * m_sbox);
    let z_bits = sbox_wit_bits.slice(128 * m_sbox, 129 * m_sbox);
    let y_lanes = y_bits.pack_gf128_lanes();
    let z_scalars = z_bits.as_gf128_scalars();
    let ones = vec![1u128; m_sbox];
    cb.add_quad_batch(x_lanes, &y_lanes, Some(&z_scalars), Some(&ones));
    cb.add_quad_batch(x_lanes, &z_scalars, None, None);
    cb.add_quad_batch(&y_lanes, &z_scalars, None, None);
    y_bits
}

#[derive(Clone)]
pub struct RainJive256Engine {
    crs_tag: Vec<u8>,
    pub r_rounds: usize,
    mats: Vec<F2Matrix>,
}

impl RainJive256Engine {
    pub fn new(crs_tag: &[u8], r_rounds: usize) -> Self {
        let mats = (0..r_rounds)
            .map(|r| {
                let r_le = (r as u16).to_le_bytes();
                sample_gl_f2_u2lu1(&[crs_tag, b"|M|", &r_le], 512)
            })
            .collect();
        Self {
            crs_tag: crs_tag.to_vec(),
            r_rounds,
            mats,
        }
    }

    pub fn wit_bits_per_call(&self) -> usize {
        self.r_rounds * 4 * 129
    }

    fn round_constants(&self, domain: &[u8]) -> Vec<Vec<u8>> {
        let mut raw = vec![0u8; self.r_rounds * 64];
        shake256_once(&[b"RainJive256-RC|", &self.crs_tag, b"|", domain], &mut raw);
        (0..self.r_rounds)
            .map(|r| bytes_to_bits_le(&raw[r * 64..(r + 1) * 64], 512))
            .collect()
    }

    pub fn eval_no_wit(&self, in_bits512: &[u8], domain: &[u8], extra_tweak: Option<&[u8]>) -> Vec<u8> {
        let rcs = self.round_constants(domain);
        let mut state: Vec<u8> = in_bits512
            .iter()
            .zip(rcs[0].iter())
            .map(|(&a, &b)| a ^ b)
            .collect();
        if let Some(tw) = extra_tweak {
            for (s, &t) in state.iter_mut().zip(tw.iter()) {
                *s ^= t;
            }
        }
        for r in 0..self.r_rounds {
            let (y_bits, _) = eval_nyberg_sbox_batch_ct(&state);
            let mut mixed = self.mats[r].mul_vec_bits_ct(&y_bits);
            if r + 1 < self.r_rounds {
                for (m, &rc) in mixed.iter_mut().zip(rcs[r + 1].iter()) {
                    *m ^= rc;
                }
            }
            state = mixed;
        }
        (0..256)
            .map(|i| state[i] ^ in_bits512[i] ^ in_bits512[256 + i])
            .collect()
    }

    pub fn eval_with_witness(
        &self,
        in_bits512: &[u8],
        domain: &[u8],
        extra_tweak: Option<&[u8]>,
    ) -> (Vec<u8>, Vec<u8>) {
        let rcs = self.round_constants(domain);
        let mut state: Vec<u8> = in_bits512
            .iter()
            .zip(rcs[0].iter())
            .map(|(&a, &b)| a ^ b)
            .collect();
        if let Some(tw) = extra_tweak {
            for (s, &t) in state.iter_mut().zip(tw.iter()) {
                *s ^= t;
            }
        }
        let mut wit = Vec::with_capacity(self.wit_bits_per_call());
        for r in 0..self.r_rounds {
            let (y_bits, w_r) = eval_nyberg_sbox_batch_ct(&state);
            wit.extend_from_slice(&w_r);
            let mut mixed = self.mats[r].mul_vec_bits_ct(&y_bits);
            if r + 1 < self.r_rounds {
                for (m, &rc) in mixed.iter_mut().zip(rcs[r + 1].iter()) {
                    *m ^= rc;
                }
            }
            state = mixed;
        }
        let out256: Vec<u8> = (0..256)
            .map(|i| state[i] ^ in_bits512[i] ^ in_bits512[256 + i])
            .collect();
        (out256, wit)
    }

    fn verify_in_qs(
        &self,
        cb: &mut QuickSilverBuilder,
        in_wire512: &BitWireVec,
        wit_wire: &BitWireVec,
        domain: &[u8],
        extra_tweak_wire: Option<&BitWireVec>,
    ) -> BitWireVec {
        let rcs = self.round_constants(domain);
        let mut state = in_wire512.xor_const(&rcs[0]);
        if let Some(tw) = extra_tweak_wire {
            state = state.xor_wire(tw);
        }
        let step_w = 4 * 129;
        for r in 0..self.r_rounds {
            let w_r = wit_wire.slice(r * step_w, (r + 1) * step_w);
            let y_bits = add_nyberg_sbox_batch_qs(cb, &state.pack_gf128_lanes(), &w_r);
            let mixed = y_bits.matmul_f2(&self.mats[r]);
            state = if r + 1 < self.r_rounds {
                mixed.xor_const(&rcs[r + 1])
            } else {
                mixed
            };
        }
        state
            .slice(0, 256)
            .xor_wire(&in_wire512.slice(0, 256))
            .xor_wire(&in_wire512.slice(256, 512))
    }
}

/// Parallel `r_rounds`-round single-lane `Rain-128` Davies-Meyer OWF (`128b -> 128b`)
/// with round-distinct per-slot tweaks `t_{r, idx} = M_{slot, r} @ bits(idx)` injected before EVERY
/// round's Nyberg S-box (`r = 0..r_rounds-1`, closing `ZD-P5C-RAIN128-EVENMANSOUR-CARRYRESET`).
#[derive(Clone)]
pub struct Rain128BatchEngine {
    pub n_chains: usize,
    pub d_iss: usize,
    pub r_rounds: usize,
    mats: Vec<F2Matrix>,
    chain_rcs: Vec<Vec<u8>>, // [r_rounds] of `n_chains * 128` bits
    slot_tweak_mats: Vec<F2Matrix>, // [r_rounds] of `128 x d_iss`
}

impl Rain128BatchEngine {
    pub fn new(pk_seed: &[u8; 32], n_chains: usize, d_iss: usize, r_rounds: usize) -> Self {
        let mats = (0..r_rounds)
            .map(|r| {
                let r_le = (r as u16).to_le_bytes();
                sample_gl_f2_u2lu1(&[b"Rain128-M|", pk_seed, &r_le], 128)
            })
            .collect();
        let mut rc_raw = vec![0u8; r_rounds * n_chains * 16];
        shake256_once(&[b"Rain128-ChainRC|", pk_seed], &mut rc_raw);
        let chain_rcs = (0..r_rounds)
            .map(|r| {
                let sl = &rc_raw[r * n_chains * 16..(r + 1) * n_chains * 16];
                bytes_to_bits_le(sl, n_chains * 128)
            })
            .collect();

        let n_cols_stride = d_iss.max(1);
        let mut slot_raw = vec![0u8; r_rounds * n_cols_stride * 16];
        shake256_once(&[b"Rain128-SlotTweak|", pk_seed], &mut slot_raw);
        let mut slot_tweak_mats = Vec::with_capacity(r_rounds);
        for r in 0..r_rounds {
            let mut mat_r = F2Matrix::zeros(128, d_iss);
            for col in 0..d_iss {
                let off = (r * n_cols_stride + col) * 16;
                let bits = bytes_to_bits_le(&slot_raw[off..off + 16], 128);
                for (row, &b) in bits.iter().enumerate() {
                    if b != 0 {
                        mat_r.set_bit(row, col);
                    }
                }
            }
            slot_tweak_mats.push(mat_r);
        }

        Self {
            n_chains,
            d_iss,
            r_rounds,
            mats,
            chain_rcs,
            slot_tweak_mats,
        }
    }

    pub fn sbox_wit_bits_total(&self) -> usize {
        self.r_rounds * self.n_chains * 129
    }

    pub fn slot_tweak_bits128(&self, slot_idx: usize, r: usize) -> Vec<u8> {
        if self.d_iss == 0 {
            return vec![0u8; 128];
        }
        let idx_bits: Vec<u8> = (0..self.d_iss).map(|u| ((slot_idx >> u) & 1) as u8).collect();
        self.slot_tweak_mats[r].mul_vec_bits_ct(&idx_bits)
    }

    pub fn eval_all_chains_with_witness(
        &self,
        s_bits_flat: &[u8],
        slot_idx: usize,
    ) -> (Vec<u8>, Vec<u8>) {
        let nc = self.n_chains;
        let mut cur = s_bits_flat.to_vec();
        let mut state = vec![0u8; nc * 128];
        let mut wit = Vec::with_capacity(self.sbox_wit_bits_total());
        for r in 0..self.r_rounds {
            let stweak_r = self.slot_tweak_bits128(slot_idx, r);
            for c in 0..nc {
                let base = c * 128;
                for (b, &tw_b) in stweak_r.iter().enumerate() {
                    let idx = base + b;
                    state[idx] = cur[idx] ^ self.chain_rcs[r][idx] ^ tw_b;
                }
            }
            let (y_flat, w_r) = eval_nyberg_sbox_batch_ct(&state);
            wit.extend_from_slice(&w_r);
            for c in 0..nc {
                let base = c * 128;
                let mixed = self.mats[r].mul_vec_bits_ct(&y_flat[base..base + 128]);
                cur[base..base + 128].copy_from_slice(&mixed);
            }
        }
        for (dst, &sb) in cur.iter_mut().zip(s_bits_flat.iter()) {
            *dst ^= sb;
        }
        (cur, wit)
    }

    fn verify_all_chains_in_qs(
        &self,
        cb: &mut QuickSilverBuilder,
        s_wire_flat: &BitWireVec,
        sbox_wit_wire: &BitWireVec,
        slot_idx_bits_wire: &BitWireVec,
    ) -> FieldWireVec {
        let nc = self.n_chains;
        let tile_idx: Vec<usize> = (0..nc).flat_map(|_| 0..128).collect();
        let step_w = nc * 129;
        let mut cur = s_wire_flat.clone();
        for r in 0..self.r_rounds {
            let stweak_r = slot_idx_bits_wire
                .matmul_f2(&self.slot_tweak_mats[r])
                .index(&tile_idx);
            let state = cur.xor_const(&self.chain_rcs[r]).xor_wire(&stweak_r);
            let w_r = sbox_wit_wire.slice(r * step_w, (r + 1) * step_w);
            let y_flat = add_nyberg_sbox_batch_qs(cb, &state.pack_gf128_lanes(), &w_r);
            cur = y_flat.apply_shared_mat_to_blocks(&self.mats[r], nc, 128);
        }
        cur.xor_wire(s_wire_flat).pack_gf128_lanes()
    }
}

#[derive(Clone)]
struct RainWideTreeCompressor {
    n_in_lanes: usize,
    n_blocks_l1: usize,
    padded_l1_lanes: usize,
    n_blocks_l2: usize,
    mat16_r0: F2Matrix,
    mat16_r1: F2Matrix,
    rcs16: [Vec<Vec<u8>>; 2], // [2][n_blocks_l1 + 2] of 2048 bits
    final_jive: RainJive256Engine,
}

impl RainWideTreeCompressor {
    fn new(pk_seed: &[u8; 32], n_in_lanes: usize) -> Self {
        let n_blocks_l1 = n_in_lanes.div_ceil(16);
        let padded_l1_lanes = n_blocks_l1 * 16;
        let l2_in = 2 * n_blocks_l1;
        let n_blocks_l2 = if l2_in > 4 { l2_in.div_ceil(16) } else { 0 };
        let mat16_r0 = sample_gl_f2_u2lu1(&[b"RainWide16-M0|", pk_seed], 2048);
        let mat16_r1 = sample_gl_f2_u2lu1(&[b"RainWide16-M1|", pk_seed], 2048);

        let n_rc_blks = n_blocks_l1 + 2;
        let mut rc_raw = vec![0u8; 2 * n_rc_blks * 256];
        shake256_once(&[b"RainWide16-RC|", pk_seed], &mut rc_raw);
        let rcs0: Vec<Vec<u8>> = (0..n_rc_blks)
            .map(|b| bytes_to_bits_le(&rc_raw[b * 256..(b + 1) * 256], 2048))
            .collect();
        let rcs1: Vec<Vec<u8>> = (0..n_rc_blks)
            .map(|b| {
                let off = (n_rc_blks + b) * 256;
                bytes_to_bits_le(&rc_raw[off..off + 256], 2048)
            })
            .collect();

        let mut fin_tag = Vec::with_capacity(b"RainWide-Fin|".len() + 32);
        fin_tag.extend_from_slice(b"RainWide-Fin|");
        fin_tag.extend_from_slice(pk_seed);
        let final_jive = RainJive256Engine::new(&fin_tag, 3);

        Self {
            n_in_lanes,
            n_blocks_l1,
            padded_l1_lanes,
            n_blocks_l2,
            mat16_r0,
            mat16_r1,
            rcs16: [rcs0, rcs1],
            final_jive,
        }
    }

    fn wit_bits_total(&self) -> usize {
        let n16_calls = self.n_blocks_l1 + self.n_blocks_l2;
        n16_calls * (2 * 16 * 129) + self.final_jive.wit_bits_per_call()
    }

    fn eval_16to2_batch(&self, blocks_flat: &[u8], nb: usize, blk_offset: usize) -> (Vec<u8>, Vec<u8>) {
        let mut s0 = vec![0u8; nb * 2048];
        for b in 0..nb {
            let rc = &self.rcs16[0][blk_offset + b];
            for i in 0..2048 {
                s0[b * 2048 + i] = blocks_flat[b * 2048 + i] ^ rc[i];
            }
        }
        let (y0_flat, w0) = eval_nyberg_sbox_batch_ct(&s0);
        let mut s1 = vec![0u8; nb * 2048];
        for b in 0..nb {
            let m0 = self.mat16_r0.mul_vec_bits_ct(&y0_flat[b * 2048..(b + 1) * 2048]);
            let rc = &self.rcs16[1][blk_offset + b];
            for i in 0..2048 {
                s1[b * 2048 + i] = m0[i] ^ rc[i];
            }
        }
        let (y1_flat, w1) = eval_nyberg_sbox_batch_ct(&s1);
        let mut out = vec![0u8; nb * 256];
        for b in 0..nb {
            let m1 = self.mat16_r1.mul_vec_bits_ct(&y1_flat[b * 2048..(b + 1) * 2048]);
            let in_b = &blocks_flat[b * 2048..(b + 1) * 2048];
            for u in 0..128 {
                let mut ff0 = 0u8;
                let mut ff1 = 0u8;
                for k in 0..8 {
                    ff0 ^= in_b[(2 * k) * 128 + u];
                    ff1 ^= in_b[(2 * k + 1) * 128 + u];
                }
                out[b * 256 + u] = m1[u] ^ ff0;
                out[b * 256 + 128 + u] = m1[128 + u] ^ ff1;
            }
        }
        let mut wit = Vec::with_capacity(w0.len() + w1.len());
        wit.extend_from_slice(&w0);
        wit.extend_from_slice(&w1);
        (out, wit)
    }

    fn eval_with_witness(&self, in_bits: &[u8]) -> (Vec<u8>, Vec<u8>) {
        debug_assert_eq!(in_bits.len(), 128 * self.n_in_lanes);
        let mut cur = in_bits.to_vec();
        cur.resize(128 * self.padded_l1_lanes, 0);
        let mut wit = Vec::with_capacity(self.wit_bits_total());

        let (c1, w1) = self.eval_16to2_batch(&cur, self.n_blocks_l1, 0);
        wit.extend_from_slice(&w1);
        cur = c1;

        if self.n_blocks_l2 > 0 {
            cur.resize(self.n_blocks_l2 * 2048, 0);
            let (c2, w2) = self.eval_16to2_batch(&cur, self.n_blocks_l2, self.n_blocks_l1);
            wit.extend_from_slice(&w2);
            cur = c2;
        }
        cur.resize(512, 0);
        let (leaf256, w_fin) = self.final_jive.eval_with_witness(&cur, b"WideFin", None);
        wit.extend_from_slice(&w_fin);
        (leaf256, wit)
    }

    fn verify_16to2_batch_qs(
        &self,
        cb: &mut QuickSilverBuilder,
        in_wire: &BitWireVec,
        wit_wire: &BitWireVec,
        nb: usize,
        blk_offset: usize,
    ) -> BitWireVec {
        let mut rc0 = Vec::with_capacity(nb * 2048);
        let mut rc1 = Vec::with_capacity(nb * 2048);
        for b in 0..nb {
            rc0.extend_from_slice(&self.rcs16[0][blk_offset + b]);
            rc1.extend_from_slice(&self.rcs16[1][blk_offset + b]);
        }
        let half_w = nb * 16 * 129;
        let s0 = in_wire.xor_const(&rc0);
        let y0 = add_nyberg_sbox_batch_qs(cb, &s0.pack_gf128_lanes(), &wit_wire.slice(0, half_w));
        let m0 = y0.apply_shared_mat_to_blocks(&self.mat16_r0, nb, 2048);
        let s1 = m0.xor_const(&rc1);
        let y1 = add_nyberg_sbox_batch_qs(
            cb,
            &s1.pack_gf128_lanes(),
            &wit_wire.slice(half_w, 2 * half_w),
        );
        let m1 = y1.apply_shared_mat_to_blocks(&self.mat16_r1, nb, 2048);

        let keep_idx: Vec<usize> = (0..nb).flat_map(|b| (0..256).map(move |u| b * 2048 + u)).collect();
        let mut out = m1.index(&keep_idx);
        for k in 0..8 {
            let mut ev_idx = Vec::with_capacity(nb * 256);
            for b in 0..nb {
                for u in 0..128 {
                    ev_idx.push(b * 2048 + (2 * k) * 128 + u);
                }
                for u in 0..128 {
                    ev_idx.push(b * 2048 + (2 * k + 1) * 128 + u);
                }
            }
            out = out.xor_wire(&in_wire.index(&ev_idx));
        }
        out
    }

    fn verify_in_qs(
        &self,
        cb: &mut QuickSilverBuilder,
        in_wire: &BitWireVec,
        wit_wire: &BitWireVec,
    ) -> BitWireVec {
        let pad_bits = 128 * self.padded_l1_lanes - in_wire.len();
        let mut cur = in_wire.pad_zero(pad_bits);
        let mut w_off = 0usize;
        let w_l1_len = self.n_blocks_l1 * 2 * 16 * 129;
        cur = self.verify_16to2_batch_qs(
            cb,
            &cur,
            &wit_wire.slice(w_off, w_off + w_l1_len),
            self.n_blocks_l1,
            0,
        );
        w_off += w_l1_len;

        if self.n_blocks_l2 > 0 {
            let pad2 = self.n_blocks_l2 * 2048 - cur.len();
            let cur2 = cur.pad_zero(pad2);
            let w_l2_len = self.n_blocks_l2 * 2 * 16 * 129;
            cur = self.verify_16to2_batch_qs(
                cb,
                &cur2,
                &wit_wire.slice(w_off, w_off + w_l2_len),
                self.n_blocks_l2,
                self.n_blocks_l1,
            );
            w_off += w_l2_len;
        }
        let pad_fin = 512 - cur.len();
        let fin_in = cur.pad_zero(pad_fin);
        self.final_jive
            .verify_in_qs(cb, &fin_in, &wit_wire.slice(w_off, wit_wire.len()), b"WideFin", None)
    }
}

// ============================================================================
// 4. Streaming VOLEitH Harness over F_{2^128} (`Keccak-4x` Accelerated!)
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub struct VoleithProfile {
    pub tau: usize,
    pub k_depths: [usize; 16],
    pub t_open: usize,
    pub w_grind: usize,
}

impl VoleithProfile {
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
    pub const fn proof_bytes(&self, wit_bytes: usize) -> usize {
        let ell_bytes = wit_bytes + 32;
        16 + 4 + 32 + wit_bytes + 16 + 16 + (self.tau - 1) * ell_bytes + self.t_open * 16 + self.tau * 32
    }
}

pub const VOLE_P5C_TOY: VoleithProfile = VoleithProfile {
    tau: 6,
    k_depths: [5, 5, 5, 5, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 25,
    w_grind: 3,
};

pub const VOLE_P5C_128: VoleithProfile = VoleithProfile {
    tau: 8,
    k_depths: [15, 15, 15, 15, 14, 14, 14, 14, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 102,
    w_grind: 13,
};

pub const VOLE_P5C_128F: VoleithProfile = VoleithProfile {
    tau: 11,
    k_depths: [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 0, 0, 0, 0],
    t_open: 107,
    w_grind: 8,
};

fn check_grind_p5c(prof: &VoleithProfile, dig: &[u8]) -> Option<(Vec<usize>, Vec<u32>, u128, usize)> {
    let pow_val = u32::from_le_bytes(dig[0..4].try_into().unwrap());
    if prof.w_grind > 0 && (pow_val & ((1u32 << prof.w_grind) - 1)) != 0 {
        return None;
    }
    let mut chal16 = [0u8; 16];
    let chal_bytes = dig.len() - 4;
    chal16[..chal_bytes].copy_from_slice(&dig[4..]);
    let b_chal = prof.b_chal_bits();
    let mask = if b_chal == 128 { u128::MAX } else { (1u128 << b_chal) - 1 };
    let chal_int = u128::from_le_bytes(chal16) & mask;
    if chal_int == 0 {
        return None;
    }
    let mut deltas = Vec::with_capacity(prof.tau);
    let mut punctures = Vec::with_capacity(prof.tau);
    let mut bit_off = 0usize;
    for (e, &k_e) in prof.k_slice().iter().enumerate() {
        let d_e = ((chal_int >> bit_off) as usize) & ((1usize << k_e) - 1);
        deltas.push(d_e);
        punctures.push(prof.leaf_pos(e, d_e) as u32);
        bit_off += k_e;
    }
    let cov_len = count_complete_btree_cover(prof.btree_leaves(), &punctures);
    if cov_len > prof.t_open {
        return None;
    }
    Some((deltas, punctures, chal_int, cov_len))
}

fn grind_p5c_4x(
    prof: &VoleithProfile,
    domain_prefix: &[u8],
    c_2: &[u8; 32],
) -> (u32, Vec<usize>, Vec<u32>, u128, usize) {
    let n_bytes = 4 + prof.b_chal_bits().div_ceil(8);
    let pref = ShortPrefix4x::<136>::new(&[domain_prefix, b"|Grind|", c_2]);
    let mut d0 = [0u8; 24];
    let mut d1 = [0u8; 24];
    let mut d2 = [0u8; 24];
    let mut d3 = [0u8; 24];
    let w_mask = if prof.w_grind == 0 { 0u32 } else { (1u32 << prof.w_grind) - 1 };
    let mut nonce = 0u32;
    loop {
        let n0 = nonce.to_le_bytes();
        let n1 = nonce.wrapping_add(1).to_le_bytes();
        let n2 = nonce.wrapping_add(2).to_le_bytes();
        let n3 = nonce.wrapping_add(3).to_le_bytes();
        pref.eval_4x(
            [&n0, &n1, &n2, &n3],
            [
                &mut d0[..n_bytes],
                &mut d1[..n_bytes],
                &mut d2[..n_bytes],
                &mut d3[..n_bytes],
            ],
        );
        for (off, dig) in [&d0[..n_bytes], &d1[..n_bytes], &d2[..n_bytes], &d3[..n_bytes]]
            .into_iter()
            .enumerate()
        {
            if w_mask != 0 {
                let pv = u32::from_le_bytes(dig[0..4].try_into().unwrap());
                if (pv & w_mask) != 0 {
                    continue;
                }
            }
            if let Some((deltas, puncs, delta_int, cov_len)) = check_grind_p5c(prof, dig) {
                return (nonce.wrapping_add(off as u32), deltas, puncs, delta_int, cov_len);
            }
        }
        nonce = nonce.checked_add(4).expect("PoW grinding exhausted u32 nonce space");
    }
}

fn compute_u_tilde_p5c_ct(
    h_chk_raw: &[u8],
    main_bytes: usize,
    u_main_bytes: &[u8],
    u_chk_bytes: &[u8],
) -> [u8; 16] {
    let mut out = [0u8; 16];
    for row in 0..128 {
        let h_row = &h_chk_raw[row * main_bytes..(row + 1) * main_bytes];
        let mut parity = 0u32;
        for j in 0..main_bytes {
            parity ^= (h_row[j] & u_main_bytes[j]).count_ones();
        }
        let u_chk_bit = ((u_chk_bytes[row >> 3] >> (row & 7)) & 1) as u32;
        out[row >> 3] |= (((parity ^ u_chk_bit) & 1) as u8) << (row & 7);
    }
    out
}

fn voleith_prove_streaming<F>(
    prof: &VoleithProfile,
    domain_prefix: &[u8],
    stmt_binding: &[u8],
    w_bits_raw: &[u8],
    rho48: &[u8; 48],
    mut build_qs_fn: F,
) -> Vec<u8>
where
    F: FnMut(&mut QuickSilverBuilder, &BitWireVec, &[u8; 32]) -> (u128, u128),
{
    let wit_bits = w_bits_raw.len();
    let wit_bytes = wit_bits.div_ceil(8);
    let wp = wit_bytes * 8;
    let pad_zero_bits = wp - wit_bits;
    let ell_vole = wp + 256;
    let ell_bytes = ell_vole / 8;

    let mut w_padded = vec![0u8; wp];
    w_padded[..wit_bits].copy_from_slice(w_bits_raw);
    let w_bytes = bits_le_to_bytes(&w_padded);

    let mut salt16 = [0u8; 16];
    let mut root_seed = [0u8; 16];
    salt16.copy_from_slice(&rho48[0..16]);
    root_seed.copy_from_slice(&rho48[16..32]);

    let n_leaves = prof.btree_leaves();
    let tree = expand_complete_btree(BTREE_V4_DOMAIN, &salt16, 0, &root_seed, n_leaves);
    let raw_leaves = &tree[n_leaves..2 * n_leaves];

    let mut pos_to_rep = vec![0u8; n_leaves];
    let mut pos_to_vat = vec![0u32; n_leaves];
    for (e, &k_e) in prof.k_slice().iter().enumerate() {
        for d in 0..(1usize << k_e) {
            let p_idx = prof.leaf_pos(e, d);
            pos_to_rep[p_idx] = e as u8;
            pos_to_vat[p_idx] = d as u32;
        }
    }
    let mut rep_bit_base = [0usize; 16];
    for e in 1..prof.tau {
        rep_bit_base[e] = rep_bit_base[e - 1] + prof.k_depths[e - 1];
    }

    let mut u_rounds = vec![0u8; prof.tau * ell_bytes];
    let mut v_cols_bytes = vec![0u8; 128 * ell_bytes];
    let mut coms_all = vec![[0u8; 32]; n_leaves];

    let mut com_xof = Shake256::new();
    com_xof.absorb(domain_prefix);
    com_xof.absorb(b"|Com|");

    let out_len = ell_bytes + 32;
    let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-P5C-Leaf|", &salt16]);
    let mut o0 = vec![0u8; out_len];
    let mut o1 = vec![0u8; out_len];
    let mut o2 = vec![0u8; out_len];
    let mut o3 = vec![0u8; out_len];

    let mut fold_one = |pos: usize, ob: &[u8]| {
        let e = pos_to_rep[pos] as usize;
        let d = pos_to_vat[pos] as usize;
        let k_e = prof.k_depths[e];
        let b_base = rep_bit_base[e];
        let leaf_u = &ob[..ell_bytes];
        xor_bytes_inplace(&mut u_rounds[e * ell_bytes..(e + 1) * ell_bytes], leaf_u);
        for beta in 0..k_e {
            if ((d >> beta) & 1) != 0 {
                let dst = &mut v_cols_bytes[(b_base + beta) * ell_bytes..(b_base + beta + 1) * ell_bytes];
                xor_bytes_inplace(dst, leaf_u);
            }
        }
        coms_all[pos].copy_from_slice(&ob[ell_bytes..out_len]);
        com_xof.absorb(&coms_all[pos]);
    };

    let mut pos = 0usize;
    while pos + 4 <= n_leaves {
        let mut s0 = [0u8; 20];
        let mut s1 = [0u8; 20];
        let mut s2 = [0u8; 20];
        let mut s3 = [0u8; 20];
        for (off, buf) in [&mut s0, &mut s1, &mut s2, &mut s3].into_iter().enumerate() {
            let pi = pos + off;
            buf[0..4].copy_from_slice(&(pi as u32).to_le_bytes());
            buf[4..20].copy_from_slice(&raw_leaves[pi]);
        }
        leaf_pref.eval_4x([&s0, &s1, &s2, &s3], [&mut o0, &mut o1, &mut o2, &mut o3]);
        fold_one(pos, &o0);
        fold_one(pos + 1, &o1);
        fold_one(pos + 2, &o2);
        fold_one(pos + 3, &o3);
        pos += 4;
    }
    while pos < n_leaves {
        let pos_le = (pos as u32).to_le_bytes();
        shake128_once(&[b"InkPool-P5C-Leaf|", &salt16, &pos_le, &raw_leaves[pos]], &mut o0);
        fold_one(pos, &o0);
        pos += 1;
    }

    let mut h_com = [0u8; 32];
    com_xof.squeeze(&mut h_com);

    let mut v_tags = vec![0u128; ell_vole];
    let b_chal = prof.b_chal_bits();
    for bit_col in 0..b_chal {
        let col = &v_cols_bytes[bit_col * ell_bytes..(bit_col + 1) * ell_bytes];
        for w in 0..ell_vole {
            let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
            v_tags[w] |= bit << bit_col;
        }
    }

    let u0 = &u_rounds[0..ell_bytes];
    let mut d_0 = vec![0u8; wit_bytes];
    for i in 0..wit_bytes {
        d_0[i] = w_bytes[i] ^ u0[i];
    }
    let mut c_corrs = vec![0u8; (prof.tau - 1) * ell_bytes];
    for e in 1..prof.tau {
        let ue = &u_rounds[e * ell_bytes..(e + 1) * ell_bytes];
        let dst = &mut c_corrs[(e - 1) * ell_bytes..e * ell_bytes];
        for i in 0..ell_bytes {
            dst[i] = u0[i] ^ ue[i];
        }
    }

    let h_1 = shake256_32(&[
        domain_prefix,
        b"|Ch1|",
        stmt_binding,
        &salt16,
        &h_com,
        &d_0,
        &c_corrs,
    ]);

    let main_len = wp + 128;
    let main_bytes = main_len / 8;
    let mut h_chk_raw = vec![0u8; 128 * main_bytes];
    shake128_once(&[domain_prefix, b"|Hchk|", &h_1], &mut h_chk_raw);

    let mut u_main_bytes = Vec::with_capacity(main_bytes);
    u_main_bytes.extend_from_slice(&u0[..wit_bytes]);
    u_main_bytes.extend_from_slice(&u0[wit_bytes + 16..wit_bytes + 32]);
    let u_tilde = compute_u_tilde_p5c_ct(&h_chk_raw, main_bytes, &u_main_bytes, &u0[wit_bytes..wit_bytes + 16]);

    let mut v_main = Vec::with_capacity(main_len);
    v_main.extend_from_slice(&v_tags[..wp]);
    v_main.extend_from_slice(&v_tags[wp + 128..wp + 256]);
    let mut v_tilde_chk = f2_mat_mul_tags128_public(&h_chk_raw, 128, main_bytes, main_len, &v_main);
    for r in 0..128 {
        v_tilde_chk[r] ^= v_tags[wp + r];
    }

    let u_star = u128::from_le_bytes(u0[wit_bytes + 16..wit_bytes + 32].try_into().unwrap());
    let v_star = tag_bits128_to_field_ct(&v_tags[wp + 128..wp + 256]);

    let w_view = BitWireVec {
        is_verifier: false,
        vals: w_padded,
        tags: v_tags[..wp].to_vec(),
        delta: 0,
    };
    let mut cb = QuickSilverBuilder::new(false, 0);
    let (extra_a0, extra_a1) = build_qs_fn(&mut cb, &w_view, &h_1);
    if pad_zero_bits > 0 {
        cb.add_linear_zero_batch(&w_view.slice(wit_bits, wp).as_gf128_scalars(), None);
    }

    let n_eq = cb.total_constraints();
    let mut chi_raw = vec![0u8; n_eq * 16];
    shake256_once(&[domain_prefix, b"|Chi|", &h_1], &mut chi_raw);
    let chi: Vec<u128> = chi_raw
        .chunks_exact(16)
        .map(|c| u128::from_le_bytes(c.try_into().unwrap()))
        .collect();
    let (a0_bytes, a1_bytes) = cb.finalize_prover(&chi, u_star, v_star, extra_a0, extra_a1);

    let mut v_chk_bytes = [0u8; 128 * 16];
    for r in 0..128 {
        v_chk_bytes[16 * r..16 * (r + 1)].copy_from_slice(&v_tilde_chk[r].to_le_bytes());
    }
    let h_v = shake256_32(&[domain_prefix, b"|Hv|", &v_chk_bytes, &a0_bytes]);
    let c_2 = shake256_32(&[domain_prefix, b"|Ch2|", &h_1, &u_tilde, &a1_bytes, &h_v]);

    let (nonce, _deltas, punctures, _delta_int, _cov_len) = grind_p5c_4x(prof, domain_prefix, &c_2);
    let cover = extract_complete_btree_cover(&tree, n_leaves, &punctures);
    let cover_bytes = pack_fixed_btree_cover(&cover, prof.t_open);

    let mut proof = Vec::with_capacity(prof.proof_bytes(wit_bytes));
    proof.extend_from_slice(&salt16);
    proof.extend_from_slice(&nonce.to_le_bytes());
    proof.extend_from_slice(&c_2);
    proof.extend_from_slice(&d_0);
    proof.extend_from_slice(&u_tilde);
    proof.extend_from_slice(&a1_bytes);
    proof.extend_from_slice(&c_corrs);
    proof.extend_from_slice(&cover_bytes);
    for &pos_p in &punctures {
        proof.extend_from_slice(&coms_all[pos_p as usize]);
    }
    debug_assert_eq!(proof.len(), prof.proof_bytes(wit_bytes));
    proof
}

fn voleith_verify_streaming<F>(
    prof: &VoleithProfile,
    domain_prefix: &[u8],
    stmt_binding: &[u8],
    wit_bits: usize,
    proof: &[u8],
    mut build_qs_fn: F,
) -> bool
where
    F: FnMut(&mut QuickSilverBuilder, &BitWireVec, &[u8; 32]) -> (u128, u128),
{
    let wit_bytes = wit_bits.div_ceil(8);
    if proof.len() != prof.proof_bytes(wit_bytes) {
        return false;
    }
    let wp = wit_bytes * 8;
    let pad_zero_bits = wp - wit_bits;
    let ell_vole = wp + 256;
    let ell_bytes = ell_vole / 8;

    let mut off = 0usize;
    let mut salt16 = [0u8; 16];
    salt16.copy_from_slice(&proof[off..off + 16]);
    off += 16;
    let nonce = u32::from_le_bytes(proof[off..off + 4].try_into().unwrap());
    off += 4;
    let mut c_2 = [0u8; 32];
    c_2.copy_from_slice(&proof[off..off + 32]);
    off += 32;
    let d_0 = &proof[off..off + wit_bytes];
    off += wit_bytes;
    let u_tilde = &proof[off..off + 16];
    off += 16;
    let mut a1_bytes = [0u8; 16];
    a1_bytes.copy_from_slice(&proof[off..off + 16]);
    off += 16;
    let c_corrs_len = (prof.tau - 1) * ell_bytes;
    let c_corrs = &proof[off..off + c_corrs_len];
    off += c_corrs_len;
    let cover_raw = &proof[off..off + prof.t_open * 16];
    off += prof.t_open * 16;
    let unopened_coms = &proof[off..];

    let n_grind_bytes = 4 + prof.b_chal_bits().div_ceil(8);
    let mut dig = [0u8; 24];
    shake256_once(
        &[domain_prefix, b"|Grind|", &c_2, &nonce.to_le_bytes()],
        &mut dig[..n_grind_bytes],
    );
    let Some((deltas, punctures, delta_int, expected_cov_len)) = check_grind_p5c(prof, &dig[..n_grind_bytes]) else {
        return false;
    };
    let Some(cover) = unpack_fixed_btree_cover(cover_raw, expected_cov_len, prof.t_open) else {
        return false;
    };
    let n_leaves = prof.btree_leaves();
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

    let mut pos_to_rep = vec![0u8; n_leaves];
    let mut pos_to_vat = vec![0u32; n_leaves];
    for (e, &k_e) in prof.k_slice().iter().enumerate() {
        for d in 0..(1usize << k_e) {
            let p_idx = prof.leaf_pos(e, d);
            pos_to_rep[p_idx] = e as u8;
            pos_to_vat[p_idx] = d as u32;
        }
    }
    let mut rep_bit_base = [0usize; 16];
    for e in 1..prof.tau {
        rep_bit_base[e] = rep_bit_base[e - 1] + prof.k_depths[e - 1];
    }
    let mut is_punc = vec![-1i8; n_leaves];
    for (e, &pos_p) in punctures.iter().enumerate() {
        is_punc[pos_p as usize] = e as i8;
    }

    let mut q_cols_bytes = vec![0u8; 128 * ell_bytes];
    let mut com_xof = Shake256::new();
    com_xof.absorb(domain_prefix);
    com_xof.absorb(b"|Com|");

    let out_len = ell_bytes + 32;
    let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-P5C-Leaf|", &salt16]);
    let mut o0 = vec![0u8; out_len];
    let mut o1 = vec![0u8; out_len];
    let mut o2 = vec![0u8; out_len];
    let mut o3 = vec![0u8; out_len];

    const CHUNK: usize = 256;
    let mut chunk_coms = [[0u8; 32]; CHUNK];
    let mut b_pos = [0usize; 4];

    let mut fold_opened = |pos: usize, ob: &[u8]| {
        let e = pos_to_rep[pos] as usize;
        let w_d = (pos_to_vat[pos] as usize) ^ deltas[e];
        let k_e = prof.k_depths[e];
        let b_base = rep_bit_base[e];
        let leaf_u = &ob[..ell_bytes];
        for beta in 0..k_e {
            if ((w_d >> beta) & 1) != 0 {
                let dst = &mut q_cols_bytes[(b_base + beta) * ell_bytes..(b_base + beta + 1) * ell_bytes];
                xor_bytes_inplace(dst, leaf_u);
            }
        }
    };

    let mut base = 0usize;
    while base < n_leaves {
        let end = (base + CHUNK).min(n_leaves);
        let mut b_len = 0usize;
        for pos in base..end {
            if is_punc[pos] >= 0 {
                let e_idx = is_punc[pos] as usize;
                chunk_coms[pos - base].copy_from_slice(&unopened_coms[32 * e_idx..32 * (e_idx + 1)]);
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
                leaf_pref.eval_4x([&s0, &s1, &s2, &s3], [&mut o0, &mut o1, &mut o2, &mut o3]);
                for (j, ob) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                    let pi = b_pos[j];
                    fold_opened(pi, ob);
                    chunk_coms[pi - base].copy_from_slice(&ob[ell_bytes..out_len]);
                }
                b_len = 0;
            }
        }
        for &pi in &b_pos[..b_len] {
            let pos_le = (pi as u32).to_le_bytes();
            shake128_once(&[b"InkPool-P5C-Leaf|", &salt16, &pos_le, &rec_leaves[pi]], &mut o0);
            fold_opened(pi, &o0);
            chunk_coms[pi - base].copy_from_slice(&o0[ell_bytes..out_len]);
        }
        for c_b in &chunk_coms[..(end - base)] {
            com_xof.absorb(c_b);
        }
        base = end;
    }

    for e in 1..prof.tau {
        let c_e = &c_corrs[(e - 1) * ell_bytes..e * ell_bytes];
        let hidden_d = deltas[e];
        let b_base = rep_bit_base[e];
        for beta in 0..prof.k_depths[e] {
            if ((hidden_d >> beta) & 1) != 0 {
                let dst = &mut q_cols_bytes[(b_base + beta) * ell_bytes..(b_base + beta + 1) * ell_bytes];
                xor_bytes_inplace(dst, c_e);
            }
        }
    }

    let mut h_com = [0u8; 32];
    com_xof.squeeze(&mut h_com);

    let mut q_raw = vec![0u128; ell_vole];
    let b_chal = prof.b_chal_bits();
    for bit_col in 0..b_chal {
        let col = &q_cols_bytes[bit_col * ell_bytes..(bit_col + 1) * ell_bytes];
        for w in 0..ell_vole {
            let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
            q_raw[w] |= bit << bit_col;
        }
    }

    let h_1 = shake256_32(&[
        domain_prefix,
        b"|Ch1|",
        stmt_binding,
        &salt16,
        &h_com,
        d_0,
        c_corrs,
    ]);

    let main_len = wp + 128;
    let main_bytes = main_len / 8;
    let mut h_chk_raw = vec![0u8; 128 * main_bytes];
    shake128_once(&[domain_prefix, b"|Hchk|", &h_1], &mut h_chk_raw);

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

    let mut q_wit_shifted = vec![0u128; wp];
    for j in 0..wp {
        let d0_b = (d_0[j >> 3] >> (j & 7)) & 1;
        q_wit_shifted[j] = q_raw[j] ^ (if d0_b != 0 { delta_int } else { 0 });
    }
    let q_star = tag_bits128_to_field_ct(&q_raw[wp + 128..wp + 256]);

    let w_view = BitWireVec {
        is_verifier: true,
        vals: Vec::new(),
        tags: q_wit_shifted,
        delta: delta_int,
    };
    let mut cb = QuickSilverBuilder::new(true, delta_int);
    let (extra_q_eval, _) = build_qs_fn(&mut cb, &w_view, &h_1);
    if pad_zero_bits > 0 {
        cb.add_linear_zero_batch(&w_view.slice(wit_bits, wp).as_gf128_scalars(), None);
    }

    let n_eq = cb.total_constraints();
    let mut chi_raw = vec![0u8; n_eq * 16];
    shake256_once(&[domain_prefix, b"|Chi|", &h_1], &mut chi_raw);
    let chi: Vec<u128> = chi_raw
        .chunks_exact(16)
        .map(|c| u128::from_le_bytes(c.try_into().unwrap()))
        .collect();
    let a0_hat_bytes = cb.finalize_verifier(&chi, q_star, &a1_bytes, extra_q_eval);

    let mut v_chk_bytes = [0u8; 128 * 16];
    for r in 0..128 {
        v_chk_bytes[16 * r..16 * (r + 1)].copy_from_slice(&v_tilde_chk[r].to_le_bytes());
    }
    let h_v_hat = shake256_32(&[domain_prefix, b"|Hv|", &v_chk_bytes, &a0_hat_bytes]);
    let c_2_hat = shake256_32(&[domain_prefix, b"|Ch2|", &h_1, u_tilde, &a1_bytes, &h_v_hat]);
    ct_eq_u8_slice(&c_2, &c_2_hat) == 0xFF
}

// ============================================================================
// 5. Protocol 1: `InkPool-LRS-128` (`H3.4` `InkPool-LRS-Tensor-128`, 3,890 B compact / 5,162 B fast at R <= 2^20!)
// ============================================================================

#[inline(always)]
fn gf128_mul_x_ct(a: u128) -> u128 {
    let msb = a >> 127;
    (a << 1) ^ (0x87u128 & 0u128.wrapping_sub(msb))
}

#[inline(always)]
fn gf128_mul_x8_ct(a: u128) -> u128 {
    let top = a >> 120;
    (a << 8) ^ top ^ (top << 1) ^ (top << 2) ^ (top << 7)
}

#[inline(always)]
fn gf128_mul_small_alpha_ct(a: u128, alpha: u8) -> u128 {
    match alpha {
        1 => a,
        2 => gf128_mul_x_ct(a),
        3 => a ^ gf128_mul_x_ct(a),
        4 => gf128_mul_x_ct(gf128_mul_x_ct(a)),
        _ => 0,
    }
}

/// Exact 5x5 Vandermonde inverse `V^{-1}` over `F_{2^128}` at points `alpha = (0, 1, 2, 3, 4)`.
fn build_gf128_vandermonde5_inv() -> [[u128; 5]; 5] {
    let pts = [0u128, 1, 2, 3, 4];
    let mut v_mat = [[0u128; 5]; 5];
    let mut inv_mat = [[0u128; 5]; 5];
    for r in 0..5 {
        inv_mat[r][r] = 1;
        let a = pts[r];
        let mut cur = 1u128;
        for c in 0..5 {
            v_mat[r][c] = if c == 0 || a != 0 { cur } else { 0 };
            cur = gf128_mul_ct(cur, a);
        }
    }

    let mut aug = v_mat;
    for col in 0..5 {
        let piv = (col..5).find(|&r| aug[r][col] != 0).expect("Singular Vandermonde");
        if piv != col {
            aug.swap(col, piv);
            inv_mat.swap(col, piv);
        }
        let (p_inv, is_zero) = gf128_inv_ct(aug[col][col]);
        debug_assert_eq!(is_zero, 0);
        for c in 0..5 {
            aug[col][c] = gf128_mul_ct(aug[col][c], p_inv);
            inv_mat[col][c] = gf128_mul_ct(inv_mat[col][c], p_inv);
        }
        for r in 0..5 {
            if r != col && aug[r][col] != 0 {
                let fac = aug[r][col];
                for c in 0..5 {
                    aug[r][c] ^= gf128_mul_ct(fac, aug[col][c]);
                    inv_mat[r][c] ^= gf128_mul_ct(fac, inv_mat[col][c]);
                }
            }
        }
    }
    inv_mat
}

#[derive(Clone)]
struct PolyWireVec {
    deg: usize,
    is_verifier: bool,
    /// Prover coefficients `[c_0, ..., c_deg]` (padded with 0 up to 5) per wire.
    coeffs: Vec<[u128; 5]>,
    /// Verifier evaluations `sum_{k=0}^{deg} c_k * Delta^k` per wire.
    q_eval: Vec<u128>,
    delta_pows: [u128; 5],
}

impl PolyWireVec {
    fn len(&self) -> usize {
        if self.is_verifier {
            self.q_eval.len()
        } else {
            self.coeffs.len()
        }
    }

    fn from_bitwire_scalars(bw: &BitWireVec, delta_pows: [u128; 5]) -> Self {
        if bw.is_verifier {
            Self {
                deg: 1,
                is_verifier: true,
                coeffs: Vec::new(),
                q_eval: bw.tags.clone(),
                delta_pows,
            }
        } else {
            let coeffs: Vec<[u128; 5]> = bw
                .tags
                .iter()
                .zip(bw.vals.iter())
                .map(|(&t, &v)| [t, v as u128, 0, 0, 0])
                .collect();
            Self {
                deg: 1,
                is_verifier: false,
                coeffs,
                q_eval: Vec::new(),
                delta_pows,
            }
        }
    }

    fn from_bitwire_lanes(bw: &BitWireVec, delta_pows: [u128; 5]) -> Self {
        let fw = bw.pack_gf128_lanes();
        if fw.is_verifier {
            Self {
                deg: 1,
                is_verifier: true,
                coeffs: Vec::new(),
                q_eval: fw.tags,
                delta_pows,
            }
        } else {
            let coeffs: Vec<[u128; 5]> = fw
                .tags
                .iter()
                .zip(fw.vals.iter())
                .map(|(&t, &v)| [t, v, 0, 0, 0])
                .collect();
            Self {
                deg: 1,
                is_verifier: false,
                coeffs,
                q_eval: Vec::new(),
                delta_pows,
            }
        }
    }

    fn slice(&self, start: usize, end: usize) -> Self {
        if self.is_verifier {
            Self {
                deg: self.deg,
                is_verifier: true,
                coeffs: Vec::new(),
                q_eval: self.q_eval[start..end].to_vec(),
                delta_pows: self.delta_pows,
            }
        } else {
            Self {
                deg: self.deg,
                is_verifier: false,
                coeffs: self.coeffs[start..end].to_vec(),
                q_eval: Vec::new(),
                delta_pows: self.delta_pows,
            }
        }
    }

    fn elevate_to(&self, target_deg: usize) -> Self {
        debug_assert!(self.deg <= target_deg && target_deg <= 4);
        let shift = target_deg - self.deg;
        if shift == 0 {
            return self.clone();
        }
        if self.is_verifier {
            let plan = Gf128Plan::new(self.delta_pows[shift]);
            let q_eval: Vec<u128> = self.q_eval.iter().map(|&q| plan.mul_ct(q)).collect();
            Self {
                deg: target_deg,
                is_verifier: true,
                coeffs: Vec::new(),
                q_eval,
                delta_pows: self.delta_pows,
            }
        } else {
            let coeffs: Vec<[u128; 5]> = self
                .coeffs
                .iter()
                .map(|c| {
                    let mut out = [0u128; 5];
                    out[shift..(self.deg + shift + 1)].copy_from_slice(&c[..(self.deg + 1)]);
                    out
                })
                .collect();
            Self {
                deg: target_deg,
                is_verifier: false,
                coeffs,
                q_eval: Vec::new(),
                delta_pows: self.delta_pows,
            }
        }
    }

    fn xor(&self, other: &Self) -> Self {
        debug_assert_eq!(self.len(), other.len());
        let d_max = self.deg.max(other.deg);
        let a = self.elevate_to(d_max);
        let b = other.elevate_to(d_max);
        if a.is_verifier {
            let q_eval: Vec<u128> = a
                .q_eval
                .iter()
                .zip(b.q_eval.iter())
                .map(|(&x, &y)| x ^ y)
                .collect();
            Self {
                deg: d_max,
                is_verifier: true,
                coeffs: Vec::new(),
                q_eval,
                delta_pows: a.delta_pows,
            }
        } else {
            let coeffs: Vec<[u128; 5]> = a
                .coeffs
                .iter()
                .zip(b.coeffs.iter())
                .map(|(x, y)| [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2], x[3] ^ y[3], x[4] ^ y[4]])
                .collect();
            Self {
                deg: d_max,
                is_verifier: false,
                coeffs,
                q_eval: Vec::new(),
                delta_pows: a.delta_pows,
            }
        }
    }

    fn xor_const(&self, consts: &[u128]) -> Self {
        debug_assert_eq!(self.len(), consts.len());
        if self.is_verifier {
            let plan = Gf128Plan::new(self.delta_pows[self.deg]);
            let q_eval: Vec<u128> = self
                .q_eval
                .iter()
                .zip(consts.iter())
                .map(|(&q, &c)| {
                    if self.deg > 0 {
                        q ^ plan.mul_ct(c)
                    } else {
                        q ^ c
                    }
                })
                .collect();
            Self {
                deg: self.deg,
                is_verifier: true,
                coeffs: Vec::new(),
                q_eval,
                delta_pows: self.delta_pows,
            }
        } else {
            let mut coeffs = self.coeffs.clone();
            for (slot, &c) in coeffs.iter_mut().zip(consts.iter()) {
                slot[self.deg] ^= c;
            }
            Self {
                deg: self.deg,
                is_verifier: false,
                coeffs,
                q_eval: Vec::new(),
                delta_pows: self.delta_pows,
            }
        }
    }

    fn mul(&self, other: &Self) -> Self {
        debug_assert_eq!(self.len(), other.len());
        let d_out = self.deg + other.deg;
        debug_assert!(d_out <= 4);
        if self.is_verifier {
            let q_eval: Vec<u128> = self
                .q_eval
                .iter()
                .zip(other.q_eval.iter())
                .map(|(&x, &y)| gf128_mul_ct(x, y))
                .collect();
            Self {
                deg: d_out,
                is_verifier: true,
                coeffs: Vec::new(),
                q_eval,
                delta_pows: self.delta_pows,
            }
        } else {
            let n = self.coeffs.len();
            let mut coeffs = Vec::with_capacity(n);
            for idx in 0..n {
                let ca = &self.coeffs[idx];
                let cb = &other.coeffs[idx];
                let mut out = [0u128; 5];
                for i in 0..=self.deg {
                    for j in 0..=other.deg {
                        out[i + j] ^= gf128_mul_ct(ca[i], cb[j]);
                    }
                }
                coeffs.push(out);
            }
            Self {
                deg: d_out,
                is_verifier: false,
                coeffs,
                q_eval: Vec::new(),
                delta_pows: self.delta_pows,
            }
        }
    }
}

struct Deg4QuickSilverBuilder {
    is_verifier: bool,
    delta_pows: [u128; 5],
    prover_c03: Vec<[u128; 4]>,
    ver_q: Vec<u128>,
}

impl Deg4QuickSilverBuilder {
    fn new(is_verifier: bool, delta: u128) -> Self {
        let delta_pows = if is_verifier {
            let d1 = delta;
            let d2 = gf128_sq_ct(d1);
            let d3 = gf128_mul_ct(d2, d1);
            let d4 = gf128_sq_ct(d2);
            [1u128, d1, d2, d3, d4]
        } else {
            [0u128; 5]
        };
        Self {
            is_verifier,
            delta_pows,
            prover_c03: Vec::with_capacity(2300),
            ver_q: Vec::with_capacity(2300),
        }
    }

    fn total_constraints(&self) -> usize {
        if self.is_verifier {
            self.ver_q.len()
        } else {
            self.prover_c03.len()
        }
    }

    fn add_zero_poly(&mut self, poly: &PolyWireVec) {
        if poly.len() == 0 {
            return;
        }
        let p4 = poly.elevate_to(4);
        if self.is_verifier {
            self.ver_q.extend_from_slice(&p4.q_eval);
        } else {
            let mut nz = 0u128;
            for c in &p4.coeffs {
                nz |= c[4];
                self.prover_c03.push([c[0], c[1], c[2], c[3]]);
            }
            assert_eq!(ct_barrier_u128(nz), 0, "Deg4QuickSilver witness failed constraint");
        }
    }

    /// Two independently weighted `GF(2^128)`-lane (`F_{2^128} x F_{2^128}`, product algebra — NOT a single
    /// `GF(2^256)` field) batched Degree-4 QuickSilver finalizer (`APP-P6-H34-STAGE1-CHI128`):
    /// lifts Stage-1 residual annihilation union from `tau / 2^128` to `tau / 2^256` via independent
    /// lane batching, using two 3-VOLE-mask tuples (`6` masks total = `96 B`) and returning `(a0 [32 B], a123 [96 B])`.
    fn finalize_prover(
        &self,
        chi: &[u128],
        u_stars: [u128; 6],
        v_stars: [u128; 6],
    ) -> ([u8; 32], [u8; 96]) {
        debug_assert!(!self.is_verifier);
        let n_eq = self.prover_c03.len();
        debug_assert_eq!(chi.len(), 2 * n_eq);
        let mut a0_out = [0u8; 32];
        let mut a123_out = [0u8; 96];
        for lam in 0..2 {
            let chi_l = &chi[lam * n_eq..(lam + 1) * n_eq];
            let mut b = [0u128; 4];
            for (c03, &ch) in self.prover_c03.iter().zip(chi_l.iter()) {
                let plan = Gf128Plan::new(ch);
                b[0] ^= plan.mul_ct(c03[0]);
                b[1] ^= plan.mul_ct(c03[1]);
                b[2] ^= plan.mul_ct(c03[2]);
                b[3] ^= plan.mul_ct(c03[3]);
            }
            let base = 3 * lam;
            let a0 = b[0] ^ v_stars[base];
            let a1 = b[1] ^ u_stars[base] ^ v_stars[base + 1];
            let a2 = b[2] ^ u_stars[base + 1] ^ v_stars[base + 2];
            let a3 = b[3] ^ u_stars[base + 2];
            a0_out[16 * lam..16 * (lam + 1)].copy_from_slice(&a0.to_le_bytes());
            let a_off = 48 * lam;
            a123_out[a_off..a_off + 16].copy_from_slice(&a1.to_le_bytes());
            a123_out[a_off + 16..a_off + 32].copy_from_slice(&a2.to_le_bytes());
            a123_out[a_off + 32..a_off + 48].copy_from_slice(&a3.to_le_bytes());
        }
        (a0_out, a123_out)
    }

    fn finalize_verifier(&self, chi: &[u128], q_stars: [u128; 6], a123_bytes: &[u8; 96]) -> [u8; 32] {
        debug_assert!(self.is_verifier);
        let n_eq = self.ver_q.len();
        debug_assert_eq!(chi.len(), 2 * n_eq);
        let d1 = self.delta_pows[1];
        let d2 = self.delta_pows[2];
        let d3 = self.delta_pows[3];
        let mut a0_hat_out = [0u8; 32];
        for lam in 0..2 {
            let chi_l = &chi[lam * n_eq..(lam + 1) * n_eq];
            let mut q_poly = 0u128;
            for (&ch, &qv) in chi_l.iter().zip(self.ver_q.iter()) {
                q_poly ^= gf128_mul_ct(ch, qv);
            }
            let base = 3 * lam;
            let q_mask = q_stars[base]
                ^ gf128_mul_ct(q_stars[base + 1], d1)
                ^ gf128_mul_ct(q_stars[base + 2], d2);
            let a_off = 48 * lam;
            let a1 = u128::from_le_bytes(a123_bytes[a_off..a_off + 16].try_into().unwrap());
            let a2 = u128::from_le_bytes(a123_bytes[a_off + 16..a_off + 32].try_into().unwrap());
            let a3 = u128::from_le_bytes(a123_bytes[a_off + 32..a_off + 48].try_into().unwrap());
            let a_shift = gf128_mul_ct(a1, d1) ^ gf128_mul_ct(a2, d2) ^ gf128_mul_ct(a3, d3);
            a0_hat_out[16 * lam..16 * (lam + 1)]
                .copy_from_slice(&(q_poly ^ q_mask ^ a_shift).to_le_bytes());
        }
        a0_hat_out
    }
}

#[derive(Clone, Copy, Debug)]
pub struct VoleithDeg4Profile {
    pub tau: usize,
    pub k_depths: [usize; 16],
    pub t_open: usize,
    pub w_grind: usize,
    pub h_chk_bytes: usize,
}

impl VoleithDeg4Profile {
    #[inline]
    pub const fn as_base_profile(&self) -> VoleithProfile {
        VoleithProfile {
            tau: self.tau,
            k_depths: self.k_depths,
            t_open: self.t_open,
            w_grind: self.w_grind,
        }
    }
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
    pub fn leaf_pos(&self, rep_e: usize, vat_d: usize) -> usize {
        self.as_base_profile().leaf_pos(rep_e, vat_d)
    }
    #[inline]
    pub const fn proof_bytes(&self, wit_bytes: usize) -> usize {
        let ell_bytes = wit_bytes + self.h_chk_bytes + 96;
        16 + 4
            + 32
            + wit_bytes
            + self.h_chk_bytes
            + 96
            + (self.tau - 1) * ell_bytes
            + self.t_open * 16
            + self.tau * 32
    }
}

fn compute_u_tilde_var_ct(
    h_chk_raw: &[u8],
    chk_bits: usize,
    main_bytes: usize,
    u_main_bytes: &[u8],
    u_chk_bytes: &[u8],
) -> Vec<u8> {
    let mut out = vec![0u8; chk_bits >> 3];
    for row in 0..chk_bits {
        let h_row = &h_chk_raw[row * main_bytes..(row + 1) * main_bytes];
        let mut parity = 0u32;
        for j in 0..main_bytes {
            parity ^= (h_row[j] & u_main_bytes[j]).count_ones();
        }
        let u_chk_bit = ((u_chk_bytes[row >> 3] >> (row & 7)) & 1) as u32;
        out[row >> 3] |= (((parity ^ u_chk_bit) & 1) as u8) << (row & 7);
    }
    out
}

fn voleith_deg4_prove_streaming<F>(
    prof: &VoleithDeg4Profile,
    domain_prefix: &[u8],
    stmt_binding: &[u8],
    w_bits_raw: &[u8],
    rho48: &[u8; 48],
    mut build_deg4_fn: F,
) -> Vec<u8>
where
    F: FnMut(&mut Deg4QuickSilverBuilder, &BitWireVec, &[u8; 32]),
{
    let wit_bits = w_bits_raw.len();
    let wit_bytes = wit_bits.div_ceil(8);
    let wp = wit_bytes * 8;
    let pad_zero_bits = wp - wit_bits;
    let chk_bits = prof.h_chk_bytes * 8;
    let qs_bits = 6 * 128;
    let ell_vole = wp + chk_bits + qs_bits;
    let ell_bytes = ell_vole >> 3;

    let mut w_padded = vec![0u8; wp];
    w_padded[..wit_bits].copy_from_slice(w_bits_raw);
    let w_bytes = bits_le_to_bytes(&w_padded);

    let mut salt16 = [0u8; 16];
    let mut root_seed = [0u8; 16];
    salt16.copy_from_slice(&rho48[0..16]);
    root_seed.copy_from_slice(&rho48[16..32]);

    let n_leaves = prof.btree_leaves();
    let tree = expand_complete_btree(BTREE_V4_DOMAIN, &salt16, 0, &root_seed, n_leaves);
    let raw_leaves = &tree[n_leaves..2 * n_leaves];

    let mut pos_to_rep = vec![0u8; n_leaves];
    let mut pos_to_vat = vec![0u32; n_leaves];
    for (e, &k_e) in prof.k_slice().iter().enumerate() {
        for d in 0..(1usize << k_e) {
            let p_idx = prof.leaf_pos(e, d);
            pos_to_rep[p_idx] = e as u8;
            pos_to_vat[p_idx] = d as u32;
        }
    }
    let mut rep_bit_base = [0usize; 16];
    for e in 1..prof.tau {
        rep_bit_base[e] = rep_bit_base[e - 1] + prof.k_depths[e - 1];
    }

    let mut u_rounds = vec![0u8; prof.tau * ell_bytes];
    let mut v_cols_bytes = vec![0u8; 128 * ell_bytes];
    let mut coms_all = vec![[0u8; 32]; n_leaves];

    let mut com_xof = Shake256::new();
    com_xof.absorb(domain_prefix);
    com_xof.absorb(b"|Com|");

    let out_len = ell_bytes + 32;
    let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-P5C-Leaf|", &salt16]);
    let mut o0 = vec![0u8; out_len];
    let mut o1 = vec![0u8; out_len];
    let mut o2 = vec![0u8; out_len];
    let mut o3 = vec![0u8; out_len];

    let mut fold_one = |pos: usize, ob: &[u8]| {
        let e = pos_to_rep[pos] as usize;
        let d = pos_to_vat[pos] as usize;
        let k_e = prof.k_depths[e];
        let b_base = rep_bit_base[e];
        let leaf_u = &ob[..ell_bytes];
        xor_bytes_inplace(&mut u_rounds[e * ell_bytes..(e + 1) * ell_bytes], leaf_u);
        for beta in 0..k_e {
            if ((d >> beta) & 1) != 0 {
                let dst = &mut v_cols_bytes[(b_base + beta) * ell_bytes..(b_base + beta + 1) * ell_bytes];
                xor_bytes_inplace(dst, leaf_u);
            }
        }
        coms_all[pos].copy_from_slice(&ob[ell_bytes..out_len]);
        com_xof.absorb(&coms_all[pos]);
    };

    let mut pos = 0usize;
    while pos + 4 <= n_leaves {
        let mut s0 = [0u8; 20];
        let mut s1 = [0u8; 20];
        let mut s2 = [0u8; 20];
        let mut s3 = [0u8; 20];
        for (off, buf) in [&mut s0, &mut s1, &mut s2, &mut s3].into_iter().enumerate() {
            let pi = pos + off;
            buf[0..4].copy_from_slice(&(pi as u32).to_le_bytes());
            buf[4..20].copy_from_slice(&raw_leaves[pi]);
        }
        leaf_pref.eval_4x([&s0, &s1, &s2, &s3], [&mut o0, &mut o1, &mut o2, &mut o3]);
        fold_one(pos, &o0);
        fold_one(pos + 1, &o1);
        fold_one(pos + 2, &o2);
        fold_one(pos + 3, &o3);
        pos += 4;
    }
    while pos < n_leaves {
        let pos_le = (pos as u32).to_le_bytes();
        shake128_once(&[b"InkPool-P5C-Leaf|", &salt16, &pos_le, &raw_leaves[pos]], &mut o0);
        fold_one(pos, &o0);
        pos += 1;
    }

    let mut h_com = [0u8; 32];
    com_xof.squeeze(&mut h_com);

    let mut v_tags = vec![0u128; ell_vole];
    let b_chal = prof.b_chal_bits();
    for bit_col in 0..b_chal {
        let col = &v_cols_bytes[bit_col * ell_bytes..(bit_col + 1) * ell_bytes];
        for w in 0..ell_vole {
            let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
            v_tags[w] |= bit << bit_col;
        }
    }

    let u0 = &u_rounds[0..ell_bytes];
    let mut d_0 = vec![0u8; wit_bytes];
    for i in 0..wit_bytes {
        d_0[i] = w_bytes[i] ^ u0[i];
    }
    let mut c_corrs = vec![0u8; (prof.tau - 1) * ell_bytes];
    for e in 1..prof.tau {
        let ue = &u_rounds[e * ell_bytes..(e + 1) * ell_bytes];
        let dst = &mut c_corrs[(e - 1) * ell_bytes..e * ell_bytes];
        for i in 0..ell_bytes {
            dst[i] = u0[i] ^ ue[i];
        }
    }

    let h_1 = shake256_32(&[
        domain_prefix,
        b"|Ch1|",
        stmt_binding,
        &salt16,
        &h_com,
        &d_0,
        &c_corrs,
    ]);

    let main_len = wp + qs_bits;
    let main_bytes = main_len >> 3;
    let mut h_chk_raw = vec![0u8; chk_bits * main_bytes];
    shake128_once(&[domain_prefix, b"|Hchk|", &h_1], &mut h_chk_raw);

    let qs_byte_off = wit_bytes + prof.h_chk_bytes;
    let mut u_main_bytes = Vec::with_capacity(main_bytes);
    u_main_bytes.extend_from_slice(&u0[..wit_bytes]);
    u_main_bytes.extend_from_slice(&u0[qs_byte_off..qs_byte_off + 96]);
    let u_tilde = compute_u_tilde_var_ct(
        &h_chk_raw,
        chk_bits,
        main_bytes,
        &u_main_bytes,
        &u0[wit_bytes..qs_byte_off],
    );

    let qs_bit_off = wp + chk_bits;
    let mut v_main = Vec::with_capacity(main_len);
    v_main.extend_from_slice(&v_tags[..wp]);
    v_main.extend_from_slice(&v_tags[qs_bit_off..qs_bit_off + qs_bits]);
    let mut v_tilde_chk = f2_mat_mul_tags128_public(&h_chk_raw, chk_bits, main_bytes, main_len, &v_main);
    for r in 0..chk_bits {
        v_tilde_chk[r] ^= v_tags[wp + r];
    }

    let u_stars = [
        u128::from_le_bytes(u0[qs_byte_off..qs_byte_off + 16].try_into().unwrap()),
        u128::from_le_bytes(u0[qs_byte_off + 16..qs_byte_off + 32].try_into().unwrap()),
        u128::from_le_bytes(u0[qs_byte_off + 32..qs_byte_off + 48].try_into().unwrap()),
        u128::from_le_bytes(u0[qs_byte_off + 48..qs_byte_off + 64].try_into().unwrap()),
        u128::from_le_bytes(u0[qs_byte_off + 64..qs_byte_off + 80].try_into().unwrap()),
        u128::from_le_bytes(u0[qs_byte_off + 80..qs_byte_off + 96].try_into().unwrap()),
    ];
    let v_stars = [
        tag_bits128_to_field_ct(&v_tags[qs_bit_off..qs_bit_off + 128]),
        tag_bits128_to_field_ct(&v_tags[qs_bit_off + 128..qs_bit_off + 256]),
        tag_bits128_to_field_ct(&v_tags[qs_bit_off + 256..qs_bit_off + 384]),
        tag_bits128_to_field_ct(&v_tags[qs_bit_off + 384..qs_bit_off + 512]),
        tag_bits128_to_field_ct(&v_tags[qs_bit_off + 512..qs_bit_off + 640]),
        tag_bits128_to_field_ct(&v_tags[qs_bit_off + 640..qs_bit_off + 768]),
    ];

    let w_view = BitWireVec {
        is_verifier: false,
        vals: w_padded,
        tags: v_tags[..wp].to_vec(),
        delta: 0,
    };
    let mut cb = Deg4QuickSilverBuilder::new(false, 0);
    build_deg4_fn(&mut cb, &w_view, &h_1);
    if pad_zero_bits > 0 {
        let dp = cb.delta_pows;
        cb.add_zero_poly(&PolyWireVec::from_bitwire_scalars(&w_view.slice(wit_bits, wp), dp));
    }

    let n_eq = cb.total_constraints();
    let mut chi_raw = vec![0u8; 2 * n_eq * 16];
    shake256_once(&[domain_prefix, b"|Chi|", &h_1], &mut chi_raw);
    let chi: Vec<u128> = chi_raw
        .chunks_exact(16)
        .map(|c| u128::from_le_bytes(c.try_into().unwrap()))
        .collect();
    let (a0_bytes, a123_bytes) = cb.finalize_prover(&chi, u_stars, v_stars);

    let mut v_chk_bytes = vec![0u8; chk_bits * 16];
    for r in 0..chk_bits {
        v_chk_bytes[16 * r..16 * (r + 1)].copy_from_slice(&v_tilde_chk[r].to_le_bytes());
    }
    let h_v = shake256_32(&[domain_prefix, b"|Hv|", &v_chk_bytes, &a0_bytes]);
    let c_2 = shake256_32(&[domain_prefix, b"|Ch2|", &h_1, &u_tilde, &a123_bytes, &h_v]);

    let base_prof = prof.as_base_profile();
    let (nonce, _deltas, punctures, _delta_int, _cov_len) = grind_p5c_4x(&base_prof, domain_prefix, &c_2);
    let cover = extract_complete_btree_cover(&tree, n_leaves, &punctures);
    let cover_bytes = pack_fixed_btree_cover(&cover, prof.t_open);

    let mut proof = Vec::with_capacity(prof.proof_bytes(wit_bytes));
    proof.extend_from_slice(&salt16);
    proof.extend_from_slice(&nonce.to_le_bytes());
    proof.extend_from_slice(&c_2);
    proof.extend_from_slice(&d_0);
    proof.extend_from_slice(&u_tilde);
    proof.extend_from_slice(&a123_bytes);
    proof.extend_from_slice(&c_corrs);
    proof.extend_from_slice(&cover_bytes);
    for &pos_p in &punctures {
        proof.extend_from_slice(&coms_all[pos_p as usize]);
    }
    debug_assert_eq!(proof.len(), prof.proof_bytes(wit_bytes));
    proof
}

fn voleith_deg4_verify_streaming<F>(
    prof: &VoleithDeg4Profile,
    domain_prefix: &[u8],
    stmt_binding: &[u8],
    wit_bits: usize,
    proof: &[u8],
    mut build_deg4_fn: F,
) -> bool
where
    F: FnMut(&mut Deg4QuickSilverBuilder, &BitWireVec, &[u8; 32]),
{
    let wit_bytes = wit_bits.div_ceil(8);
    if proof.len() != prof.proof_bytes(wit_bytes) {
        return false;
    }
    let wp = wit_bytes * 8;
    let pad_zero_bits = wp - wit_bits;
    let chk_bits = prof.h_chk_bytes * 8;
    let qs_bits = 6 * 128;
    let ell_vole = wp + chk_bits + qs_bits;
    let ell_bytes = ell_vole >> 3;

    let mut off = 0usize;
    let mut salt16 = [0u8; 16];
    salt16.copy_from_slice(&proof[off..off + 16]);
    off += 16;
    let nonce = u32::from_le_bytes(proof[off..off + 4].try_into().unwrap());
    off += 4;
    let mut c_2 = [0u8; 32];
    c_2.copy_from_slice(&proof[off..off + 32]);
    off += 32;
    let d_0 = &proof[off..off + wit_bytes];
    off += wit_bytes;
    let u_tilde = &proof[off..off + prof.h_chk_bytes];
    off += prof.h_chk_bytes;
    let mut a123_bytes = [0u8; 96];
    a123_bytes.copy_from_slice(&proof[off..off + 96]);
    off += 96;
    let c_corrs_len = (prof.tau - 1) * ell_bytes;
    let c_corrs = &proof[off..off + c_corrs_len];
    off += c_corrs_len;
    let cover_raw = &proof[off..off + prof.t_open * 16];
    off += prof.t_open * 16;
    let unopened_coms = &proof[off..];

    let base_prof = prof.as_base_profile();
    let n_grind_bytes = 4 + prof.b_chal_bits().div_ceil(8);
    let mut dig = [0u8; 24];
    shake256_once(
        &[domain_prefix, b"|Grind|", &c_2, &nonce.to_le_bytes()],
        &mut dig[..n_grind_bytes],
    );
    let Some((deltas, punctures, delta_int, expected_cov_len)) =
        check_grind_p5c(&base_prof, &dig[..n_grind_bytes])
    else {
        return false;
    };
    let Some(cover) = unpack_fixed_btree_cover(cover_raw, expected_cov_len, prof.t_open) else {
        return false;
    };
    let n_leaves = prof.btree_leaves();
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

    let mut pos_to_rep = vec![0u8; n_leaves];
    let mut pos_to_vat = vec![0u32; n_leaves];
    for (e, &k_e) in prof.k_slice().iter().enumerate() {
        for d in 0..(1usize << k_e) {
            let p_idx = prof.leaf_pos(e, d);
            pos_to_rep[p_idx] = e as u8;
            pos_to_vat[p_idx] = d as u32;
        }
    }
    let mut rep_bit_base = [0usize; 16];
    for e in 1..prof.tau {
        rep_bit_base[e] = rep_bit_base[e - 1] + prof.k_depths[e - 1];
    }
    let mut is_punc = vec![-1i8; n_leaves];
    for (e, &pos_p) in punctures.iter().enumerate() {
        is_punc[pos_p as usize] = e as i8;
    }

    let mut q_cols_bytes = vec![0u8; 128 * ell_bytes];
    let mut com_xof = Shake256::new();
    com_xof.absorb(domain_prefix);
    com_xof.absorb(b"|Com|");

    let out_len = ell_bytes + 32;
    let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-P5C-Leaf|", &salt16]);
    let mut o0 = vec![0u8; out_len];
    let mut o1 = vec![0u8; out_len];
    let mut o2 = vec![0u8; out_len];
    let mut o3 = vec![0u8; out_len];

    const CHUNK: usize = 256;
    let mut chunk_coms = [[0u8; 32]; CHUNK];
    let mut b_pos = [0usize; 4];

    let mut fold_opened = |pos: usize, ob: &[u8]| {
        let e = pos_to_rep[pos] as usize;
        let w_d = (pos_to_vat[pos] as usize) ^ deltas[e];
        let k_e = prof.k_depths[e];
        let b_base = rep_bit_base[e];
        let leaf_u = &ob[..ell_bytes];
        for beta in 0..k_e {
            if ((w_d >> beta) & 1) != 0 {
                let dst = &mut q_cols_bytes[(b_base + beta) * ell_bytes..(b_base + beta + 1) * ell_bytes];
                xor_bytes_inplace(dst, leaf_u);
            }
        }
    };

    let mut base = 0usize;
    while base < n_leaves {
        let end = (base + CHUNK).min(n_leaves);
        let mut b_len = 0usize;
        for pos in base..end {
            if is_punc[pos] >= 0 {
                let e_idx = is_punc[pos] as usize;
                chunk_coms[pos - base].copy_from_slice(&unopened_coms[32 * e_idx..32 * (e_idx + 1)]);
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
                leaf_pref.eval_4x([&s0, &s1, &s2, &s3], [&mut o0, &mut o1, &mut o2, &mut o3]);
                for (j, ob) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                    let pi = b_pos[j];
                    fold_opened(pi, ob);
                    chunk_coms[pi - base].copy_from_slice(&ob[ell_bytes..out_len]);
                }
                b_len = 0;
            }
        }
        for &pi in &b_pos[..b_len] {
            let pos_le = (pi as u32).to_le_bytes();
            shake128_once(&[b"InkPool-P5C-Leaf|", &salt16, &pos_le, &rec_leaves[pi]], &mut o0);
            fold_opened(pi, &o0);
            chunk_coms[pi - base].copy_from_slice(&o0[ell_bytes..out_len]);
        }
        for c_b in &chunk_coms[..(end - base)] {
            com_xof.absorb(c_b);
        }
        base = end;
    }

    for e in 1..prof.tau {
        let c_e = &c_corrs[(e - 1) * ell_bytes..e * ell_bytes];
        let hidden_d = deltas[e];
        let b_base = rep_bit_base[e];
        for beta in 0..prof.k_depths[e] {
            if ((hidden_d >> beta) & 1) != 0 {
                let dst = &mut q_cols_bytes[(b_base + beta) * ell_bytes..(b_base + beta + 1) * ell_bytes];
                xor_bytes_inplace(dst, c_e);
            }
        }
    }

    let mut h_com = [0u8; 32];
    com_xof.squeeze(&mut h_com);

    let mut q_raw = vec![0u128; ell_vole];
    let b_chal = prof.b_chal_bits();
    for bit_col in 0..b_chal {
        let col = &q_cols_bytes[bit_col * ell_bytes..(bit_col + 1) * ell_bytes];
        for w in 0..ell_vole {
            let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
            q_raw[w] |= bit << bit_col;
        }
    }

    let h_1 = shake256_32(&[
        domain_prefix,
        b"|Ch1|",
        stmt_binding,
        &salt16,
        &h_com,
        d_0,
        c_corrs,
    ]);

    let main_len = wp + qs_bits;
    let main_bytes = main_len >> 3;
    let mut h_chk_raw = vec![0u8; chk_bits * main_bytes];
    shake128_once(&[domain_prefix, b"|Hchk|", &h_1], &mut h_chk_raw);

    let qs_bit_off = wp + chk_bits;
    let mut q_main = Vec::with_capacity(main_len);
    q_main.extend_from_slice(&q_raw[..wp]);
    q_main.extend_from_slice(&q_raw[qs_bit_off..qs_bit_off + qs_bits]);
    let mut v_tilde_chk = f2_mat_mul_tags128_public(&h_chk_raw, chk_bits, main_bytes, main_len, &q_main);
    for r in 0..chk_bits {
        let ut_bit = (u_tilde[r >> 3] >> (r & 7)) & 1;
        v_tilde_chk[r] ^= q_raw[wp + r] ^ (delta_int & ct_bit_to_mask_u128(ut_bit as u64));
    }

    let mut q_wit_shifted = vec![0u128; wp];
    for j in 0..wp {
        let d0_b = (d_0[j >> 3] >> (j & 7)) & 1;
        q_wit_shifted[j] = q_raw[j] ^ (delta_int & ct_bit_to_mask_u128(d0_b as u64));
    }
    let q_stars = [
        tag_bits128_to_field_ct(&q_raw[qs_bit_off..qs_bit_off + 128]),
        tag_bits128_to_field_ct(&q_raw[qs_bit_off + 128..qs_bit_off + 256]),
        tag_bits128_to_field_ct(&q_raw[qs_bit_off + 256..qs_bit_off + 384]),
        tag_bits128_to_field_ct(&q_raw[qs_bit_off + 384..qs_bit_off + 512]),
        tag_bits128_to_field_ct(&q_raw[qs_bit_off + 512..qs_bit_off + 640]),
        tag_bits128_to_field_ct(&q_raw[qs_bit_off + 640..qs_bit_off + 768]),
    ];

    let w_view = BitWireVec {
        is_verifier: true,
        vals: Vec::new(),
        tags: q_wit_shifted,
        delta: delta_int,
    };
    let mut cb = Deg4QuickSilverBuilder::new(true, delta_int);
    build_deg4_fn(&mut cb, &w_view, &h_1);
    if pad_zero_bits > 0 {
        let dp = cb.delta_pows;
        cb.add_zero_poly(&PolyWireVec::from_bitwire_scalars(&w_view.slice(wit_bits, wp), dp));
    }

    let n_eq = cb.total_constraints();
    let mut chi_raw = vec![0u8; 2 * n_eq * 16];
    shake256_once(&[domain_prefix, b"|Chi|", &h_1], &mut chi_raw);
    let chi: Vec<u128> = chi_raw
        .chunks_exact(16)
        .map(|c| u128::from_le_bytes(c.try_into().unwrap()))
        .collect();
    let a0_hat_bytes = cb.finalize_verifier(&chi, q_stars, &a123_bytes);

    let mut v_chk_bytes = vec![0u8; chk_bits * 16];
    for r in 0..chk_bits {
        v_chk_bytes[16 * r..16 * (r + 1)].copy_from_slice(&v_tilde_chk[r].to_le_bytes());
    }
    let h_v_hat = shake256_32(&[domain_prefix, b"|Hv|", &v_chk_bytes, &a0_hat_bytes]);
    let c_2_hat = shake256_32(&[domain_prefix, b"|Ch2|", &h_1, u_tilde, &a123_bytes, &h_v_hat]);
    ct_eq_u8_slice(&c_2, &c_2_hat) == 0xFF
}

/// 2-lane (`256-bit`), `r_rounds`-round coupled-`GL_256(F_2)` (`U_2 L U_1`) per-round-scope-tweaked
/// `Rain-128` Davies-Meyer PRF Linkability Tag (`32 B` deterministic tag, `0` aborts).
#[derive(Clone)]
pub struct Rain256DMTagEngine {
    crs_dom: Vec<u8>,
    pub r_rounds: usize,
    mats: Vec<F2Matrix>,
}

impl Rain256DMTagEngine {
    pub fn new(crs_dom: &[u8], r_rounds: usize) -> Self {
        let mats = (0..r_rounds)
            .map(|r| {
                let r_le = (r as u16).to_le_bytes();
                sample_gl_f2_u2lu1(&[b"LRS-Rain256DM-M|", crs_dom, &r_le], 256)
            })
            .collect();
        Self {
            crs_dom: crs_dom.to_vec(),
            r_rounds,
            mats,
        }
    }

    pub const fn wit_bits(&self) -> usize {
        self.r_rounds * 2 * 129
    }

    pub fn derive_scope_tweaks(&self, scope: &[u8]) -> Vec<Vec<u8>> {
        let mut raw = vec![0u8; self.r_rounds * 32];
        shake256_once(
            &[
                b"InkPool-LRS-Tensor-Scope|",
                &self.crs_dom,
                b"|",
                &(scope.len() as u32).to_le_bytes(),
                scope,
            ],
            &mut raw,
        );
        (0..self.r_rounds)
            .map(|r| bytes_to_bits_le(&raw[r * 32..(r + 1) * 32], 256))
            .collect()
    }

    pub fn eval_with_witness(
        &self,
        k_bits256: &[u8],
        scope: &[u8],
    ) -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<Vec<u8>>) {
        debug_assert_eq!(k_bits256.len(), 256);
        let tweaks = self.derive_scope_tweaks(scope);
        let mut cur = k_bits256.to_vec();
        let mut wits = Vec::with_capacity(self.wit_bits());
        let mut state = vec![0u8; 256];
        for (r, tw_r) in tweaks.iter().enumerate().take(self.r_rounds) {
            for i in 0..256 {
                state[i] = cur[i] ^ tw_r[i];
            }
            let (y_bits, w_r) = eval_nyberg_sbox_batch_ct(&state);
            wits.extend_from_slice(&w_r);
            cur = self.mats[r].mul_vec_bits_ct(&y_bits);
        }
        let tag_bits: Vec<u8> = cur
            .iter()
            .zip(k_bits256.iter())
            .map(|(&a, &b)| a ^ b)
            .collect();
        let tag_bytes = bits_le_to_bytes(&tag_bits);
        (tag_bytes, tag_bits, wits, tweaks)
    }

    fn verify_in_deg4_qs(
        &self,
        cb: &mut Deg4QuickSilverBuilder,
        k_lanes_deg2: &PolyWireVec,
        sbox_wit_bw: &BitWireVec,
        tweaks: &[Vec<u8>],
        tag_lanes_const: [u128; 2],
    ) {
        debug_assert_eq!(k_lanes_deg2.len(), 2);
        debug_assert_eq!(k_lanes_deg2.deg, 2);
        debug_assert_eq!(sbox_wit_bw.len(), self.wit_bits());
        let dp = cb.delta_pows;
        let ones2 = [1u128, 1u128];
        let step_w = 2 * 129;

        let t0_bytes = bits_le_to_bytes(&tweaks[0]);
        let t0_lanes = [
            u128::from_le_bytes(t0_bytes[0..16].try_into().unwrap()),
            u128::from_le_bytes(t0_bytes[16..32].try_into().unwrap()),
        ];
        let x0_deg2 = k_lanes_deg2.xor_const(&t0_lanes);
        let w0 = sbox_wit_bw.slice(0, step_w);
        let y0_bw = w0.slice(0, 256);
        let z0_bw = w0.slice(256, 258);
        let y0_deg1 = PolyWireVec::from_bitwire_lanes(&y0_bw, dp);
        let z0_deg1 = PolyWireVec::from_bitwire_scalars(&z0_bw, dp);

        cb.add_zero_poly(&x0_deg2.mul(&y0_deg1).xor(&z0_deg1).xor_const(&ones2));
        cb.add_zero_poly(&x0_deg2.mul(&z0_deg1));
        cb.add_zero_poly(&y0_deg1.mul(&z0_deg1));
        let mut cur_bw = y0_bw.matmul_f2(&self.mats[0]);

        for (r, tw_r) in tweaks.iter().enumerate().take(self.r_rounds).skip(1) {
            let xr_bw = cur_bw.xor_const(tw_r);
            let xr_deg1 = PolyWireVec::from_bitwire_lanes(&xr_bw, dp);
            let wr = sbox_wit_bw.slice(r * step_w, (r + 1) * step_w);
            let yr_bw = wr.slice(0, 256);
            let zr_bw = wr.slice(256, 258);
            let yr_deg1 = PolyWireVec::from_bitwire_lanes(&yr_bw, dp);
            let zr_deg1 = PolyWireVec::from_bitwire_scalars(&zr_bw, dp);

            cb.add_zero_poly(&xr_deg1.mul(&yr_deg1).xor(&zr_deg1).xor_const(&ones2));
            cb.add_zero_poly(&xr_deg1.mul(&zr_deg1));
            cb.add_zero_poly(&yr_deg1.mul(&zr_deg1));
            cur_bw = yr_bw.matmul_f2(&self.mats[r]);
        }

        let out_deg1 = PolyWireVec::from_bitwire_lanes(&cur_bw, dp);
        cb.add_zero_poly(&out_deg1.xor(k_lanes_deg2).xor_const(&tag_lanes_const));
    }
}

/// Immutable, encapsulated, digest-bound contiguous `(m_blocks * radix, pk_bytes)` zero-padded
/// ring tensor + 32 B digest (`APP-P5C-PRECOMP-TENSOR-MUT`). All fields are private so external
/// callers can only obtain instances via validated `InkPoolLrs::prepare_ring_tensor*` constructors.
#[derive(Clone)]
pub struct PrecomputedRingTensor {
    ring_size: usize,
    pk_bytes: usize,
    n_pk_lanes: usize,
    radix: usize,
    radix_log2: usize,
    m_blocks: usize,
    pk_blocks_u8: Vec<u8>,
    ring_digest: [u8; 32],
    crs_dom_hash: [u8; 32],
}

impl PrecomputedRingTensor {
    #[inline]
    pub const fn ring_size(&self) -> usize {
        self.ring_size
    }

    #[inline]
    pub const fn pk_bytes(&self) -> usize {
        self.pk_bytes
    }

    #[inline]
    pub const fn n_pk_lanes(&self) -> usize {
        self.n_pk_lanes
    }

    #[inline]
    pub const fn radix(&self) -> usize {
        self.radix
    }

    #[inline]
    pub const fn ring_digest(&self) -> &[u8; 32] {
        &self.ring_digest
    }

    #[inline]
    pub fn pk_blocks_u8(&self) -> &[u8] {
        &self.pk_blocks_u8
    }

    /// Returns `true` iff every active public key in `0..self.ring_size` is non-zero (`OP 7`).
    pub fn all_nonzero_pks(&self) -> bool {
        if self.pk_bytes == 0 || self.ring_size < 2 {
            return false;
        }
        let active_len = self.ring_size.saturating_mul(self.pk_bytes);
        if active_len > self.pk_blocks_u8.len() {
            return false;
        }
        self.pk_blocks_u8[..active_len]
            .chunks_exact(self.pk_bytes)
            .all(|pk| pk.iter().any(|&b| b != 0))
    }

    /// Recomputes and verifies digest, CRS-domain binding, non-zero active PKs, and zero trailing padding.
    pub fn verify_digest(&self, crs_dom: &[u8]) -> bool {
        if !self.all_nonzero_pks() {
            return false;
        }
        let dom_h = shake256_32(&[b"InkPool-LRS-CrsDom|", crs_dom]);
        if ct_eq_u8_slice(&dom_h, &self.crs_dom_hash) != 0xFF {
            return false;
        }
        let active_len = self.ring_size.saturating_mul(self.pk_bytes);
        if active_len > self.pk_blocks_u8.len() {
            return false;
        }
        if self.pk_blocks_u8[active_len..].iter().any(|&b| b != 0) {
            return false;
        }
        let exp = shake256_32(&[
            b"InkPool-LRS-Ring|",
            crs_dom,
            &(self.ring_size as u32).to_le_bytes(),
            &self.pk_blocks_u8[..active_len],
        ]);
        ct_eq_u8_slice(&exp, &self.ring_digest) == 0xFF
    }
}

/// L1-cache-tiled Four-Russians contraction of tensor dimension `0` (`i_0 in 0..B-1`):
/// Exploits `F_2`-linearity of `X^{8*bp}` to shrink the byte LUT by `16x` (only `4 KB` per `i_0`,
/// `128 KB` total for `B = 32`), accumulating in a `32`-block L1-resident tile and folding `X^8`
/// once per block! Indexed ONLY by PUBLIC ring PK bytes (zero secret indexing, zero `div`).
fn step0_four_russians(
    pk_blocks_u8: &[u8],
    m_blocks: usize,
    b_rad: usize,
    pk_bytes: usize,
    n_pk_lanes: usize,
    q0: &[u128],
) -> Vec<u128> {
    debug_assert_eq!(q0.len(), b_rad);
    debug_assert_eq!(pk_blocks_u8.len(), m_blocks * b_rad * pk_bytes);

    let mut lut = vec![[0u128; 256]; b_rad];
    for (i0, tbl) in lut.iter_mut().enumerate().take(b_rad) {
        let mut basis = [0u128; 8];
        let mut cur = q0[i0];
        for slot in &mut basis {
            *slot = cur;
            cur = gf128_mul_x_ct(cur);
        }
        for (bit, &bv) in basis.iter().enumerate() {
            let step = 1usize << bit;
            for x in 0..step {
                tbl[step + x] = tbl[x] ^ bv;
            }
        }
    }

    let mut out = vec![0u128; m_blocks * n_pk_lanes];
    // 8-block tile keeps `pk_tile (13.3 KB) + acc (6.6 KB) + tbl (4 KB) = 23.9 KB < 32 KB` L1D-resident!
    const TILE_M: usize = 8;

    if pk_bytes == 53 && n_pk_lanes == 4 {
        let mut acc = vec![[0u128; 53]; TILE_M];
        let mut m_start = 0usize;
        while m_start < m_blocks {
            let chunk = (m_blocks - m_start).min(TILE_M);
            for row in acc.iter_mut().take(chunk) {
                *row = [0u128; 53];
            }
            for (i0, tbl) in lut.iter().enumerate().take(b_rad) {
                for (dm, acc_row) in acc.iter_mut().enumerate().take(chunk) {
                    let pk_off = ((m_start + dm) * b_rad + i0) * 53;
                    let pk_row: &[u8; 53] = pk_blocks_u8[pk_off..pk_off + 53].try_into().unwrap();
                    for bp in 0..53 {
                        acc_row[bp] ^= tbl[pk_row[bp] as usize];
                    }
                }
            }
            for (dm, acc_row) in acc.iter().enumerate().take(chunk) {
                let out_row = &mut out[(m_start + dm) * 4..(m_start + dm + 1) * 4];
                for (lane, out_slot) in out_row.iter_mut().enumerate() {
                    let b_start = lane * 16;
                    let b_end = (b_start + 16).min(53);
                    let mut val = 0u128;
                    for bp in (b_start..b_end).rev() {
                        val = gf128_mul_x8_ct(val) ^ acc_row[bp];
                    }
                    *out_slot = val;
                }
            }
            m_start += chunk;
        }
        return out;
    }

    let mut acc = vec![0u128; TILE_M * pk_bytes];
    let mut m_start = 0usize;
    while m_start < m_blocks {
        let chunk = (m_blocks - m_start).min(TILE_M);
        acc[..chunk * pk_bytes].fill(0);
        for (i0, tbl) in lut.iter().enumerate().take(b_rad) {
            for dm in 0..chunk {
                let pk_off = ((m_start + dm) * b_rad + i0) * pk_bytes;
                let pk_row = &pk_blocks_u8[pk_off..pk_off + pk_bytes];
                let acc_row = &mut acc[dm * pk_bytes..(dm + 1) * pk_bytes];
                for bp in 0..pk_bytes {
                    acc_row[bp] ^= tbl[pk_row[bp] as usize];
                }
            }
        }
        for dm in 0..chunk {
            let acc_row = &acc[dm * pk_bytes..(dm + 1) * pk_bytes];
            let out_row = &mut out[(m_start + dm) * n_pk_lanes..(m_start + dm + 1) * n_pk_lanes];
            for (lane, out_slot) in out_row.iter_mut().enumerate() {
                let b_start = lane * 16;
                let b_end = (b_start + 16).min(pk_bytes);
                let mut val = 0u128;
                for bp in (b_start..b_end).rev() {
                    val = gf128_mul_x8_ct(val) ^ acc_row[bp];
                }
                *out_slot = val;
            }
        }
        m_start += chunk;
    }
    out
}

/// 100% oblivious binary contraction of dimension `0` for secret `e0_bits in {0, 1}^B`:
/// ZERO secret indexing, ZERO LUTs, word-level branchless masked XOR!
fn step0_binary_oblivious(
    pk_blocks_u8: &[u8],
    m_blocks: usize,
    b_rad: usize,
    pk_bytes: usize,
    n_pk_lanes: usize,
    e0_bits: &[u8],
) -> Vec<u128> {
    debug_assert_eq!(e0_bits.len(), b_rad);
    let masks: Vec<u8> = e0_bits.iter().map(|&b| ct_bit_to_mask_u8(b)).collect();
    let mut out = vec![0u128; m_blocks * n_pk_lanes];
    let mut sel = vec![0u8; n_pk_lanes * 16];
    for m in 0..m_blocks {
        sel.fill(0);
        for (i0, &mask8) in masks.iter().enumerate().take(b_rad) {
            let pk_off = (m * b_rad + i0) * pk_bytes;
            let pk_row = &pk_blocks_u8[pk_off..pk_off + pk_bytes];
            let m64 = u64::from_ne_bytes([mask8; 8]);
            let mut bp = 0usize;
            while bp + 8 <= pk_bytes {
                let s = u64::from_le_bytes(sel[bp..bp + 8].try_into().unwrap());
                let p = u64::from_le_bytes(pk_row[bp..bp + 8].try_into().unwrap());
                sel[bp..bp + 8].copy_from_slice(&(s ^ (p & m64)).to_le_bytes());
                bp += 8;
            }
            while bp < pk_bytes {
                sel[bp] ^= pk_row[bp] & mask8;
                bp += 1;
            }
        }
        let out_row = &mut out[m * n_pk_lanes..(m + 1) * n_pk_lanes];
        for (lane, out_slot) in out_row.iter_mut().enumerate() {
            *out_slot = u128::from_le_bytes(sel[lane * 16..(lane + 1) * 16].try_into().unwrap());
        }
    }
    out
}

/// Associatively contract dimensions `d = 1, 2, 3` using `Gf128Plan` (ZERO `div`, 100% CT).
fn contract_steps_1_to_3(
    step0: &[u128],
    m_blocks0: usize,
    n_lanes: usize,
    q_rem: [&[u128]; 3],
    b_rad: usize,
    log2_b: usize,
) -> Vec<u128> {
    let mut cur = step0.to_vec();
    let mut m_cur = m_blocks0;
    let mut next_buf = Vec::new();
    for q_d in q_rem {
        debug_assert_eq!(q_d.len(), b_rad);
        if m_cur == 1 {
            let plan0 = Gf128Plan::new(q_d[0]);
            for val in cur.iter_mut().take(n_lanes) {
                *val = plan0.mul_ct(*val);
            }
            continue;
        }
        let m_next = (m_cur + b_rad - 1) >> log2_b;
        let active_b = b_rad.min(m_cur);
        let plans: Vec<Gf128Plan> = q_d[..active_b].iter().map(|&q| Gf128Plan::new(q)).collect();
        next_buf.clear();
        next_buf.resize(m_next * n_lanes, 0u128);
        for mn in 0..m_next {
            let dst = &mut next_buf[mn * n_lanes..(mn + 1) * n_lanes];
            let base_m = mn << log2_b;
            let end_b = active_b.min(m_cur - base_m);
            for (b, plan) in plans.iter().enumerate().take(end_b) {
                let src = &cur[(base_m + b) * n_lanes..(base_m + b + 1) * n_lanes];
                for l in 0..n_lanes {
                    dst[l] ^= plan.mul_ct(src[l]);
                }
            }
        }
        std::mem::swap(&mut cur, &mut next_buf);
        m_cur = m_next;
    }
    debug_assert_eq!(m_cur, 1);
    cur.truncate(n_lanes);
    cur
}

fn contract_ring_tensor_eval(ring_tensor: &PrecomputedRingTensor, q_dims: [&[u128]; 4]) -> Vec<u128> {
    let s0 = step0_four_russians(
        &ring_tensor.pk_blocks_u8,
        ring_tensor.m_blocks,
        ring_tensor.radix,
        ring_tensor.pk_bytes,
        ring_tensor.n_pk_lanes,
        q_dims[0],
    );
    contract_steps_1_to_3(
        &s0,
        ring_tensor.m_blocks,
        ring_tensor.n_pk_lanes,
        [q_dims[1], q_dims[2], q_dims[3]],
        ring_tensor.radix,
        ring_tensor.radix_log2,
    )
}

fn contract_ring_tensor_prover_poly(
    ring_tensor: &PrecomputedRingTensor,
    e_dims_bw: &[BitWireVec; 4],
    vander5_inv: &[[u128; 5]; 5],
) -> PolyWireVec {
    let n_lanes = ring_tensor.n_pk_lanes;
    let b_rad = ring_tensor.radix;
    let log2_b = ring_tensor.radix_log2;

    let s0_v = step0_four_russians(
        &ring_tensor.pk_blocks_u8,
        ring_tensor.m_blocks,
        b_rad,
        ring_tensor.pk_bytes,
        n_lanes,
        &e_dims_bw[0].tags,
    );
    let s0_e = step0_binary_oblivious(
        &ring_tensor.pk_blocks_u8,
        ring_tensor.m_blocks,
        b_rad,
        ring_tensor.pk_bytes,
        n_lanes,
        &e_dims_bw[0].vals,
    );

    let mut evals: Vec<Vec<u128>> = Vec::with_capacity(5);
    evals.push(contract_steps_1_to_3(
        &s0_v,
        ring_tensor.m_blocks,
        n_lanes,
        [&e_dims_bw[1].tags, &e_dims_bw[2].tags, &e_dims_bw[3].tags],
        b_rad,
        log2_b,
    ));

    let mut s0_k = vec![0u128; s0_v.len()];
    let mut q1 = vec![0u128; b_rad];
    let mut q2 = vec![0u128; b_rad];
    let mut q3 = vec![0u128; b_rad];

    for k in 1..5u8 {
        let alpha_k = k as u128;
        for idx in 0..s0_v.len() {
            s0_k[idx] = s0_v[idx] ^ gf128_mul_small_alpha_ct(s0_e[idx], k);
        }
        for b in 0..b_rad {
            q1[b] = e_dims_bw[1].tags[b] ^ (alpha_k & ct_bit_to_mask_u128(e_dims_bw[1].vals[b] as u64));
            q2[b] = e_dims_bw[2].tags[b] ^ (alpha_k & ct_bit_to_mask_u128(e_dims_bw[2].vals[b] as u64));
            q3[b] = e_dims_bw[3].tags[b] ^ (alpha_k & ct_bit_to_mask_u128(e_dims_bw[3].vals[b] as u64));
        }
        evals.push(contract_steps_1_to_3(
            &s0_k,
            ring_tensor.m_blocks,
            n_lanes,
            [&q1, &q2, &q3],
            b_rad,
            log2_b,
        ));
    }

    let mut coeffs = vec![[0u128; 5]; n_lanes];
    for (r, v_row) in vander5_inv.iter().enumerate() {
        for (c, eval_c) in evals.iter().enumerate() {
            let plan = Gf128Plan::new(v_row[c]);
            for l in 0..n_lanes {
                coeffs[l][r] ^= plan.mul_ct(eval_c[l]);
            }
        }
    }
    PolyWireVec {
        deg: 4,
        is_verifier: false,
        coeffs,
        q_eval: Vec::new(),
        delta_pows: [0u128; 5],
    }
}

#[derive(Clone, Copy, Debug)]
pub struct InkPoolLrsParams {
    pub name: &'static str,
    pub n_s_bits: usize,
    pub m_pk_bits: usize,
    pub n_k_bits: usize,
    pub tensor_radix: usize,
    pub r_tag_rounds: usize,
    pub vole: VoleithDeg4Profile,
}

impl InkPoolLrsParams {
    pub const fn pk_bytes(&self) -> usize {
        self.m_pk_bits.div_ceil(8)
    }
    pub const fn n_pk_lanes(&self) -> usize {
        self.m_pk_bits.div_ceil(128)
    }
    pub const fn sk_bytes(&self) -> usize {
        64 + self.pk_bytes()
    }
    pub const fn tag_bytes(&self) -> usize {
        self.n_k_bits >> 3
    }
    pub const fn radix_log2(&self) -> usize {
        self.tensor_radix.trailing_zeros() as usize
    }
    pub const fn max_ring_size(&self) -> usize {
        let b = self.tensor_radix;
        b * b * b * b
    }
    pub const fn tag_sbox_wit_bits(&self) -> usize {
        self.r_tag_rounds * 2 * 129
    }
    pub const fn wit_bits(&self) -> usize {
        self.n_s_bits + 4 * self.tensor_radix + self.tag_sbox_wit_bits()
    }
    pub const fn wit_bytes(&self) -> usize {
        self.wit_bits().div_ceil(8)
    }
    pub const fn sig_bytes(&self) -> usize {
        self.tag_bytes() + self.vole.proof_bytes(self.wit_bytes())
    }
    pub const fn sig_bytes_for_ring(&self, _ring_size: usize) -> usize {
        self.sig_bytes()
    }
}

pub const INKPOOL_LRS_TOY: InkPoolLrsParams = InkPoolLrsParams {
    name: "InkPool-LRS-Toy",
    n_s_bits: 64,
    m_pk_bits: 104,
    n_k_bits: 256,
    tensor_radix: 4,
    r_tag_rounds: 2,
    vole: VoleithDeg4Profile {
        tau: 6,
        k_depths: [5, 5, 5, 5, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        t_open: 25,
        w_grind: 4,
        h_chk_bytes: 16,
    },
};

pub const INKPOOL_LRS_128: InkPoolLrsParams = InkPoolLrsParams {
    name: "InkPool-LRS-128",
    n_s_bits: 264,
    m_pk_bits: 424,
    n_k_bits: 256,
    tensor_radix: 32,
    r_tag_rounds: 3,
    vole: VoleithDeg4Profile {
        tau: 7,
        k_depths: [17, 17, 17, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        t_open: 104,
        w_grind: 15,
        h_chk_bytes: 32,
    },
};

pub const INKPOOL_LRS_128F: InkPoolLrsParams = InkPoolLrsParams {
    name: "InkPool-LRS-128f",
    n_s_bits: 264,
    m_pk_bits: 424,
    n_k_bits: 256,
    tensor_radix: 32,
    r_tag_rounds: 3,
    vole: VoleithDeg4Profile {
        tau: 11,
        k_depths: [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 0, 0, 0, 0],
        t_open: 107,
        w_grind: 9,
        h_chk_bytes: 32,
    },
};

pub struct InkPoolLrs {
    pub params: InkPoolLrsParams,
    crs_dom: Vec<u8>,
    crs_dom_hash: [u8; 32],
    pub tag_eng: Rain256DMTagEngine,
    f_pairs_fg: Vec<u8>,
    l_lin_fg: Vec<u8>,
    fg_row_bytes: usize,
    f_pairs_u128: Vec<u128>,
    l_lin_u128: Vec<u128>,
    pair_a: Vec<usize>,
    pair_b: Vec<usize>,
    vander5_inv: [[u128; 5]; 5],
}

impl InkPoolLrs {
    pub fn new(params: InkPoolLrsParams) -> Self {
        assert!(params.tensor_radix.is_power_of_two() && params.tensor_radix >= 2);
        let crs_dom_str = format!(
            "LRS-{}-{}-{}-r{}",
            params.n_s_bits, params.m_pk_bits, params.n_k_bits, params.r_tag_rounds
        );
        let crs_dom = crs_dom_str.into_bytes();
        let crs_dom_hash = shake256_32(&[b"InkPool-LRS-CrsDom|", &crs_dom]);
        let tag_eng = Rain256DMTagEngine::new(&crs_dom, params.r_tag_rounds);

        let n_s = params.n_s_bits;
        let m_tot = params.m_pk_bits + params.n_k_bits;
        let n_pairs = (n_s * (n_s - 1)) >> 1;
        let fg_row_bytes = m_tot.div_ceil(8);
        let mut raw = vec![0u8; (n_pairs + n_s) * fg_row_bytes];
        shake256_once(&[b"InkPool-LRS-QUADCRS|", &crs_dom], &mut raw);
        let l_lin_fg = raw.split_off(n_pairs * fg_row_bytes);

        let n_pk_l = params.n_pk_lanes();
        let n_fg_l = n_pk_l + 2;
        let pack_rows_to_lanes = |rows_bytes: &[u8], n_rows: usize| -> Vec<u128> {
            let mut out = vec![0u128; n_rows * n_fg_l];
            for r in 0..n_rows {
                let row = &rows_bytes[r * fg_row_bytes..(r + 1) * fg_row_bytes];
                let dst = &mut out[r * n_fg_l..(r + 1) * n_fg_l];
                for b in 0..params.m_pk_bits {
                    let bit = ((row[b >> 3] >> (b & 7)) & 1) as u128;
                    dst[b >> 7] |= bit << (b & 127);
                }
                for b in 0..params.n_k_bits {
                    let src_b = params.m_pk_bits + b;
                    let bit = ((row[src_b >> 3] >> (src_b & 7)) & 1) as u128;
                    dst[n_pk_l + (b >> 7)] |= bit << (b & 127);
                }
            }
            out
        };

        let f_pairs_u128 = pack_rows_to_lanes(&raw, n_pairs);
        let l_lin_u128 = pack_rows_to_lanes(&l_lin_fg, n_s);

        let b_rad = params.tensor_radix;
        let mut pair_a = Vec::with_capacity((b_rad * (b_rad - 1)) >> 1);
        let mut pair_b = Vec::with_capacity((b_rad * (b_rad - 1)) >> 1);
        for a in 0..b_rad {
            for b in (a + 1)..b_rad {
                pair_a.push(a);
                pair_b.push(b);
            }
        }
        let vander5_inv = build_gf128_vandermonde5_inv();

        Self {
            params,
            crs_dom,
            crs_dom_hash,
            tag_eng,
            f_pairs_fg: raw,
            l_lin_fg,
            fg_row_bytes,
            f_pairs_u128,
            l_lin_u128,
            pair_a,
            pair_b,
            vander5_inv,
        }
    }

    fn eval_quad_crs_ct(&self, s_bits: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let rb = self.fg_row_bytes;
        let mut out_bytes = vec![0u8; rb];
        let mut idx = 0usize;
        for i in 0..p.n_s_bits {
            let si = s_bits[i];
            xor_and_mask_bytes_ct(&mut out_bytes, &self.l_lin_fg[i * rb..(i + 1) * rb], si);
            for &sj in &s_bits[(i + 1)..p.n_s_bits] {
                xor_and_mask_bytes_ct(&mut out_bytes, &self.f_pairs_fg[idx * rb..(idx + 1) * rb], si & sj);
                idx += 1;
            }
        }
        let all_bits = bytes_to_bits_le(&out_bytes, p.m_pk_bits + p.n_k_bits);
        (all_bits[..p.m_pk_bits].to_vec(), all_bits[p.m_pk_bits..].to_vec())
    }

    fn eval_quad_crs_field_vec(&self, q_s: &[u128], lin_scale: u128) -> Vec<u128> {
        let p = &self.params;
        let n_s = p.n_s_bits;
        let n_fg_l = p.n_pk_lanes() + 2;
        let q_plans: Vec<Gf128Plan> = q_s.iter().map(|&q| Gf128Plan::new(q)).collect();

        let mut quad_acc = vec![0u128; n_fg_l];
        let mut row_sum = vec![0u128; n_fg_l];
        let mut idx = 0usize;
        for i in 0..(n_s - 1) {
            row_sum.fill(0);
            for pj in q_plans.iter().take(n_s).skip(i + 1) {
                let f_row = &self.f_pairs_u128[idx * n_fg_l..(idx + 1) * n_fg_l];
                for l in 0..n_fg_l {
                    row_sum[l] ^= pj.mul_ct(f_row[l]);
                }
                idx += 1;
            }
            let pi = &q_plans[i];
            for l in 0..n_fg_l {
                quad_acc[l] ^= pi.mul_ct(row_sum[l]);
            }
        }

        if lin_scale == 0 {
            return quad_acc;
        }
        let mut lin_acc = vec![0u128; n_fg_l];
        for (i, pi) in q_plans.iter().enumerate().take(n_s) {
            let l_row = &self.l_lin_u128[i * n_fg_l..(i + 1) * n_fg_l];
            for l in 0..n_fg_l {
                lin_acc[l] ^= pi.mul_ct(l_row[l]);
            }
        }
        if lin_scale == 1 {
            for l in 0..n_fg_l {
                quad_acc[l] ^= lin_acc[l];
            }
        } else {
            let ps = Gf128Plan::new(lin_scale);
            for l in 0..n_fg_l {
                quad_acc[l] ^= ps.mul_ct(lin_acc[l]);
            }
        }
        quad_acc
    }

    fn eval_implicit_fg_poly(&self, s_w: &BitWireVec, delta_pows: [u128; 5]) -> PolyWireVec {
        let p = &self.params;
        let n_s = p.n_s_bits;
        let n_fg_l = p.n_pk_lanes() + 2;
        if s_w.is_verifier {
            let q_fg = self.eval_quad_crs_field_vec(&s_w.tags, delta_pows[1]);
            return PolyWireVec {
                deg: 2,
                is_verifier: true,
                coeffs: Vec::new(),
                q_eval: q_fg,
                delta_pows,
            };
        }

        let s_bits = &s_w.vals;
        let c0 = self.eval_quad_crs_field_vec(&s_w.tags, 0);
        let q_plus_s: Vec<u128> = s_w
            .tags
            .iter()
            .zip(s_bits.iter())
            .map(|(&t, &b)| t ^ (b as u128))
            .collect();
        let p1 = self.eval_quad_crs_field_vec(&q_plus_s, 1);

        let mut c2 = vec![0u128; n_fg_l];
        let mut idx = 0usize;
        for i in 0..n_s {
            let mi = ct_bit_to_mask_u128(s_bits[i] as u64);
            let l_row = &self.l_lin_u128[i * n_fg_l..(i + 1) * n_fg_l];
            for l in 0..n_fg_l {
                c2[l] ^= l_row[l] & mi;
            }
            for j in (i + 1)..n_s {
                let mij = ct_bit_to_mask_u128((s_bits[i] & s_bits[j]) as u64);
                let f_row = &self.f_pairs_u128[idx * n_fg_l..(idx + 1) * n_fg_l];
                for l in 0..n_fg_l {
                    c2[l] ^= f_row[l] & mij;
                }
                idx += 1;
            }
        }

        let mut coeffs = Vec::with_capacity(n_fg_l);
        for l in 0..n_fg_l {
            let c1_l = c0[l] ^ p1[l] ^ c2[l];
            coeffs.push([c0[l], c1_l, c2[l], 0, 0]);
        }
        PolyWireVec {
            deg: 2,
            is_verifier: false,
            coeffs,
            q_eval: Vec::new(),
            delta_pows,
        }
    }

    pub fn prepare_ring_tensor_from_flat(&self, flat_pks: &[u8], r_len: usize) -> Option<PrecomputedRingTensor> {
        let p = &self.params;
        let pb = p.pk_bytes();
        if r_len < 2 || r_len > p.max_ring_size() || flat_pks.len() != r_len * pb {
            return None;
        }
        let rem_pk = p.m_pk_bits & 7;
        if rem_pk != 0 {
            let mask_hi = !((1u8 << rem_pk) - 1);
            for i in 0..r_len {
                if (flat_pks[(i + 1) * pb - 1] & mask_hi) != 0 {
                    return None;
                }
            }
        }
        // OP 7 zero-key admission exclusion (`pk_i != 0` closes trivial `s = 0` witness)
        for i in 0..r_len {
            if flat_pks[i * pb..(i + 1) * pb].iter().all(|&b| b == 0) {
                return None;
            }
        }

        // Exact duplicate check via fast 8-byte prefix sort + exact run verification (public data!)
        let take = pb.min(8);
        let mut keys: Vec<(u64, u32)> = Vec::with_capacity(r_len);
        for i in 0..r_len {
            let mut tmp = [0u8; 8];
            tmp[..take].copy_from_slice(&flat_pks[i * pb..i * pb + take]);
            keys.push((u64::from_le_bytes(tmp), i as u32));
        }
        keys.sort_unstable_by_key(|&(k, _)| k);
        let mut pos = 0usize;
        while pos + 1 < r_len {
            if keys[pos].0 == keys[pos + 1].0 {
                let start = pos;
                let pref = keys[pos].0;
                while pos < r_len && keys[pos].0 == pref {
                    pos += 1;
                }
                let mut run: Vec<&[u8]> = keys[start..pos]
                    .iter()
                    .map(|&(_, idx)| {
                        let ii = idx as usize;
                        &flat_pks[ii * pb..(ii + 1) * pb]
                    })
                    .collect();
                run.sort_unstable();
                for w in run.windows(2) {
                    if w[0] == w[1] {
                        return None;
                    }
                }
            } else {
                pos += 1;
            }
        }

        let ring_digest = shake256_32(&[
            b"InkPool-LRS-Ring|",
            &self.crs_dom,
            &(r_len as u32).to_le_bytes(),
            flat_pks,
        ]);

        let b_rad = p.tensor_radix;
        let log2_b = p.radix_log2();
        let m_blocks = (r_len + b_rad - 1) >> log2_b;
        let padded_len = m_blocks * b_rad * pb;
        let mut pk_blocks_u8 = vec![0u8; padded_len];
        pk_blocks_u8[..flat_pks.len()].copy_from_slice(flat_pks);

        Some(PrecomputedRingTensor {
            ring_size: r_len,
            pk_bytes: pb,
            n_pk_lanes: p.n_pk_lanes(),
            radix: b_rad,
            radix_log2: log2_b,
            m_blocks,
            pk_blocks_u8,
            ring_digest,
            crs_dom_hash: self.crs_dom_hash,
        })
    }

    pub fn prepare_ring_tensor(&self, ring_pks: &[Vec<u8>]) -> Option<PrecomputedRingTensor> {
        let p = &self.params;
        let r_len = ring_pks.len();
        let pb = p.pk_bytes();
        if r_len < 2 || r_len > p.max_ring_size() {
            return None;
        }
        let mut flat = Vec::with_capacity(r_len * pb);
        for pk in ring_pks {
            if pk.len() != pb {
                return None;
            }
            flat.extend_from_slice(pk);
        }
        self.prepare_ring_tensor_from_flat(&flat, r_len)
    }

    pub fn compute_ring_digest(&self, ring_pks: &[Vec<u8>]) -> Option<[u8; 32]> {
        self.prepare_ring_tensor(ring_pks).map(|t| t.ring_digest)
    }

    pub fn compute_ring_merkle_root(&self, ring_pks: &[Vec<u8>]) -> Option<Vec<u8>> {
        self.compute_ring_digest(ring_pks).map(|d| d.to_vec())
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let raw = shake256_32(&[b"InkPool-LRS-Seed|", seed]);
        let mut attempt = 0u32;
        loop {
            let mut exp = [0u8; 64];
            if attempt == 0 {
                shake256_once(&[b"InkPool-LRS-KG|", &raw], &mut exp);
            } else {
                shake256_once(&[b"InkPool-LRS-KG-Retry|", &raw, &attempt.to_le_bytes()], &mut exp);
            }
            let sk_master = &exp[0..32];
            let seed_s = &exp[32..64];
            let mut s_raw = vec![0u8; p.n_s_bits.div_ceil(8)];
            shake256_once(&[b"InkPool-LRS-S|", seed_s], &mut s_raw);
            let s_bits = bytes_to_bits_le(&s_raw, p.n_s_bits);
            let (pk_bits, _) = self.eval_quad_crs_ct(&s_bits);
            let pk = bits_le_to_bytes(&pk_bits);
            debug_assert_eq!(pk.len(), p.pk_bytes());
            if pk.iter().any(|&b| b != 0) {
                let mut sk = Vec::with_capacity(p.sk_bytes());
                sk.extend_from_slice(sk_master);
                sk.extend_from_slice(seed_s);
                sk.extend_from_slice(&pk);
                return (pk, sk);
            }
            attempt = attempt.wrapping_add(1);
        }
    }

    pub fn eval_link_tag(&self, sk: &[u8], scope: &[u8]) -> Vec<u8> {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes());
        let seed_s = &sk[32..64];
        let mut s_raw = vec![0u8; p.n_s_bits.div_ceil(8)];
        shake256_once(&[b"InkPool-LRS-S|", seed_s], &mut s_raw);
        let s_bits = bytes_to_bits_le(&s_raw, p.n_s_bits);
        let (_, k_bits) = self.eval_quad_crs_ct(&s_bits);
        self.tag_eng.eval_with_witness(&k_bits, scope).0
    }

    fn run_lrs_deg4_qs(
        &self,
        cb: &mut Deg4QuickSilverBuilder,
        w_view: &BitWireVec,
        ring_tensor: &PrecomputedRingTensor,
        tag_bytes: &[u8],
        tweaks: &[Vec<u8>],
    ) {
        let p = &self.params;
        let b_rad = p.tensor_radix;
        let log2_b = p.radix_log2();
        let dp = cb.delta_pows;
        let tag_lanes_const = [
            u128::from_le_bytes(tag_bytes[0..16].try_into().unwrap()),
            u128::from_le_bytes(tag_bytes[16..32].try_into().unwrap()),
        ];
        let ones_b = vec![1u128; b_rad];

        let mut off = 0usize;
        let s_w = w_view.slice(off, off + p.n_s_bits);
        off += p.n_s_bits;

        let mut e_dims_bw_vec = Vec::with_capacity(4);
        let mut e_dims_poly = Vec::with_capacity(4);
        for _d in 0..4 {
            let ed_bw = w_view.slice(off, off + b_rad);
            off += b_rad;
            let ed_poly = PolyWireVec::from_bitwire_scalars(&ed_bw, dp);
            let sum_bw = ed_bw.xor_range_single_bit(0, b_rad);
            cb.add_zero_poly(&PolyWireVec::from_bitwire_scalars(&sum_bw, dp).xor_const(&[1u128]));
            cb.add_zero_poly(&ed_poly.mul(&ed_poly.xor_const(&ones_b)));
            let ea = PolyWireVec::from_bitwire_scalars(&ed_bw.index(&self.pair_a), dp);
            let eb = PolyWireVec::from_bitwire_scalars(&ed_bw.index(&self.pair_b), dp);
            cb.add_zero_poly(&ea.mul(&eb));
            e_dims_bw_vec.push(ed_bw);
            e_dims_poly.push(ed_poly);
        }
        let e_dims_bw: [BitWireVec; 4] = e_dims_bw_vec.try_into().ok().unwrap();

        let r_len = ring_tensor.ring_size;
        if r_len < p.max_ring_size() {
            let mask_b = b_rad - 1;
            let q_digits = [
                r_len & mask_b,
                (r_len >> log2_b) & mask_b,
                (r_len >> (2 * log2_b)) & mask_b,
                (r_len >> (3 * log2_b)) & mask_b,
            ];
            let mut prefix_prod: Option<PolyWireVec> = None;
            for d in [3usize, 2, 1, 0] {
                let qd = q_digits[d];
                let start_forbid = if d == 0 { qd } else { qd + 1 };
                if start_forbid < b_rad {
                    let tail_bw = e_dims_bw[d].xor_range_single_bit(start_forbid, b_rad);
                    let tail_poly = PolyWireVec::from_bitwire_scalars(&tail_bw, dp);
                    let guard_poly = match &prefix_prod {
                        None => tail_poly,
                        Some(pp) => pp.mul(&tail_poly),
                    };
                    cb.add_zero_poly(&guard_poly);
                }
                let eq_qd_poly = e_dims_poly[d].slice(qd, qd + 1);
                prefix_prod = Some(match prefix_prod {
                    None => eq_qd_poly,
                    Some(pp) => pp.mul(&eq_qd_poly),
                });
            }
        }

        let tag_sbox_w = w_view.slice(off, off + p.tag_sbox_wit_bits());
        off += p.tag_sbox_wit_bits();
        debug_assert_eq!(off, p.wit_bits());

        let fg_deg2 = self.eval_implicit_fg_poly(&s_w, dp);
        let f_pk_deg2 = fg_deg2.slice(0, p.n_pk_lanes());
        let k_lanes_deg2 = fg_deg2.slice(p.n_pk_lanes(), p.n_pk_lanes() + 2);

        let pk_sel_deg4 = if cb.is_verifier {
            let q_sel = contract_ring_tensor_eval(
                ring_tensor,
                [
                    &e_dims_bw[0].tags,
                    &e_dims_bw[1].tags,
                    &e_dims_bw[2].tags,
                    &e_dims_bw[3].tags,
                ],
            );
            PolyWireVec {
                deg: 4,
                is_verifier: true,
                coeffs: Vec::new(),
                q_eval: q_sel,
                delta_pows: dp,
            }
        } else {
            contract_ring_tensor_prover_poly(ring_tensor, &e_dims_bw, &self.vander5_inv)
        };
        cb.add_zero_poly(&pk_sel_deg4.xor(&f_pk_deg2));

        self.tag_eng
            .verify_in_deg4_qs(cb, &k_lanes_deg2, &tag_sbox_w, tweaks, tag_lanes_const);
    }

    /// Constant-time signing over a precomputed `PrecomputedRingTensor`:
    /// performs a 100% oblivious full-ring PK scan (ZERO secret-indexed `ring_pks[signer_idx]` loads
    /// and ZERO `memcmp` calls — closing `CT-P5C-LRS-SIGNER-IDX-LOAD` unconditionally!).
    pub fn sign_with_tensor(
        &self,
        sk: &[u8],
        signer_idx: usize,
        ring_tensor: &PrecomputedRingTensor,
        scope: &[u8],
        message: &[u8],
        opt_rand: &[u8],
    ) -> Vec<u8> {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes());
        let r_len = ring_tensor.ring_size;
        assert!(signer_idx < r_len);
        assert_eq!(ring_tensor.pk_bytes, p.pk_bytes());
        assert_eq!(ring_tensor.radix, p.tensor_radix);
        assert!(
            ring_tensor.all_nonzero_pks(),
            "PrecomputedRingTensor contains all-zero public key (OP 7)"
        );
        assert_eq!(
            ct_eq_u8_slice(&ring_tensor.crs_dom_hash, &self.crs_dom_hash),
            0xFF,
            "PrecomputedRingTensor CRS domain mismatch"
        );

        let sk_master = &sk[0..32];
        let seed_s = &sk[32..64];
        let pk_own = &sk[64..];
        let pb = p.pk_bytes();

        // Strictly oblivious full-ring scan: ZERO secret-indexed loads, ZERO memcmp!
        let mut matched = 0u8;
        for i in 0..r_len {
            let idx_m = (ct_eq_u32(i as u32, signer_idx as u32) & 0xFF) as u8;
            let pk_i = &ring_tensor.pk_blocks_u8[i * pb..(i + 1) * pb];
            let pk_m = ct_eq_u8_slice(pk_i, pk_own);
            matched |= idx_m & pk_m;
        }
        assert_eq!(
            ct_barrier_u8(matched),
            0xFF,
            "Signer public key does not match ring at signer_idx"
        );

        let mut s_raw = vec![0u8; p.n_s_bits.div_ceil(8)];
        shake256_once(&[b"InkPool-LRS-S|", seed_s], &mut s_raw);
        let s_bits = bytes_to_bits_le(&s_raw, p.n_s_bits);
        let (_pk_bits, k_bits) = self.eval_quad_crs_ct(&s_bits);
        let (tag_bytes, _tag_bits, tag_sbox_wit, tweaks) = self.tag_eng.eval_with_witness(&k_bits, scope);

        let b_rad = p.tensor_radix;
        let log2_b = p.radix_log2();
        let mask_b = (b_rad - 1) as u32;
        let mut w_bits_raw = Vec::with_capacity(p.wit_bits());
        w_bits_raw.extend_from_slice(&s_bits);
        let mut idx_cur = signer_idx as u32;
        for _d in 0..4 {
            let digit = idx_cur & mask_b;
            for a in 0..b_rad {
                w_bits_raw.push((ct_eq_u32(a as u32, digit) & 1) as u8);
            }
            idx_cur >>= log2_b;
        }
        w_bits_raw.extend_from_slice(&tag_sbox_wit);
        debug_assert_eq!(w_bits_raw.len(), p.wit_bits());

        let scope_h = shake256_32(&[
            b"InkPool-LRS-ScopeBind|",
            &(scope.len() as u32).to_le_bytes(),
            scope,
        ]);
        let msg_h = shake256_32(&[
            b"InkPool-LRS-MsgBind|",
            &(message.len() as u32).to_le_bytes(),
            message,
        ]);
        let mut stmt_bind = Vec::with_capacity(4 + 32 + 32 + 32 + tag_bytes.len());
        stmt_bind.extend_from_slice(&(r_len as u32).to_le_bytes());
        stmt_bind.extend_from_slice(&ring_tensor.ring_digest);
        stmt_bind.extend_from_slice(&scope_h);
        stmt_bind.extend_from_slice(&msg_h);
        stmt_bind.extend_from_slice(&tag_bytes);

        let rnd = shake256_32(&[b"InkPool-LRS-OptRand|", opt_rand]);
        let mut rho48 = [0u8; 48];
        shake256_once(&[b"InkPool-LRS-Rand|", sk_master, &stmt_bind, &rnd], &mut rho48);

        let mut dom_pref = Vec::with_capacity(b"InkPool-LRS|".len() + p.name.len());
        dom_pref.extend_from_slice(b"InkPool-LRS|");
        dom_pref.extend_from_slice(p.name.as_bytes());

        let vole_proof = voleith_deg4_prove_streaming(
            &p.vole,
            &dom_pref,
            &stmt_bind,
            &w_bits_raw,
            &rho48,
            |cb, wv, _| self.run_lrs_deg4_qs(cb, wv, ring_tensor, &tag_bytes, &tweaks),
        );

        let mut sig = Vec::with_capacity(tag_bytes.len() + vole_proof.len());
        sig.extend_from_slice(&tag_bytes);
        sig.extend_from_slice(&vole_proof);
        debug_assert_eq!(sig.len(), p.sig_bytes());
        sig
    }

    pub fn sign_with_rand(
        &self,
        sk: &[u8],
        signer_idx: usize,
        ring_pks: &[Vec<u8>],
        scope: &[u8],
        message: &[u8],
        opt_rand: &[u8],
    ) -> Vec<u8> {
        let ring_tensor = self
            .prepare_ring_tensor(ring_pks)
            .expect("Invalid ring_pks in LRS sign");
        self.sign_with_tensor(sk, signer_idx, &ring_tensor, scope, message, opt_rand)
    }

    pub fn verify_with_tensor(
        &self,
        ring_tensor: &PrecomputedRingTensor,
        scope: &[u8],
        message: &[u8],
        signature: &[u8],
    ) -> bool {
        let p = &self.params;
        if signature.len() != p.sig_bytes()
            || ring_tensor.pk_bytes != p.pk_bytes()
            || ring_tensor.radix != p.tensor_radix
            || !ring_tensor.all_nonzero_pks()
            || ct_eq_u8_slice(&ring_tensor.crs_dom_hash, &self.crs_dom_hash) != 0xFF
        {
            return false;
        }
        let tag_bytes = &signature[..p.tag_bytes()];
        let vole_proof = &signature[p.tag_bytes()..];
        let tweaks = self.tag_eng.derive_scope_tweaks(scope);

        let scope_h = shake256_32(&[
            b"InkPool-LRS-ScopeBind|",
            &(scope.len() as u32).to_le_bytes(),
            scope,
        ]);
        let msg_h = shake256_32(&[
            b"InkPool-LRS-MsgBind|",
            &(message.len() as u32).to_le_bytes(),
            message,
        ]);
        let mut stmt_bind = Vec::with_capacity(4 + 32 + 32 + 32 + tag_bytes.len());
        stmt_bind.extend_from_slice(&(ring_tensor.ring_size as u32).to_le_bytes());
        stmt_bind.extend_from_slice(&ring_tensor.ring_digest);
        stmt_bind.extend_from_slice(&scope_h);
        stmt_bind.extend_from_slice(&msg_h);
        stmt_bind.extend_from_slice(tag_bytes);

        let mut dom_pref = Vec::with_capacity(b"InkPool-LRS|".len() + p.name.len());
        dom_pref.extend_from_slice(b"InkPool-LRS|");
        dom_pref.extend_from_slice(p.name.as_bytes());

        voleith_deg4_verify_streaming(
            &p.vole,
            &dom_pref,
            &stmt_bind,
            p.wit_bits(),
            vole_proof,
            |cb, wv, _| self.run_lrs_deg4_qs(cb, wv, ring_tensor, tag_bytes, &tweaks),
        )
    }

    pub fn verify(&self, ring_pks: &[Vec<u8>], scope: &[u8], message: &[u8], signature: &[u8]) -> bool {
        if signature.len() != self.params.sig_bytes() {
            return false;
        }
        let Some(ring_tensor) = self.prepare_ring_tensor(ring_pks) else {
            return false;
        };
        self.verify_with_tensor(&ring_tensor, scope, message, signature)
    }

    pub fn link(&self, sig_a: &[u8], sig_b: &[u8]) -> bool {
        let tb = self.params.tag_bytes();
        if sig_a.len() < tb || sig_b.len() < tb {
            return false;
        }
        ct_eq_u8_slice(&sig_a[..tb], &sig_b[..tb]) == 0xFF
    }

    /// Expose Verifier-side 4D Four-Russians tensor contraction for microbenchmarking up to `R = 2^20`.
    pub fn benchmark_verifier_tensor_contraction(
        ring_tensor: &PrecomputedRingTensor,
        q_dims: [&[u128]; 4],
    ) -> Vec<u128> {
        contract_ring_tensor_eval(ring_tensor, q_dims)
    }
}

// ============================================================================
// 6. Protocol 2: `InkPool-Blind-Sign-128` (Abort-Free, ROS-Immune Blind Sig)
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub struct InkPoolBlindParams {
    pub name: &'static str,
    pub mq_n_bits: usize,
    pub d_iss: usize,
    pub b_etcr: usize,
    pub b_csum: usize,
    pub r_wots: usize,
    pub r_merkle: usize,
    pub vole: VoleithProfile,
}

impl InkPoolBlindParams {
    pub const fn y_mq_bytes(&self) -> usize {
        self.mq_n_bits.div_ceil(8)
    }
    pub const fn pk_bytes(&self) -> usize {
        self.y_mq_bytes() + 32
    }
    pub const fn q_max_issuances(&self) -> usize {
        1usize << self.d_iss
    }
    pub const fn n_chains(&self) -> usize {
        self.b_etcr + self.b_csum
    }
    pub const fn blind_req_bytes(&self) -> usize {
        32
    }
    pub const fn blind_resp_bytes(&self) -> usize {
        2 + 32 + self.n_chains() * 16 + self.d_iss * 32
    }
    pub fn popcount_carry_bits(&self) -> usize {
        let mut cols = vec![0usize; self.b_csum + 1];
        cols[0] = self.b_etcr;
        let mut carries = 0usize;
        for c_idx in 0..self.b_csum {
            while cols[c_idx] >= 3 {
                cols[c_idx] -= 2;
                cols[c_idx + 1] += 1;
                carries += 1;
            }
            if cols[c_idx] == 2 {
                cols[c_idx] = 1;
                cols[c_idx + 1] += 1;
                carries += 1;
            }
        }
        carries
    }
}

pub const INKPOOL_BLIND_TOY: InkPoolBlindParams = InkPoolBlindParams {
    name: "InkPool-Blind-Sign-Toy",
    mq_n_bits: 40,
    d_iss: 4,
    b_etcr: 24,
    b_csum: 5,
    r_wots: 2,
    r_merkle: 2,
    vole: VOLE_P5C_TOY,
};

pub const INKPOOL_BLIND_128: InkPoolBlindParams = InkPoolBlindParams {
    name: "InkPool-Blind-Sign-128",
    mq_n_bits: 168,
    d_iss: 8,
    b_etcr: 136,
    b_csum: 8,
    r_wots: 3,
    r_merkle: 3,
    vole: VOLE_P5C_128,
};

pub const INKPOOL_BLIND_128F: InkPoolBlindParams = InkPoolBlindParams {
    name: "InkPool-Blind-Sign-128f",
    mq_n_bits: 168,
    d_iss: 8,
    b_etcr: 136,
    b_csum: 8,
    r_wots: 3,
    r_merkle: 3,
    vole: VOLE_P5C_128F,
};

pub fn eval_popcount_adder_with_witness(h_bits: &[u8], b_csum: usize) -> (Vec<u8>, Vec<u8>) {
    let mut cols: Vec<Vec<u8>> = vec![Vec::new(); b_csum + 1];
    cols[0].extend_from_slice(h_bits);
    let mut carries = Vec::new();
    let mut w_bits = Vec::with_capacity(b_csum);

    for c_idx in 0..b_csum {
        let mut col = std::mem::take(&mut cols[c_idx]);
        let mut head = 0usize;
        while col.len() - head >= 3 {
            let a = col[head];
            let b = col[head + 1];
            let cin = col[head + 2];
            head += 3;
            let s = a ^ b ^ cin;
            let cout = cin ^ ((a ^ cin) & (b ^ cin));
            col.push(s);
            cols[c_idx + 1].push(cout);
            carries.push(cout);
        }
        if col.len() - head == 2 {
            let a = col[head];
            let b = col[head + 1];
            head += 2;
            let s = a ^ b;
            let cout = a & b;
            col.push(s);
            cols[c_idx + 1].push(cout);
            carries.push(cout);
        }
        w_bits.push(if col.len() - head == 1 { col[head] } else { 0 });
    }
    let csum_bits: Vec<u8> = w_bits.into_iter().map(|w| 1 ^ w).collect();
    (csum_bits, carries)
}

fn verify_popcount_adder_in_qs(
    cb: &mut QuickSilverBuilder,
    h_wire: &BitWireVec,
    carry_wire: &BitWireVec,
    b_csum: usize,
) -> BitWireVec {
    let mut cols: Vec<Vec<BitWireVec>> = vec![Vec::new(); b_csum + 1];
    for i in 0..h_wire.len() {
        cols[0].push(h_wire.slice(i, i + 1));
    }
    let mut c_cur = 0usize;
    let mut lhs_list: Vec<BitWireVec> = Vec::new();
    let mut rhs_list: Vec<BitWireVec> = Vec::new();
    let mut lin_list: Vec<BitWireVec> = Vec::new();
    let mut w_out_list: Vec<BitWireVec> = Vec::with_capacity(b_csum);

    for c_idx in 0..b_csum {
        let mut col = std::mem::take(&mut cols[c_idx]);
        let mut head = 0usize;
        while col.len() - head >= 3 {
            let a = col[head].clone();
            let b = col[head + 1].clone();
            let cin = col[head + 2].clone();
            head += 3;
            let s = a.xor_wire(&b).xor_wire(&cin);
            let cout = carry_wire.slice(c_cur, c_cur + 1);
            c_cur += 1;
            lhs_list.push(a.xor_wire(&cin));
            rhs_list.push(b.xor_wire(&cin));
            lin_list.push(cin.xor_wire(&cout));
            col.push(s);
            cols[c_idx + 1].push(cout);
        }
        if col.len() - head == 2 {
            let a = col[head].clone();
            let b = col[head + 1].clone();
            head += 2;
            let s = a.xor_wire(&b);
            let cout = carry_wire.slice(c_cur, c_cur + 1);
            c_cur += 1;
            lhs_list.push(a);
            rhs_list.push(b);
            lin_list.push(cout.clone());
            col.push(s);
            cols[c_idx + 1].push(cout);
        }
        if col.len() - head == 1 {
            w_out_list.push(col[head].clone());
        } else {
            w_out_list.push(BitWireVec::zero(1, cb.is_verifier, cb.delta));
        }
    }
    debug_assert_eq!(c_cur, carry_wire.len());
    if !lhs_list.is_empty() {
        let lhs_refs: Vec<&BitWireVec> = lhs_list.iter().collect();
        let rhs_refs: Vec<&BitWireVec> = rhs_list.iter().collect();
        let lin_refs: Vec<&BitWireVec> = lin_list.iter().collect();
        cb.add_quad_batch(
            &BitWireVec::concat(&lhs_refs).as_gf128_scalars(),
            &BitWireVec::concat(&rhs_refs).as_gf128_scalars(),
            Some(&BitWireVec::concat(&lin_refs).as_gf128_scalars()),
            None,
        );
    }
    let w_refs: Vec<&BitWireVec> = w_out_list.iter().collect();
    BitWireVec::concat(&w_refs).xor_const(&vec![1u8; b_csum])
}

pub struct BlindSignerState {
    pub pk: Vec<u8>,
    pub sk_seed: [u8; 32],
    pub x_mq_seed: [u8; 32],
    pub levels: Vec<Vec<Vec<u8>>>,
    pub next_idx: usize,
    eng: BlindPkEngines,
}

impl BlindSignerState {
    pub fn wots_engine(&self) -> &Rain128BatchEngine {
        &self.eng.wots_eng
    }
}

#[derive(Clone)]
pub struct BlindUserState {
    pub pk: Vec<u8>,
    pub message: Vec<u8>,
    pub r_blind_bits: Vec<u8>,
    pub com_bytes: Vec<u8>,
}

#[derive(Clone)]
struct BlindPkEngines {
    wots_eng: Rain128BatchEngine,
    wide_eng: RainWideTreeCompressor,
    merkle_eng: RainJive256Engine,
    lvl_tweak_mats: Vec<F2Matrix>, // each is `512 x (d_iss - 1 - ell)` (already sliced `[:, 1:]`)
}

pub struct InkPoolBlindSign {
    pub params: InkPoolBlindParams,
    crs_dom: Vec<u8>,
    com_jive: RainJive256Engine,
    f_mq_pairs: Vec<u8>,
    l_mq_lin: Vec<u8>,
    mq_rb: usize,
}

impl InkPoolBlindSign {
    pub fn new(params: InkPoolBlindParams) -> Self {
        let crs_dom_str = format!(
            "Blind-{}-d{}-b{}-r{}-{}",
            params.mq_n_bits, params.d_iss, params.b_etcr, params.r_wots, params.r_merkle
        );
        let crs_dom = crs_dom_str.into_bytes();
        let mut com_tag = Vec::with_capacity(b"Blind-Com|".len() + crs_dom.len());
        com_tag.extend_from_slice(b"Blind-Com|");
        com_tag.extend_from_slice(&crs_dom);
        let com_jive = RainJive256Engine::new(&com_tag, params.r_merkle);

        let n = params.mq_n_bits;
        let n_pairs = (n * (n - 1)) / 2;
        let mq_rb = n.div_ceil(8);
        let mut raw = vec![0u8; (n_pairs + n) * mq_rb];
        shake256_once(&[b"InkPool-Blind-MQ2CRS|", &crs_dom], &mut raw);
        let l_mq_lin = raw.split_off(n_pairs * mq_rb);

        Self {
            params,
            crs_dom,
            com_jive,
            f_mq_pairs: raw,
            l_mq_lin,
            mq_rb,
        }
    }

    fn build_pk_engines(&self, pk: &[u8]) -> BlindPkEngines {
        let p = &self.params;
        let y_mq = &pk[..p.y_mq_bytes()];
        let pk_seed = shake256_32(&[b"InkPool-Blind-PKSeed|", &self.crs_dom, b"|", y_mq]);
        let wots_eng = Rain128BatchEngine::new(&pk_seed, p.n_chains(), p.d_iss, p.r_wots);
        let wide_eng = RainWideTreeCompressor::new(&pk_seed, 2 + p.n_chains());
        let mut m_tag = Vec::with_capacity(b"Blind-Merkle|".len() + 32);
        m_tag.extend_from_slice(b"Blind-Merkle|");
        m_tag.extend_from_slice(&pk_seed);
        let merkle_eng = RainJive256Engine::new(&m_tag, p.r_merkle);

        let mut lvl_tweak_mats = Vec::with_capacity(p.d_iss);
        for ell in 0..p.d_iss {
            let rem_bits = p.d_iss - ell;
            let mut raw = vec![0u8; rem_bits * 64];
            let ell_le = (ell as u16).to_le_bytes();
            shake256_once(&[b"Blind-NodeAdrs|", &pk_seed, &ell_le], &mut raw);
            let mut mat = F2Matrix::zeros(512, rem_bits);
            for col in 0..rem_bits {
                let bits = bytes_to_bits_le(&raw[col * 64..(col + 1) * 64], 512);
                for (row, &b) in bits.iter().enumerate() {
                    if b != 0 {
                        mat.set_bit(row, col);
                    }
                }
            }
            lvl_tweak_mats.push(mat.slice_cols(1));
        }

        BlindPkEngines {
            wots_eng,
            wide_eng,
            merkle_eng,
            lvl_tweak_mats,
        }
    }

    pub fn wit_bits(&self) -> usize {
        let p = &self.params;
        let n_in = 2 + p.n_chains();
        let n_bl1 = n_in.div_ceil(16);
        let l2_in = 2 * n_bl1;
        let n_bl2 = if l2_in > 4 { l2_in.div_ceil(16) } else { 0 };
        let wide_wit = (n_bl1 + n_bl2) * (2 * 16 * 129) + 3 * 4 * 129;
        let com_wit = self.com_jive.wit_bits_per_call();
        let merkle_wit = p.r_merkle * 4 * 129;
        256 + 256
            + com_wit
            + 256
            + com_wit
            + p.popcount_carry_bits()
            + p.d_iss
            + 128 * p.n_chains()
            + p.r_wots * p.n_chains() * 129
            + 128 * p.n_chains()
            + wide_wit
            + p.d_iss * (256 + 256 + merkle_wit)
    }

    pub fn sig_bytes(&self) -> usize {
        let wb = self.wit_bits().div_ceil(8);
        self.params.vole.proof_bytes(wb)
    }

    fn eval_mq2_identity_ct(&self, seed_x: &[u8; 32]) -> Vec<u8> {
        let n = self.params.mq_n_bits;
        let rb = self.mq_rb;
        let mut raw = vec![0u8; rb];
        shake256_once(&[b"InkPool-Blind-MQ2W|", seed_x], &mut raw);
        let x_bits = bytes_to_bits_le(&raw, n);

        let mut y_bytes = vec![0u8; rb];
        let mut idx = 0usize;
        for i in 0..n {
            let xi = x_bits[i];
            xor_and_mask_bytes_ct(&mut y_bytes, &self.l_mq_lin[i * rb..(i + 1) * rb], xi);
            for &xj in &x_bits[(i + 1)..n] {
                xor_and_mask_bytes_ct(&mut y_bytes, &self.f_mq_pairs[idx * rb..(idx + 1) * rb], xi & xj);
                idx += 1;
            }
        }
        let rem = n & 7;
        if rem != 0 {
            y_bytes[rb - 1] &= (1u8 << rem) - 1;
        }
        y_bytes
    }

    fn derive_slot_secrets(&self, sk_seed: &[u8; 32], slot_idx: usize) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let mut raw = vec![0u8; 32 + p.n_chains() * 16];
        shake256_once(
            &[b"InkPool-Blind-Slot|", sk_seed, &(slot_idx as u32).to_le_bytes()],
            &mut raw,
        );
        let r_iss_bits = bytes_to_bits_le(&raw[..32], 256);
        let x_chains_bits = bytes_to_bits_le(&raw[32..], 128 * p.n_chains());
        (r_iss_bits, x_chains_bits)
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, BlindSignerState) {
        let p = &self.params;
        let raw = shake256_32(&[b"InkPool-Blind-Seed|", seed]);
        let mut exp = [0u8; 64];
        shake256_once(&[b"InkPool-Blind-KG|", &raw], &mut exp);
        let mut sk_seed = [0u8; 32];
        let mut x_mq_seed = [0u8; 32];
        sk_seed.copy_from_slice(&exp[0..32]);
        x_mq_seed.copy_from_slice(&exp[32..64]);

        let y_mq = self.eval_mq2_identity_ct(&x_mq_seed);
        let mut temp_pk = Vec::with_capacity(p.pk_bytes());
        temp_pk.extend_from_slice(&y_mq);
        temp_pk.resize(p.pk_bytes(), 0);
        let eng = self.build_pk_engines(&temp_pk);

        let q_max = p.q_max_issuances();
        let mut lvl0 = Vec::with_capacity(q_max);
        let mut wide_in = Vec::with_capacity(256 + 128 * p.n_chains());
        for idx in 0..q_max {
            let (r_b, x_b) = self.derive_slot_secrets(&sk_seed, idx);
            let (y_b, _) = eng.wots_eng.eval_all_chains_with_witness(&x_b, idx);
            wide_in.clear();
            wide_in.extend_from_slice(&r_b);
            wide_in.extend_from_slice(&y_b);
            let (leaf, _) = eng.wide_eng.eval_with_witness(&wide_in);
            lvl0.push(leaf);
        }

        let mut levels = Vec::with_capacity(p.d_iss + 1);
        levels.push(lvl0);
        let mut in512 = vec![0u8; 512];
        for ell in 0..p.d_iss {
            let prev = &levels[ell];
            let n_parents = prev.len() / 2;
            let rem_b = p.d_iss - 1 - ell;
            let mut dom = Vec::with_capacity(13);
            dom.extend_from_slice(b"Blind-Node|");
            dom.extend_from_slice(&(ell as u16).to_le_bytes());
            let mut nxt = Vec::with_capacity(n_parents);
            for p_i in 0..n_parents {
                in512[..256].copy_from_slice(&prev[2 * p_i]);
                in512[256..512].copy_from_slice(&prev[2 * p_i + 1]);
                let tw = if rem_b > 0 {
                    let p_bits: Vec<u8> = (0..rem_b).map(|u| ((p_i >> u) & 1) as u8).collect();
                    Some(eng.lvl_tweak_mats[ell].mul_vec_bits_ct(&p_bits))
                } else {
                    None
                };
                nxt.push(eng.merkle_eng.eval_no_wit(&in512, &dom, tw.as_deref()));
            }
            levels.push(nxt);
        }
        let root_iss = bits_le_to_bytes(&levels[p.d_iss][0]);
        let mut pk = Vec::with_capacity(p.pk_bytes());
        pk.extend_from_slice(&y_mq);
        pk.extend_from_slice(&root_iss);
        let st = BlindSignerState {
            pk: pk.clone(),
            sk_seed,
            x_mq_seed,
            levels,
            next_idx: 0,
            eng,
        };
        (pk, st)
    }

    pub fn user_blind_with_rand(
        &self,
        pk: &[u8],
        message: &[u8],
        opt_rand: &[u8],
    ) -> Option<(Vec<u8>, BlindUserState)> {
        let p = &self.params;
        if pk.len() != p.pk_bytes() {
            return None;
        }
        let rem_mq = p.mq_n_bits & 7;
        if rem_mq != 0 && (pk[p.y_mq_bytes() - 1] & !((1u8 << rem_mq) - 1)) != 0 {
            return None;
        }
        let r_raw = shake256_32(&[b"InkPool-Blind-UserRand|", opt_rand]);
        let r_bits = bytes_to_bits_le(&r_raw, 256);
        let m_dig = shake256_32(&[
            b"InkPool-Blind-Msg|",
            pk,
            &(message.len() as u32).to_le_bytes(),
            message,
        ]);
        let m_bits = bytes_to_bits_le(&m_dig, 256);
        let mut in512 = Vec::with_capacity(512);
        in512.extend_from_slice(&m_bits);
        in512.extend_from_slice(&r_bits);
        let (com_bits, _) = self.com_jive.eval_with_witness(&in512, b"UserCom", None);
        let com_bytes = bits_le_to_bytes(&com_bits);
        Some((
            com_bytes.clone(),
            BlindUserState {
                pk: pk.to_vec(),
                message: message.to_vec(),
                r_blind_bits: r_bits,
                com_bytes,
            },
        ))
    }

    pub fn signer_sign(&self, sk_state: &mut BlindSignerState, blind_req: &[u8]) -> Option<Vec<u8>> {
        let p = &self.params;
        if blind_req.len() != p.blind_req_bytes() || sk_state.next_idx >= p.q_max_issuances() {
            return None;
        }
        let idx = sk_state.next_idx;
        sk_state.next_idx += 1;
        self.signer_sign_slot_ct(sk_state, idx, blind_req)
    }

    /// Constant-time blind issuance at explicit slot `idx` (used by `signer_sign` and Dudect audit).
    pub fn signer_sign_slot_ct(
        &self,
        sk_state: &BlindSignerState,
        idx: usize,
        blind_req: &[u8],
    ) -> Option<Vec<u8>> {
        let p = &self.params;
        if blind_req.len() != p.blind_req_bytes() || idx >= p.q_max_issuances() {
            return None;
        }

        let eng = &sk_state.eng;
        let (r_iss_bits, x_bits) = self.derive_slot_secrets(&sk_state.sk_seed, idx);
        let (y_bits, _) = eng.wots_eng.eval_all_chains_with_witness(&x_bits, idx);

        let com_bits = bytes_to_bits_le(blind_req, 256);
        let mut etcr_in = Vec::with_capacity(512);
        etcr_in.extend_from_slice(&r_iss_bits);
        etcr_in.extend_from_slice(&com_bits);
        let (etcr_full, _) = self.com_jive.eval_with_witness(&etcr_in, b"SlotETCR", None);
        let h_bits = &etcr_full[..p.b_etcr];
        let (csum_bits, _) = eval_popcount_adder_with_witness(h_bits, p.b_csum);
        let mut b_vec = Vec::with_capacity(p.n_chains());
        b_vec.extend_from_slice(h_bits);
        b_vec.extend_from_slice(&csum_bits);

        let mut s_bits = vec![0u8; p.n_chains() * 128];
        for (c, &bc) in b_vec.iter().enumerate().take(p.n_chains()) {
            let m = ct_bit_to_mask_u8(bc);
            for b in 0..128 {
                let i = c * 128 + b;
                s_bits[i] = y_bits[i] ^ (m & (x_bits[i] ^ y_bits[i]));
            }
        }
        let s_bytes = bits_le_to_bytes(&s_bits);

        let mut resp = Vec::with_capacity(p.blind_resp_bytes());
        resp.extend_from_slice(&(idx as u16).to_le_bytes());
        resp.extend_from_slice(&bits_le_to_bytes(&r_iss_bits));
        resp.extend_from_slice(&s_bytes);
        let mut cur_i = idx;
        for ell in 0..p.d_iss {
            resp.extend_from_slice(&bits_le_to_bytes(&sk_state.levels[ell][cur_i ^ 1]));
            cur_i >>= 1;
        }
        debug_assert_eq!(resp.len(), p.blind_resp_bytes());
        Some(resp)
    }

    fn run_blind_qs(
        &self,
        cb: &mut QuickSilverBuilder,
        w_view: &BitWireVec,
        pk: &[u8],
        m_bits: &[u8],
        eng: &BlindPkEngines,
    ) -> (u128, u128) {
        let p = &self.params;
        let cw = self.com_jive.wit_bits_per_call();
        let mut off = 0usize;
        let r_blind_w = w_view.slice(off, off + 256);
        off += 256;
        let com_w = w_view.slice(off, off + 256);
        off += 256;
        let com_sbox_w = w_view.slice(off, off + cw);
        off += cw;
        let r_iss_w = w_view.slice(off, off + 256);
        off += 256;
        let etcr_sbox_w = w_view.slice(off, off + cw);
        off += cw;
        let carry_w = w_view.slice(off, off + p.popcount_carry_bits());
        off += p.popcount_carry_bits();
        let idx_bits_w = w_view.slice(off, off + p.d_iss);
        off += p.d_iss;
        let s_chains_w = w_view.slice(off, off + 128 * p.n_chains());
        off += 128 * p.n_chains();
        let wots_len = eng.wots_eng.sbox_wit_bits_total();
        let wots_sbox_w = w_view.slice(off, off + wots_len);
        off += wots_len;
        let y_chains_w = w_view.slice(off, off + 128 * p.n_chains());
        off += 128 * p.n_chains();
        let wide_len = eng.wide_eng.wit_bits_total();
        let wide_sbox_w = w_view.slice(off, off + wide_len);
        off += wide_len;

        // 1. `com == RainJive256(m_bits || r_blind)`
        let m_const_w = BitWireVec::zero(256, cb.is_verifier, cb.delta).xor_const(m_bits);
        let com_calc = self.com_jive.verify_in_qs(
            cb,
            &BitWireVec::concat(&[&m_const_w, &r_blind_w]),
            &com_sbox_w,
            b"UserCom",
            None,
        );
        cb.add_linear_zero_batch(&com_calc.xor_wire(&com_w).pack_gf128_lanes(), None);

        // 2. `h = RainJive256(R_iss || com)[0..b_etcr]` + exact integer popcount checksum
        let etcr_out = self.com_jive.verify_in_qs(
            cb,
            &BitWireVec::concat(&[&r_iss_w, &com_w]),
            &etcr_sbox_w,
            b"SlotETCR",
            None,
        );
        let h_w = etcr_out.slice(0, p.b_etcr);
        let csum_w = verify_popcount_adder_in_qs(cb, &h_w, &carry_w, p.b_csum);
        let b_vec_w = BitWireVec::concat(&[&h_w, &csum_w]);

        // 3. `N_chains` slot-tweaked `Rain-128` evaluations + degree-2 chain mux
        let z_lanes = eng
            .wots_eng
            .verify_all_chains_in_qs(cb, &s_chains_w, &wots_sbox_w, &idx_bits_w);
        let s_lanes = s_chains_w.pack_gf128_lanes();
        let y_lanes = y_chains_w.pack_gf128_lanes();
        cb.add_quad_batch(
            &b_vec_w.as_gf128_scalars(),
            &z_lanes.xor_wire(&s_lanes),
            Some(&y_lanes.xor_wire(&s_lanes)),
            None,
        );

        // 4. Wide `RainJive` compression `(R_iss || Y_0..Y_{N-1}) -> leaf_idx`
        let mut cur_node = eng
            .wide_eng
            .verify_in_qs(cb, &BitWireVec::concat(&[&r_iss_w, &y_chains_w]), &wide_sbox_w);

        // 5. Depth-`d_iss` address-tweaked Merkle path
        let mw = eng.merkle_eng.wit_bits_per_call();
        for ell in 0..p.d_iss {
            let sib_ell = w_view.slice(off, off + 256);
            off += 256;
            let left_ell = w_view.slice(off, off + 256);
            off += 256;
            let lvl_sbox = w_view.slice(off, off + mw);
            off += mw;

            let b_ell = idx_bits_w.slice(ell, ell + 1);
            let diff_256 = cur_node.xor_wire(&sib_ell);
            cb.add_quad_batch(
                &b_ell.index(&[0, 0]).as_gf128_scalars(),
                &diff_256.pack_gf128_lanes(),
                Some(&left_ell.xor_wire(&cur_node).pack_gf128_lanes()),
                None,
            );
            let right_ell = diff_256.xor_wire(&left_ell);

            let adrs_tw = if p.d_iss - 1 - ell > 0 {
                Some(idx_bits_w.slice(ell + 1, p.d_iss).matmul_f2(&eng.lvl_tweak_mats[ell]))
            } else {
                None
            };
            let mut dom = Vec::with_capacity(13);
            dom.extend_from_slice(b"Blind-Node|");
            dom.extend_from_slice(&(ell as u16).to_le_bytes());
            cur_node = eng.merkle_eng.verify_in_qs(
                cb,
                &BitWireVec::concat(&[&left_ell, &right_ell]),
                &lvl_sbox,
                &dom,
                adrs_tw.as_ref(),
            );
        }

        let root_iss = &pk[p.y_mq_bytes()..];
        let root_lanes = [
            u128::from_le_bytes(root_iss[0..16].try_into().unwrap()),
            u128::from_le_bytes(root_iss[16..32].try_into().unwrap()),
        ];
        cb.add_linear_zero_batch(&cur_node.pack_gf128_lanes(), Some(&root_lanes));
        debug_assert_eq!(off, self.wit_bits());
        (0u128, 0u128)
    }

    pub fn user_unblind_with_rand(
        &self,
        user_state: &BlindUserState,
        blind_resp: &[u8],
        opt_rand: &[u8],
    ) -> Option<Vec<u8>> {
        let p = &self.params;
        if blind_resp.len() != p.blind_resp_bytes() {
            return None;
        }
        let pk = &user_state.pk;
        let eng = self.build_pk_engines(pk);

        let idx = u16::from_le_bytes(blind_resp[0..2].try_into().unwrap()) as usize;
        if idx >= p.q_max_issuances() {
            return None;
        }
        let r_iss_bits = bytes_to_bits_le(&blind_resp[2..34], 256);
        let s_end = 34 + p.n_chains() * 16;
        let s_bits_flat = bytes_to_bits_le(&blind_resp[34..s_end], 128 * p.n_chains());
        let sibs_raw = &blind_resp[s_end..];

        let m_dig = shake256_32(&[
            b"InkPool-Blind-Msg|",
            pk,
            &(user_state.message.len() as u32).to_le_bytes(),
            &user_state.message,
        ]);
        let m_bits = bytes_to_bits_le(&m_dig, 256);
        let mut com_in = Vec::with_capacity(512);
        com_in.extend_from_slice(&m_bits);
        com_in.extend_from_slice(&user_state.r_blind_bits);
        let (com_bits, com_sbox_wit) = self.com_jive.eval_with_witness(&com_in, b"UserCom", None);
        if ct_eq_u8_slice(&bits_le_to_bytes(&com_bits), &user_state.com_bytes) != 0xFF {
            return None;
        }

        let mut etcr_in = Vec::with_capacity(512);
        etcr_in.extend_from_slice(&r_iss_bits);
        etcr_in.extend_from_slice(&com_bits);
        let (etcr_full, etcr_sbox_wit) = self.com_jive.eval_with_witness(&etcr_in, b"SlotETCR", None);
        let h_bits = &etcr_full[..p.b_etcr];
        let (csum_bits, carry_wit) = eval_popcount_adder_with_witness(h_bits, p.b_csum);
        let mut b_vec = Vec::with_capacity(p.n_chains());
        b_vec.extend_from_slice(h_bits);
        b_vec.extend_from_slice(&csum_bits);

        let (z_bits_flat, wots_sbox_wit) = eng.wots_eng.eval_all_chains_with_witness(&s_bits_flat, idx);
        let mut y_bits_flat = vec![0u8; 128 * p.n_chains()];
        for (c, &bc) in b_vec.iter().enumerate().take(p.n_chains()) {
            let m = ct_bit_to_mask_u8(bc);
            for b in 0..128 {
                let i = c * 128 + b;
                y_bits_flat[i] = s_bits_flat[i] ^ (m & (z_bits_flat[i] ^ s_bits_flat[i]));
            }
        }

        let mut wide_in = Vec::with_capacity(256 + 128 * p.n_chains());
        wide_in.extend_from_slice(&r_iss_bits);
        wide_in.extend_from_slice(&y_bits_flat);
        let (mut cur_bits, wide_sbox_wit) = eng.wide_eng.eval_with_witness(&wide_in);

        let idx_bits: Vec<u8> = (0..p.d_iss).map(|u| ((idx >> u) & 1) as u8).collect();
        let mut merkle_wits = Vec::new();
        let mut in512 = vec![0u8; 512];
        for ell in 0..p.d_iss {
            let sib_bits = bytes_to_bits_le(&sibs_raw[ell * 32..(ell + 1) * 32], 256);
            let bm = ct_bit_to_mask_u8(idx_bits[ell]);
            let mut left_bits = vec![0u8; 256];
            let mut right_bits = vec![0u8; 256];
            for b in 0..256 {
                left_bits[b] = cur_bits[b] ^ (bm & (sib_bits[b] ^ cur_bits[b]));
                right_bits[b] = sib_bits[b] ^ (bm & (cur_bits[b] ^ sib_bits[b]));
            }
            let tw = if p.d_iss - 1 - ell > 0 {
                Some(eng.lvl_tweak_mats[ell].mul_vec_bits_ct(&idx_bits[ell + 1..]))
            } else {
                None
            };
            in512[..256].copy_from_slice(&left_bits);
            in512[256..512].copy_from_slice(&right_bits);
            let mut dom = Vec::with_capacity(13);
            dom.extend_from_slice(b"Blind-Node|");
            dom.extend_from_slice(&(ell as u16).to_le_bytes());
            let (nxt_bits, lvl_sbox) = eng.merkle_eng.eval_with_witness(&in512, &dom, tw.as_deref());
            cur_bits = nxt_bits;
            merkle_wits.extend_from_slice(&sib_bits);
            merkle_wits.extend_from_slice(&left_bits);
            merkle_wits.extend_from_slice(&lvl_sbox);
        }

        if ct_eq_u8_slice(&bits_le_to_bytes(&cur_bits), &pk[p.y_mq_bytes()..]) != 0xFF {
            return None;
        }

        let mut w_bits_raw = Vec::with_capacity(self.wit_bits());
        w_bits_raw.extend_from_slice(&user_state.r_blind_bits);
        w_bits_raw.extend_from_slice(&com_bits);
        w_bits_raw.extend_from_slice(&com_sbox_wit);
        w_bits_raw.extend_from_slice(&r_iss_bits);
        w_bits_raw.extend_from_slice(&etcr_sbox_wit);
        w_bits_raw.extend_from_slice(&carry_wit);
        w_bits_raw.extend_from_slice(&idx_bits);
        w_bits_raw.extend_from_slice(&s_bits_flat);
        w_bits_raw.extend_from_slice(&wots_sbox_wit);
        w_bits_raw.extend_from_slice(&y_bits_flat);
        w_bits_raw.extend_from_slice(&wide_sbox_wit);
        w_bits_raw.extend_from_slice(&merkle_wits);
        debug_assert_eq!(w_bits_raw.len(), self.wit_bits());

        let stmt_bind = shake256_32(&[
            b"InkPool-Blind-Stmt|",
            pk,
            &(user_state.message.len() as u32).to_le_bytes(),
            &user_state.message,
        ]);
        let rnd = shake256_32(&[b"InkPool-Blind-UnblindRand|", opt_rand]);
        let mut rho48 = [0u8; 48];
        shake256_once(&[b"InkPool-Blind-VOLE|", &stmt_bind, &rnd], &mut rho48);

        let mut dom_pref = Vec::with_capacity(b"InkPool-Blind|".len() + p.name.len());
        dom_pref.extend_from_slice(b"InkPool-Blind|");
        dom_pref.extend_from_slice(p.name.as_bytes());

        let sig = voleith_prove_streaming(&p.vole, &dom_pref, &stmt_bind, &w_bits_raw, &rho48, |cb, wv, _| {
            self.run_blind_qs(cb, wv, pk, &m_bits, &eng)
        });
        Some(sig)
    }

    pub fn verify(&self, pk: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let p = &self.params;
        if pk.len() != p.pk_bytes() || signature.len() != self.sig_bytes() {
            return false;
        }
        let rem_mq = p.mq_n_bits & 7;
        if rem_mq != 0 && (pk[p.y_mq_bytes() - 1] & !((1u8 << rem_mq) - 1)) != 0 {
            return false;
        }
        let m_dig = shake256_32(&[
            b"InkPool-Blind-Msg|",
            pk,
            &(message.len() as u32).to_le_bytes(),
            message,
        ]);
        let m_bits = bytes_to_bits_le(&m_dig, 256);
        let stmt_bind = shake256_32(&[
            b"InkPool-Blind-Stmt|",
            pk,
            &(message.len() as u32).to_le_bytes(),
            message,
        ]);
        let eng = self.build_pk_engines(pk);
        let mut dom_pref = Vec::with_capacity(b"InkPool-Blind|".len() + p.name.len());
        dom_pref.extend_from_slice(b"InkPool-Blind|");
        dom_pref.extend_from_slice(p.name.as_bytes());

        voleith_verify_streaming(&p.vole, &dom_pref, &stmt_bind, self.wit_bits(), signature, |cb, wv, _| {
            self.run_blind_qs(cb, wv, pk, &m_bits, &eng)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lrs_tensor_math_and_four_russians_exact() {
        // 1. Check gf128_mul_x8_ct == 8x gf128_mul_x_ct
        for val in [
            0u128,
            1u128,
            1u128 << 127,
            1u128 << 120,
            0xFEDC_BA98_7654_3210_0123_4567_89AB_CDEFu128,
        ] {
            let mut slow = val;
            for _ in 0..8 {
                slow = gf128_mul_x_ct(slow);
            }
            assert_eq!(gf128_mul_x8_ct(val), slow);
        }

        // 2. Check V * V^{-1} == I_5
        let inv = build_gf128_vandermonde5_inv();
        let pts = [0u128, 1, 2, 3, 4];
        for (r, &pt) in pts.iter().enumerate() {
            let mut v_row = [0u128; 5];
            let mut cur = 1u128;
            for (c, slot) in v_row.iter_mut().enumerate() {
                *slot = if c == 0 || pt != 0 { cur } else { 0 };
                cur = gf128_mul_ct(cur, pt);
            }
            for c in 0..5 {
                let mut acc = 0u128;
                for k in 0..5 {
                    acc ^= gf128_mul_ct(v_row[k], inv[k][c]);
                }
                assert_eq!(acc, if r == c { 1 } else { 0 });
            }
        }

        // 3. Verify step0_four_russians exact match for BOTH general (13 B) and specialized (53 B)
        for (b_rad, pb, n_lanes) in [(4usize, 13usize, 1usize), (32usize, 53usize, 4usize)] {
            let m_blocks = 3usize;
            let mut raw = vec![0u8; m_blocks * b_rad * pb];
            shake128_once(&[b"test-fr-pks|", &(pb as u32).to_le_bytes()], &mut raw);
            let mut q_raw = vec![0u8; b_rad * 16];
            shake128_once(&[b"test-fr-q0|", &(pb as u32).to_le_bytes()], &mut q_raw);
            let q0: Vec<u128> = q_raw
                .chunks_exact(16)
                .map(|c| u128::from_le_bytes(c.try_into().unwrap()))
                .collect();
            let got = step0_four_russians(&raw, m_blocks, b_rad, pb, n_lanes, &q0);
            for m in 0..m_blocks {
                for lane in 0..n_lanes {
                    let mut exp = 0u128;
                    for (i0, &q_val) in q0.iter().enumerate().take(b_rad) {
                        let off = (m * b_rad + i0) * pb;
                        let mut b16 = [0u8; 16];
                        let bs = lane * 16;
                        let be = (bs + 16).min(pb);
                        b16[..(be - bs)].copy_from_slice(&raw[off + bs..off + be]);
                        exp ^= gf128_mul_ct(u128::from_le_bytes(b16), q_val);
                    }
                    assert_eq!(got[m * n_lanes + lane], exp);
                }
            }
        }
    }

    #[test]
    fn test_axis5c_lrs_toy_and_blind_toy_end_to_end() {
        assert_eq!(INKPOOL_LRS_128.sig_bytes(), 3890);
        assert_eq!(INKPOOL_LRS_128F.sig_bytes(), 5162);

        // 1. InkPool-LRS-Toy (R=8 & R=64, Link, Non-Link, Diff-Scope, Tamper)
        let lrs = InkPoolLrs::new(INKPOOL_LRS_TOY);
        let mut pks = Vec::new();
        let mut sks = Vec::new();
        for i in 0..64 {
            let (pk, sk) = lrs.keygen_with_seed(format!("lrs-toy-kg-{}", i).as_bytes());
            pks.push(pk);
            sks.push(sk);
        }
        let ring8 = &pks[..8];
        let sig_a = lrs.sign_with_rand(&sks[3], 3, ring8, b"election-2026", b"vote-yes", b"r1");
        let sig_b = lrs.sign_with_rand(&sks[3], 3, ring8, b"election-2026", b"vote-no", b"r2");
        let sig_c = lrs.sign_with_rand(&sks[5], 5, ring8, b"election-2026", b"vote-yes", b"r3");
        let sig_d = lrs.sign_with_rand(&sks[3], 3, ring8, b"election-2027", b"vote-yes", b"r4");
        assert!(lrs.verify(ring8, b"election-2026", b"vote-yes", &sig_a));
        assert!(lrs.verify(ring8, b"election-2026", b"vote-no", &sig_b));
        assert!(lrs.verify(ring8, b"election-2026", b"vote-yes", &sig_c));
        assert!(lrs.verify(ring8, b"election-2027", b"vote-yes", &sig_d));
        assert!(lrs.link(&sig_a, &sig_b));
        assert!(!lrs.link(&sig_a, &sig_c));
        assert!(!lrs.link(&sig_a, &sig_d));
        assert!(!lrs.verify(ring8, b"election-2026", b"wrong-msg", &sig_a));

        // R = 64 non-power-of-4 boundary check (`signer_idx = 0` and `signer_idx = 63`)
        let sig_0 = lrs.sign_with_rand(&sks[0], 0, &pks, b"r64-scope", b"m0", b"o0");
        let sig_63 = lrs.sign_with_rand(&sks[63], 63, &pks, b"r64-scope", b"m63", b"o63");
        assert_eq!(sig_0.len(), sig_a.len());
        assert!(lrs.verify(&pks, b"r64-scope", b"m0", &sig_0));
        assert!(lrs.verify(&pks, b"r64-scope", b"m63", &sig_63));
        assert!(!lrs.link(&sig_0, &sig_63));

        // 2. InkPool-Blind-Sign-Toy (KeyGen -> Blind -> SignerSign -> Unblind -> Verify + Malicious Signer)
        let bs = InkPoolBlindSign::new(INKPOOL_BLIND_TOY);
        let (bpk, mut bsk) = bs.keygen_with_seed(b"blind-toy-kg");
        let (req, ust) = bs.user_blind_with_rand(&bpk, b"anon-cred-1", b"u-r1").unwrap();
        let resp = bs.signer_sign(&mut bsk, &req).unwrap();
        let mut bad_resp = resp.clone();
        bad_resp[40] ^= 1;
        assert!(bs.user_unblind_with_rand(&ust, &bad_resp, b"u-unb1").is_none());
        let bsig = bs.user_unblind_with_rand(&ust, &resp, b"u-unb1").unwrap();
        assert!(bs.verify(&bpk, b"anon-cred-1", &bsig));
        assert!(!bs.verify(&bpk, b"anon-cred-2", &bsig));
    }

    #[test]
    fn test_lrs_zero_pk_admission_rejected_op7() {
        // 1. 128-bit production profile (`53 B` zero key `0^53`) rejection across tensor/sign/verify
        let lrs128 = InkPoolLrs::new(INKPOOL_LRS_128);
        let (pk0, sk0) = lrs128.keygen_with_seed(b"op7-128-u0");
        let (pk1, _sk1) = lrs128.keygen_with_seed(b"op7-128-u1");
        assert!(pk0.iter().any(|&b| b != 0) && pk1.iter().any(|&b| b != 0));

        let zero_pk53 = vec![0u8; 53];
        assert!(lrs128.prepare_ring_tensor(&[zero_pk53.clone(), pk1.clone()]).is_none());
        assert!(lrs128.prepare_ring_tensor(&[pk0.clone(), zero_pk53.clone()]).is_none());
        let mut flat_bad = Vec::with_capacity(106);
        flat_bad.extend_from_slice(&pk0);
        flat_bad.extend_from_slice(&zero_pk53);
        assert!(lrs128.prepare_ring_tensor_from_flat(&flat_bad, 2).is_none());
        assert!(lrs128.prepare_ring_tensor(&[pk0.clone(), pk1.clone()]).is_some());

        let dummy_sig = vec![0u8; INKPOOL_LRS_128.sig_bytes()];
        assert!(!lrs128.verify(&[zero_pk53.clone(), pk1], b"scope", b"msg", &dummy_sig));
        let sign_zero_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = lrs128.sign_with_rand(&sk0, 0, &[pk0.clone(), zero_pk53.clone()], b"scope", b"msg", b"r");
        }));
        assert!(sign_zero_res.is_err(), "128-bit LRS sign must reject ring containing 0^53");

        // 2. Toy profile (`13 B` zero key) rejection + non-zero ring parity preserved
        let lrs_toy = InkPoolLrs::new(INKPOOL_LRS_TOY);
        let (tpk0, tsk0) = lrs_toy.keygen_with_seed(b"op7-toy-u0");
        let (tpk1, _tsk1) = lrs_toy.keygen_with_seed(b"op7-toy-u1");
        let zero_pk13 = vec![0u8; 13];
        assert!(lrs_toy.prepare_ring_tensor(&[zero_pk13.clone(), tpk1.clone()]).is_none());
        let sig_ok = lrs_toy.sign_with_rand(&tsk0, 0, &[tpk0.clone(), tpk1.clone()], b"op7", b"ok", b"r0");
        assert!(lrs_toy.verify(&[tpk0.clone(), tpk1.clone()], b"op7", b"ok", &sig_ok));
        assert!(!lrs_toy.verify(&[tpk0, zero_pk13], b"op7", b"ok", &sig_ok));
    }
}
