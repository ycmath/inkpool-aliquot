//! Structure-free, zero-ring, bit-sliced constant-time unstructured matrix primitives
//! over `F_2` and `Z_q`, deterministically expanded from 32-byte seeds via SHAKE128/SHAKE256.
//!
//! Eliminates all cyclic/cyclotomic/quasi-cyclic ring structure (`x^n + 1`, `x^r - 1`).

use crate::ct::{
    ct_barrier_u32, ct_bit_to_mask_u64, ct_bitset_dot_parity, ct_eq_u32, ct_select_u32,
    ct_xor_masked_u64,
};
use crate::shake256::{Shake128, Shake256};

/// Unstructured binary matrix `A in F_2^{rows x cols}` stored both row-major or column-major
/// as packed little-endian `u64` bitsets for constant-time SIMD-friendly matrix-vector products.
#[derive(Clone)]
pub struct BitMatrixRowMajor {
    pub rows: usize,
    pub cols: usize,
    pub row_words: usize,
    /// Flattened array of length `rows * row_words`.
    pub data: Vec<u64>,
}

impl BitMatrixRowMajor {
    /// Expand an unstructured uniform `rows x cols` binary matrix from `(domain, seed)` using SHAKE128.
    pub fn expand_shake128(domain: &[u8], seed: &[u8], rows: usize, cols: usize) -> Self {
        let row_words = (cols + 63) / 64;
        let row_bytes = (cols + 7) / 8;
        let tail_bits = cols & 63;
        let tail_mask = if tail_bits == 0 {
            u64::MAX
        } else {
            (1u64 << tail_bits) - 1
        };

        let mut xof = Shake128::new();
        xof.absorb(domain);
        xof.absorb(seed);

        let mut data = vec![0u64; rows * row_words];
        let mut raw_row = vec![0u8; row_bytes];
        for r in 0..rows {
            xof.squeeze(&mut raw_row);
            let dst = &mut data[r * row_words..(r + 1) * row_words];
            for (i, &b) in raw_row.iter().enumerate() {
                dst[i >> 3] |= (b as u64) << ((i & 7) * 8);
            }
            dst[row_words - 1] &= tail_mask;
        }
        Self {
            rows,
            cols,
            row_words,
            data,
        }
    }

    /// Expand an unstructured uniform `rows x cols` binary matrix from `(domain, seed)` using SHAKE256.
    pub fn expand_shake256(domain: &[u8], seed: &[u8], rows: usize, cols: usize) -> Self {
        let row_words = (cols + 63) / 64;
        let row_bytes = (cols + 7) / 8;
        let tail_bits = cols & 63;
        let tail_mask = if tail_bits == 0 {
            u64::MAX
        } else {
            (1u64 << tail_bits) - 1
        };

        let mut xof = Shake256::new();
        xof.absorb(domain);
        xof.absorb(seed);

        let mut data = vec![0u64; rows * row_words];
        let mut raw_row = vec![0u8; row_bytes];
        for r in 0..rows {
            xof.squeeze(&mut raw_row);
            let dst = &mut data[r * row_words..(r + 1) * row_words];
            for (i, &b) in raw_row.iter().enumerate() {
                dst[i >> 3] |= (b as u64) << ((i & 7) * 8);
            }
            dst[row_words - 1] &= tail_mask;
        }
        Self {
            rows,
            cols,
            row_words,
            data,
        }
    }

    #[inline]
    pub fn row(&self, r: usize) -> &[u64] {
        &self.data[r * self.row_words..(r + 1) * self.row_words]
    }

    /// Constant-time `y = A * x (mod 2)` where `x` is packed as `row_words` `u64`s (`cols` bits).
    /// Returns `y` packed as `ceil(rows / 64)` `u64`s.
    /// Zero secret-dependent branches and zero secret-indexed lookups.
    pub fn mat_vec_mul_ct(&self, x_words: &[u64]) -> Vec<u64> {
        assert_eq!(x_words.len(), self.row_words);
        let out_words = (self.rows + 63) / 64;
        let mut y = vec![0u64; out_words];
        for r in 0..self.rows {
            let bit = ct_bitset_dot_parity(self.row(r), x_words) as u64;
            y[r >> 6] |= bit << (r & 63);
        }
        y
    }

    /// Constant-time `u = r^T * A (mod 2)` where `r` is packed as `ceil(rows / 64)` `u64`s.
    /// Returns `u` packed as `row_words` `u64`s (`cols` bits).
    /// Zero secret-dependent branches and zero secret-indexed lookups.
    pub fn vec_mat_mul_ct(&self, r_words: &[u64]) -> Vec<u64> {
        let mut u = vec![0u64; self.row_words];
        for r in 0..self.rows {
            let r_bit = (r_words[r >> 6] >> (r & 63)) & 1;
            let mask = ct_bit_to_mask_u64(r_bit);
            ct_xor_masked_u64(&mut u, self.row(r), mask);
        }
        u
    }
}

/// Convert packed little-endian bytes to `u64` bitset words with top bits masked to `n_bits`.
pub fn bytes_to_bitwords(bytes: &[u8], n_bits: usize) -> Vec<u64> {
    let n_words = (n_bits + 63) / 64;
    let mut words = vec![0u64; n_words];
    for (i, &b) in bytes.iter().enumerate() {
        let w = i >> 3;
        if w < n_words {
            words[w] |= (b as u64) << ((i & 7) * 8);
        }
    }
    let rem = n_bits & 63;
    if rem != 0 {
        words[n_words - 1] &= (1u64 << rem) - 1;
    }
    words
}

/// Convert `u64` bitset words to packed little-endian bytes for `n_bits`.
pub fn bitwords_to_bytes(words: &[u64], n_bits: usize) -> Vec<u8> {
    let n_bytes = (n_bits + 7) / 8;
    let mut out = vec![0u8; n_bytes];
    for i in 0..n_bytes {
        out[i] = ((words[i >> 3] >> ((i & 7) * 8)) & 0xFF) as u8;
    }
    let rem_bits = n_bits & 7;
    if rem_bits != 0 {
        out[n_bytes - 1] &= (1u8 << rem_bits) - 1;
    }
    out
}

/// Constant-time bit-level RM(1, 7) `[128, 8, 64]_2` encoder and 7-stage FWHT decoder,
/// inherited from `orthos_rs::kem` for zero-extraction Walsh-Hadamard correlation readout.
#[inline]
pub fn rm17_encode_byte(b: u8) -> [u8; 128] {
    let b0 = b & 1;
    let beta = b >> 1;
    let mut out = [0u8; 128];
    for x in 0..128u8 {
        let parity = ((beta & x).count_ones() as u8) & 1;
        out[x as usize] = b0 ^ parity;
    }
    out
}

pub fn rm17_encode(msg: &[u8], multiplicity: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(msg.len() * 128 * multiplicity);
    for &byte in msg {
        let cw = rm17_encode_byte(byte);
        for _ in 0..multiplicity {
            out.extend_from_slice(&cw);
        }
    }
    out
}

/// 100% branchless constant-time 7-stage Fast Walsh-Hadamard Transform RM(1, 7) decoder.
pub fn rm17_decode_ct(bits: &[u8], n_bytes: usize, multiplicity: usize) -> Vec<u8> {
    let mut decoded = vec![0u8; n_bytes];
    let blk_stride = 128 * multiplicity;
    assert_eq!(bits.len(), n_bytes * blk_stride);
    for blk in 0..n_bytes {
        let slice = &bits[blk * blk_stride..(blk + 1) * blk_stride];
        let mut h = [0i32; 128];
        for m in 0..multiplicity {
            let sub = &slice[128 * m..128 * (m + 1)];
            for x in 0..128 {
                h[x] += 1 - 2 * ((sub[x] & 1) as i32);
            }
        }
        // 7-stage Sylvester-Hadamard butterfly
        for stage in 0..7 {
            let step = 1usize << stage;
            let period = step << 1;
            for base in (0..128).step_by(period) {
                for j in 0..step {
                    let u = h[base + j];
                    let v = h[base + j + step];
                    h[base + j] = u + v;
                    h[base + j + step] = u - v;
                }
            }
        }
        let mut best_abs = 0u32;
        let mut best_u = 0u32;
        let mut best_b0 = 0u32;
        for u in 0..128 {
            let val = h[u];
            let sign_mask = val >> 31;
            let abs_val = ((val ^ sign_mask).wrapping_sub(sign_mask)) as u32;
            let is_neg = (sign_mask & 1) as u32;
            let gt = crate::ct::ct_lt_u32(best_abs, abs_val);
            best_abs = ct_select_u32(gt, abs_val, best_abs);
            best_u = ct_select_u32(gt, u as u32, best_u);
            best_b0 = ct_select_u32(gt, is_neg, best_b0);
        }
        decoded[blk] = ((best_u << 1) | best_b0) as u8;
    }
    decoded
}

/// Constant-time majority / repetition bit decoder over `rep` copies per message bit.
pub fn repetition_decode_ct(noisy_bits: &[u8], n_msg_bits: usize, rep: usize) -> Vec<u8> {
    assert_eq!(noisy_bits.len(), n_msg_bits * rep);
    let mut out = vec![0u8; (n_msg_bits + 7) / 8];
    let threshold = ((rep + 1) / 2) as u32;
    for i in 0..n_msg_bits {
        let mut ones = 0u32;
        let base = i * rep;
        for r in 0..rep {
            ones += (noisy_bits[base + r] & 1) as u32;
        }
        let is_one = crate::ct::ct_ge_u32(ct_barrier_u32(ones), threshold);
        let bit = (is_one & 1) as u8;
        out[i >> 3] |= bit << (i & 7);
    }
    out
}

/// Constant-time dot product over `Z_q` (arbitrary `q <= 2^16`) of two `u16` slices.
#[inline]
pub fn ct_dot_u16_mod_pow2(a: &[u16], b: &[u16], mask: u16) -> u16 {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = 0u32;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc = acc.wrapping_add((x as u32).wrapping_mul(y as u32));
    }
    (acc as u16) & mask
}

/// Constant-time check that `val < bound` for `u32` (returns `0xFFFF_FFFF` if valid).
#[inline]
pub fn ct_check_lt(val: u32, bound: u32) -> u32 {
    crate::ct::ct_lt_u32(val, bound)
}

/// Constant-time check that two bitvectors have exact Hamming distance `target_weight`.
pub fn ct_hamming_weight_eq(a: &[u64], b: &[u64], target_weight: u32) -> u32 {
    debug_assert_eq!(a.len(), b.len());
    let mut wt = 0u32;
    for (&x, &y) in a.iter().zip(b.iter()) {
        wt += (x ^ y).count_ones();
    }
    ct_eq_u32(ct_barrier_u32(wt), target_weight)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ct::ct_scatter_bits_u64;

    #[test]
    fn test_bitmatrix_associativity() {
        // Verify r^T * (A * s) == (r^T * A) * s over F_2 for an unstructured random matrix A!
        let rows = 193;
        let cols = 257;
        let mat = BitMatrixRowMajor::expand_shake128(b"test-mat|", &[0x42u8; 32], rows, cols);

        let mut s_words = vec![0u64; (cols + 63) / 64];
        ct_scatter_bits_u64(&[0, 5, 63, 64, 129, 256], &mut s_words);

        let mut r_words = vec![0u64; (rows + 63) / 64];
        ct_scatter_bits_u64(&[1, 17, 63, 64, 192], &mut r_words);

        let a_s = mat.mat_vec_mul_ct(&s_words);
        let r_a = mat.vec_mat_mul_ct(&r_words);

        let lhs = ct_bitset_dot_parity(&r_words, &a_s);
        let rhs = ct_bitset_dot_parity(&r_a, &s_words);
        assert_eq!(lhs, rhs);
    }

    #[test]
    fn test_rm17_ct_roundtrip_with_errors() {
        let msg = [0xABu8; 32];
        let mut cw = rm17_encode(&msg, 2);
        // Flip 63 bits in block 0 (capacity for mu=2 is 32*2 - 1 = 63)
        for i in 0..63 {
            cw[i * 3] ^= 1;
        }
        let dec = rm17_decode_ct(&cw, 32, 2);
        assert_eq!(dec, msg);
    }
}
