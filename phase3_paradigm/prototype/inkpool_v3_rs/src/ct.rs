//! Constant-time branchless primitives with `std::hint::black_box` optimization barriers
//! preventing LLVM from lowering secret-dependent masks into conditional jumps or
//! secret-indexed memory lookups.
//! Upgraded for `inkpool_v3_rs` (Phase 3) with `u128` masks and oblivious slice operations.

use std::hint::black_box;

/// Optimization barrier preventing compiler range/branch recovery on a 128-bit mask.
#[inline(always)]
pub fn ct_barrier_u128(mask: u128) -> u128 {
    black_box(mask)
}

/// Optimization barrier preventing compiler range/branch recovery on a 64-bit mask.
#[inline(always)]
pub fn ct_barrier_u64(mask: u64) -> u64 {
    black_box(mask)
}

/// Optimization barrier preventing compiler range/branch recovery on a 32-bit mask.
#[inline(always)]
pub fn ct_barrier_u32(mask: u32) -> u32 {
    black_box(mask)
}

/// Optimization barrier on an 8-bit mask.
#[inline(always)]
pub fn ct_barrier_u8(mask: u8) -> u8 {
    black_box(mask)
}

/// Returns `0xFF` if `a == b`, else `0x00` in constant time.
#[inline(always)]
pub fn ct_eq_u8(a: u8, b: u8) -> u8 {
    let diff = (a ^ b) as u32;
    let nz = (diff | diff.wrapping_neg()) >> 31;
    ct_barrier_u8(0u8.wrapping_sub((1 ^ nz) as u8))
}

/// Returns `0xFF` if `a <= b`, else `0x00` in constant time.
#[inline(always)]
pub fn ct_le_u8(a: u8, b: u8) -> u8 {
    let borrow = ((b as u32).wrapping_sub(a as u32) >> 31) as u8;
    ct_barrier_u8(0u8.wrapping_sub(1 ^ borrow))
}

/// Branchless 8-bit selection: returns `if_true` when `mask == 0xFF`, `if_false` when `0x00`.
#[inline(always)]
pub fn ct_select_u8(mask: u8, if_true: u8, if_false: u8) -> u8 {
    let m = ct_barrier_u8(mask);
    if_false ^ (m & (if_true ^ if_false))
}

/// Returns `0xFFFF_FFFF` if `a < b`, else `0x0000_0000` in constant time.
#[inline(always)]
pub fn ct_lt_u32(a: u32, b: u32) -> u32 {
    let borrow = ((a as u64).wrapping_sub(b as u64) >> 63) as u32;
    ct_barrier_u32(0u32.wrapping_sub(borrow))
}

/// Returns `0xFFFF_FFFF` if `a >= b`, else `0x0000_0000` in constant time.
#[inline(always)]
pub fn ct_ge_u32(a: u32, b: u32) -> u32 {
    !ct_lt_u32(a, b)
}

/// Returns `0xFFFF_FFFF` if `a == b`, else `0x0000_0000` in constant time.
#[inline(always)]
pub fn ct_eq_u32(a: u32, b: u32) -> u32 {
    let diff = (a ^ b) as u64;
    let is_nonzero = ((diff | diff.wrapping_neg()) >> 63) as u32;
    ct_barrier_u32(0u32.wrapping_sub(1 ^ is_nonzero))
}

/// Returns `0xFFFF_FFFF_FFFF_FFFF` if `a == b`, else `0` in constant time.
#[inline(always)]
pub fn ct_eq_u64(a: u64, b: u64) -> u64 {
    let diff = a ^ b;
    let is_nonzero = (diff | diff.wrapping_neg()) >> 63;
    ct_barrier_u64(0u64.wrapping_sub(1 ^ is_nonzero))
}

/// Returns `u128::MAX` if `a == b`, else `0` in constant time.
#[inline(always)]
pub fn ct_eq_u128(a: u128, b: u128) -> u128 {
    let diff = a ^ b;
    let fold = (diff as u64) | ((diff >> 64) as u64);
    let m64 = ct_eq_u64(fold, 0);
    ct_barrier_u128((m64 as u128) | ((m64 as u128) << 64))
}

/// Returns `u128::MAX` if `a != 0`, else `0` in constant time.
#[inline(always)]
pub fn ct_nz_u128(a: u128) -> u128 {
    !ct_eq_u128(a, 0)
}

/// Convert a single bit `b in {0, 1}` into a full `u128` mask (`0` or `u128::MAX`).
#[inline(always)]
pub fn ct_bit_to_mask_u128(bit: u64) -> u128 {
    let m64 = ct_bit_to_mask_u64(bit);
    ct_barrier_u128((m64 as u128) | ((m64 as u128) << 64))
}

/// Convert a single bit `b in {0, 1}` into a full `u64` mask (`0` or `0xFFFF_FFFF_FFFF_FFFF`).
#[inline(always)]
pub fn ct_bit_to_mask_u64(bit: u64) -> u64 {
    ct_barrier_u64(0u64.wrapping_sub(bit & 1))
}

/// Convert a single bit `b in {0, 1}` into a full `u8` mask (`0` or `0xFF`).
#[inline(always)]
pub fn ct_bit_to_mask_u8(bit: u8) -> u8 {
    ct_barrier_u8(0u8.wrapping_sub(bit & 1))
}

/// Branchless 32-bit selection: returns `if_true` when `mask == 0xFFFF_FFFF`, `if_false` when `0`.
#[inline(always)]
pub fn ct_select_u32(mask: u32, if_true: u32, if_false: u32) -> u32 {
    let m = ct_barrier_u32(mask);
    if_false ^ (m & (if_true ^ if_false))
}

/// Branchless 64-bit selection: returns `if_true` when `mask == 0xFFFF_FFFF_FFFF_FFFF`, else `if_false`.
#[inline(always)]
pub fn ct_select_u64(mask: u64, if_true: u64, if_false: u64) -> u64 {
    let m = ct_barrier_u64(mask);
    if_false ^ (m & (if_true ^ if_false))
}

/// Branchless 128-bit selection: returns `if_true` when `mask == u128::MAX`, else `if_false`.
#[inline(always)]
pub fn ct_select_u128(mask: u128, if_true: u128, if_false: u128) -> u128 {
    let m = ct_barrier_u128(mask);
    if_false ^ (m & (if_true ^ if_false))
}

/// Constant-time slice equality: returns `0xFF` if `a == b`, else `0x00`.
#[inline(never)]
pub fn ct_eq_u8_slice(a: &[u8], b: &[u8]) -> u8 {
    if a.len() != b.len() {
        return 0;
    }
    let mut acc = 0u32;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc |= (x ^ y) as u32;
    }
    let acc = ct_barrier_u32(acc);
    let eq_bit = acc.wrapping_sub(1) >> 31;
    ct_barrier_u8(0u8.wrapping_sub(eq_bit as u8))
}

/// Branchless constant-time byte slice MUX:
/// Writes `if_true` to `out` when `mask == 0xFF`, `if_false` when `mask == 0x00`.
#[inline(never)]
pub fn ct_select_bytes(mask: u8, if_true: &[u8], if_false: &[u8], out: &mut [u8]) {
    assert_eq!(if_true.len(), out.len());
    assert_eq!(if_false.len(), out.len());
    let m = ct_barrier_u8(mask);
    for i in 0..out.len() {
        out[i] = if_false[i] ^ (m & (if_true[i] ^ if_false[i]));
    }
}

/// Robert Floyd's constant-time fixed-weight distinct subset sampler:
/// Deterministically samples `weight` strictly distinct uniform indices in `0..n_total`
/// in EXACTLY `weight` fixed iterations with zero branches and zero rejection loops.
pub fn ct_sample_fixed_weight_indices(
    xof: &mut crate::shake256::Shake256,
    n_total: usize,
    weight: usize,
    out: &mut [u32],
) {
    assert_eq!(out.len(), weight);
    assert!(weight <= n_total);
    let start = n_total - weight;
    for k in 0..weight {
        let i = start + k;
        let rnd = xof.next_u64() as u128;
        let r_pos = ((rnd * ((i + 1) as u128)) >> 64) as u32;
        let mut collided = 0u32;
        for j in 0..k {
            collided |= ct_eq_u32(r_pos, out[j]);
        }
        out[k] = ct_select_u32(collided, i as u32, r_pos);
    }
}

/// Data-oblivious scatter of sparse index positions into an `n_bits`-wide bitset (`&mut [u64]`).
pub fn ct_scatter_bits_u64(positions: &[u32], out_words: &mut [u64]) {
    let n_words = out_words.len() as u32;
    for &pos in positions {
        let pos = ct_barrier_u32(pos);
        let target_w = ct_barrier_u32(pos >> 6);
        let bit_val = ct_barrier_u64(1u64 << (pos & 63));
        for w in 0..n_words {
            let diff = (w ^ target_w) as u64;
            let is_nz = (diff | diff.wrapping_neg()) >> 63;
            let eq = 0u64.wrapping_sub(1 ^ is_nz);
            out_words[w as usize] |= eq & bit_val;
        }
    }
    black_box(out_words);
}

/// Constant-time F_2 dot product (parity of `popcount(a & b)`) over equal-length `u64` bitsets.
#[inline]
pub fn ct_bitset_dot_parity(a: &[u64], b: &[u64]) -> u8 {
    debug_assert_eq!(a.len(), b.len());
    let mut parity = 0u32;
    for (&x, &y) in a.iter().zip(b.iter()) {
        parity ^= (x & y).count_ones();
    }
    (ct_barrier_u32(parity) & 1) as u8
}

/// Constant-time masked XOR accumulation: `dst[w] ^= mask & src[w]`.
#[inline]
pub fn ct_xor_masked_u64(dst: &mut [u64], src: &[u64], mask: u64) {
    debug_assert_eq!(dst.len(), src.len());
    let m = ct_barrier_u64(mask);
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d ^= m & s;
    }
}

/// Constant-time masked XOR accumulation on `u128` slices: `dst[w] ^= mask & src[w]`.
#[inline]
pub fn ct_xor_masked_u128(dst: &mut [u128], src: &[u128], mask: u128) {
    debug_assert_eq!(dst.len(), src.len());
    let m = ct_barrier_u128(mask);
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d ^= m & s;
    }
}

/// Constant-time lookup of a fixed-size byte array `[u8; L]` at `secret_idx` from `table`.
#[inline]
pub fn ct_lookup_array_oblivious<const L: usize>(table: &[[u8; L]], secret_idx: u32) -> [u8; L] {
    let target = ct_barrier_u32(secret_idx);
    let mut out = [0u8; L];
    for (idx, item) in table.iter().enumerate() {
        let eq = (ct_eq_u32(idx as u32, target) & 0xFF) as u8;
        let m = ct_barrier_u8(eq);
        for b in 0..L {
            out[b] |= m & item[b];
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ct_u128_and_u8_primitives() {
        assert_eq!(ct_eq_u128(0, 0), u128::MAX);
        assert_eq!(ct_eq_u128(1 << 99, 0), 0);
        assert_eq!(ct_nz_u128(1 << 127), u128::MAX);
        assert_eq!(ct_nz_u128(0), 0);
        assert_eq!(ct_select_u128(u128::MAX, 0xDEAD, 0xBEEF), 0xDEAD);
        assert_eq!(ct_select_u128(0, 0xDEAD, 0xBEEF), 0xBEEF);
        assert_eq!(ct_eq_u8_slice(b"inkpool_v3", b"inkpool_v3"), 0xFF);
        assert_eq!(ct_eq_u8_slice(b"inkpool_v3", b"inkpool_v2"), 0x00);
    }
}
