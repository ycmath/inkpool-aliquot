//! Constant-time branchless primitives with `std::hint::black_box` optimization barriers
//! preventing LLVM from lowering secret-dependent masks into conditional jumps or
//! secret-indexed memory lookups.

use std::hint::black_box;

#[inline(always)]
pub fn ct_barrier_u128(mask: u128) -> u128 {
    black_box(mask)
}

#[inline(always)]
pub fn ct_barrier_u64(mask: u64) -> u64 {
    black_box(mask)
}

#[inline(always)]
pub fn ct_barrier_u32(mask: u32) -> u32 {
    black_box(mask)
}

#[inline(always)]
pub fn ct_barrier_u8(mask: u8) -> u8 {
    black_box(mask)
}

#[inline(always)]
pub fn ct_eq_u8(a: u8, b: u8) -> u8 {
    let diff = (a ^ b) as u32;
    let nz = (diff | diff.wrapping_neg()) >> 31;
    ct_barrier_u8(0u8.wrapping_sub((1 ^ nz) as u8))
}

#[inline(always)]
pub fn ct_le_u8(a: u8, b: u8) -> u8 {
    let borrow = ((b as u32).wrapping_sub(a as u32) >> 31) as u8;
    ct_barrier_u8(0u8.wrapping_sub(1 ^ borrow))
}

#[inline(always)]
pub fn ct_select_u8(mask: u8, if_true: u8, if_false: u8) -> u8 {
    let m = ct_barrier_u8(mask);
    if_false ^ (m & (if_true ^ if_false))
}

#[inline(always)]
pub fn ct_lt_u32(a: u32, b: u32) -> u32 {
    let borrow = ((a as u64).wrapping_sub(b as u64) >> 63) as u32;
    ct_barrier_u32(0u32.wrapping_sub(borrow))
}

#[inline(always)]
pub fn ct_le_u32(a: u32, b: u32) -> u32 {
    !ct_lt_u32(b, a)
}

/// Returns `u64::MAX` if `a <= b`, else `0` in constant time.
#[inline(always)]
pub fn ct_le_u32_to_u64(a: u32, b: u32) -> u64 {
    let borrow = (b as u64).wrapping_sub(a as u64) >> 63;
    ct_barrier_u64(0u64.wrapping_sub(1 ^ borrow))
}

#[inline(always)]
pub fn ct_ge_u32(a: u32, b: u32) -> u32 {
    !ct_lt_u32(a, b)
}

#[inline(always)]
pub fn ct_eq_u32(a: u32, b: u32) -> u32 {
    let diff = (a ^ b) as u64;
    let is_nonzero = ((diff | diff.wrapping_neg()) >> 63) as u32;
    ct_barrier_u32(0u32.wrapping_sub(1 ^ is_nonzero))
}

#[inline(always)]
pub fn ct_eq_u64(a: u64, b: u64) -> u64 {
    let diff = a ^ b;
    let is_nonzero = (diff | diff.wrapping_neg()) >> 63;
    ct_barrier_u64(0u64.wrapping_sub(1 ^ is_nonzero))
}

#[inline(always)]
pub fn ct_eq_u128(a: u128, b: u128) -> u128 {
    let diff = a ^ b;
    let fold = (diff as u64) | ((diff >> 64) as u64);
    let m64 = ct_eq_u64(fold, 0);
    ct_barrier_u128((m64 as u128) | ((m64 as u128) << 64))
}

#[inline(always)]
pub fn ct_nz_u128(a: u128) -> u128 {
    !ct_eq_u128(a, 0)
}

#[inline(always)]
pub fn ct_bit_to_mask_u128(bit: u64) -> u128 {
    let m64 = ct_bit_to_mask_u64(bit);
    ct_barrier_u128((m64 as u128) | ((m64 as u128) << 64))
}

#[inline(always)]
pub fn ct_bit_to_mask_u64(bit: u64) -> u64 {
    ct_barrier_u64(0u64.wrapping_sub(bit & 1))
}

#[inline(always)]
pub fn ct_bit_to_mask_u8(bit: u8) -> u8 {
    ct_barrier_u8(0u8.wrapping_sub(bit & 1))
}

#[inline(always)]
pub fn ct_select_u32(mask: u32, if_true: u32, if_false: u32) -> u32 {
    let m = ct_barrier_u32(mask);
    if_false ^ (m & (if_true ^ if_false))
}

#[inline(always)]
pub fn ct_select_u64(mask: u64, if_true: u64, if_false: u64) -> u64 {
    let m = ct_barrier_u64(mask);
    if_false ^ (m & (if_true ^ if_false))
}

#[inline(always)]
pub fn ct_select_u128(mask: u128, if_true: u128, if_false: u128) -> u128 {
    let m = ct_barrier_u128(mask);
    if_false ^ (m & (if_true ^ if_false))
}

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

#[inline(never)]
pub fn ct_select_bytes(mask: u8, if_true: &[u8], if_false: &[u8], out: &mut [u8]) {
    assert_eq!(if_true.len(), out.len());
    assert_eq!(if_false.len(), out.len());
    let m = ct_barrier_u8(mask);
    for i in 0..out.len() {
        out[i] = if_false[i] ^ (m & (if_true[i] ^ if_false[i]));
    }
}

/// Robert Floyd's constant-time fixed-weight distinct subset sampler (`0` branches, `0` rejections).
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
        for &prev in &out[..k] {
            collided |= ct_eq_u32(r_pos, prev);
        }
        out[k] = ct_select_u32(collided, i as u32, r_pos);
    }
}

/// Data-oblivious scatter of sparse ternary values `+-1` into an `n`-element `i16` vector
/// (used by `Aliquot-LWR` constant-time secret/ephemeral sampling).
pub fn ct_scatter_ternary_i16(positions: &[u32], sign_words: &[u64], out: &mut [i16]) {
    let n_len = out.len() as u32;
    for (k, &pos) in positions.iter().enumerate() {
        let pos = ct_barrier_u32(pos);
        let sbit = ((sign_words[k >> 6] >> (k & 63)) & 1) as i16;
        let val = ct_barrier_u32((1i16 - 2 * sbit) as u16 as u32) as u16 as i16;
        for idx in 0..n_len {
            let diff = (idx ^ pos) as u64;
            let is_nz = (diff | diff.wrapping_neg()) >> 63;
            let eq = (0u16.wrapping_sub((1 ^ is_nz) as u16)) as i16;
            out[idx as usize] = out[idx as usize].wrapping_add(val & eq);
        }
    }
    black_box(out);
}

#[inline]
pub fn ct_bitset_dot_parity(a: &[u64], b: &[u64]) -> u8 {
    debug_assert_eq!(a.len(), b.len());
    let mut parity = 0u32;
    for (&x, &y) in a.iter().zip(b.iter()) {
        parity ^= (x & y).count_ones();
    }
    (ct_barrier_u32(parity) & 1) as u8
}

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
