//! Constant-time branchless primitives with `std::hint::black_box` optimization barriers
//! preventing LLVM from lowering secret-dependent masks into conditional jumps or
//! secret-indexed memory lookups.
//! Upgraded for `inkpool_v2_rs` (Phase 2) with oblivious slice/array operations.

use std::hint::black_box;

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

/// Branchless signed 32-bit selection.
#[inline(always)]
pub fn ct_select_i32(mask: u32, if_true: i32, if_false: i32) -> i32 {
    ct_select_u32(mask, if_true as u32, if_false as u32) as i32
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

/// 4-way parallel Robert Floyd constant-time fixed-weight distinct subset sampler
/// driven by `Shake256x4` (`keccak4x`), producing bit-identical indices to 4 independent
/// `ct_sample_fixed_weight_indices` calls!
pub fn ct_sample_fixed_weight_indices_4x(
    xof4: &mut crate::keccak4x::Shake256x4,
    n_total: usize,
    weight: usize,
    outs: [&mut [u32]; 4],
) {
    for lane in 0..4 {
        assert_eq!(outs[lane].len(), weight);
    }
    assert!(weight <= n_total);
    let start = n_total - weight;
    for k in 0..weight {
        let i = start + k;
        let bound = (i + 1) as u128;
        let rnds = xof4.next_u64_x4();
        for lane in 0..4 {
            let r_pos = (((rnds[lane] as u128) * bound) >> 64) as u32;
            let mut collided = 0u32;
            for j in 0..k {
                collided |= ct_eq_u32(r_pos, outs[lane][j]);
            }
            outs[lane][k] = ct_select_u32(collided, i as u32, r_pos);
        }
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

/// Data-oblivious scatter of sparse positions into an `n_bits`-wide packed byte slice (`&mut [u8]`).
pub fn ct_scatter_bits_bytes(positions: &[u32], out_bytes: &mut [u8]) {
    let n_bytes = out_bytes.len() as u32;
    for &pos in positions {
        let pos = ct_barrier_u32(pos);
        let target_b = ct_barrier_u32(pos >> 3);
        let bit_val = ct_barrier_u8(1u8 << (pos & 7));
        for b in 0..n_bytes {
            let diff = (b ^ target_b) as u64;
            let is_nz = ((diff | diff.wrapping_neg()) >> 63) as u8;
            let eq = 0u8.wrapping_sub(1 ^ is_nz);
            out_bytes[b as usize] |= eq & bit_val;
        }
    }
    black_box(out_bytes);
}

/// Data-oblivious scatter of a single 1-hot bit at `secret_idx` inside a small regular block `&mut [u8]`.
/// Ideal for Regular-SD (`w` blocks of width `B = n / w` bits or bytes): `O(B)` instead of `O(n)`!
#[inline]
pub fn ct_set_single_bit_bytes(secret_bit_idx: u32, out_bytes: &mut [u8]) {
    let idx = ct_barrier_u32(secret_bit_idx);
    let target_b = ct_barrier_u32(idx >> 3);
    let bit_val = ct_barrier_u8(1u8 << (idx & 7));
    for b in 0..(out_bytes.len() as u32) {
        let diff = (b ^ target_b) as u64;
        let is_nz = ((diff | diff.wrapping_neg()) >> 63) as u8;
        let eq = 0u8.wrapping_sub(1 ^ is_nz);
        out_bytes[b as usize] |= eq & bit_val;
    }
    black_box(out_bytes);
}

/// Data-oblivious scatter of sparse `{-1, +1}` signed positions into an `&mut [i16]` array.
pub fn ct_scatter_ternary_i16(positions: &[u32], sign_bits: &[u64], out: &mut [i16]) {
    let dim = out.len() as u32;
    for (k, &pos) in positions.iter().enumerate() {
        let target = ct_barrier_u32(pos);
        let sbit = ((sign_bits[k >> 6] >> (k & 63)) & 1) as i16;
        let signed_unit = black_box(1i16 - 2i16 * sbit);
        for idx in 0..dim {
            let diff = (idx ^ target) as u64;
            let is_nz = ((diff | diff.wrapping_neg()) >> 63) as i16;
            let eq = 0i16.wrapping_sub(1 ^ is_nz);
            out[idx as usize] = out[idx as usize].wrapping_add(eq & signed_unit);
        }
    }
    black_box(out);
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

/// Constant-time lookup of bit `secret_idx` inside `words` (scans all words).
#[inline]
pub fn ct_get_bit_oblivious(words: &[u64], secret_idx: u32) -> u8 {
    let idx = ct_barrier_u32(secret_idx);
    let target_w = idx >> 6;
    let bit_pos = idx & 63;
    let mut chosen_word = 0u64;
    for (w, &val) in words.iter().enumerate() {
        let eq = ((ct_eq_u32(w as u32, target_w) as i32) as i64) as u64;
        chosen_word |= eq & val;
    }
    ((chosen_word >> bit_pos) & 1) as u8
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
    use crate::keccak4x::Shake256x4;
    use crate::shake256::Shake256;

    #[test]
    fn test_ct_primitives_and_4x_floyd_parity() {
        assert_eq!(ct_lt_u32(0, 1), 0xFFFF_FFFF);
        assert_eq!(ct_lt_u32(1, 1), 0);
        assert_eq!(ct_eq_u8(0x5A, 0x5A), 0xFF);
        assert_eq!(ct_eq_u8(0x5A, 0x5B), 0x00);

        let seed = [0x3Cu8; 32];
        let mut ref_pos = [[0u32; 28]; 4];
        for lane in 0..4u16 {
            let mut xof = Shake256::new();
            xof.absorb(b"floyd4x|");
            xof.absorb(&seed);
            xof.absorb(&lane.to_le_bytes());
            ct_sample_fixed_weight_indices(&mut xof, 512, 28, &mut ref_pos[lane as usize]);
        }

        let mut xof4 = Shake256x4::new();
        xof4.absorb_common(b"floyd4x|");
        xof4.absorb_common(&seed);
        let b0 = 0u16.to_le_bytes();
        let b1 = 1u16.to_le_bytes();
        let b2 = 2u16.to_le_bytes();
        let b3 = 3u16.to_le_bytes();
        xof4.absorb4([&b0, &b1, &b2, &b3]);

        let mut p0 = [0u32; 28];
        let mut p1 = [0u32; 28];
        let mut p2 = [0u32; 28];
        let mut p3 = [0u32; 28];
        ct_sample_fixed_weight_indices_4x(&mut xof4, 512, 28, [&mut p0, &mut p1, &mut p2, &mut p3]);
        assert_eq!(p0, ref_pos[0]);
        assert_eq!(p1, ref_pos[1]);
        assert_eq!(p2, ref_pos[2]);
        assert_eq!(p3, ref_pos[3]);
    }
}
