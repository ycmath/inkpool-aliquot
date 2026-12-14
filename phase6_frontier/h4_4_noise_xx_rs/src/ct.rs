//! Constant-time branchless primitives (`#![no_std]`, `#![forbid(unsafe_code)]`)
//! with `core::hint::black_box` optimization barriers, oblivious DJB/Batcher sorting network,
//! and zero-`div` exact modular reduction helpers.

use core::hint::black_box;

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
pub fn ct_le_u32_to_u64(a: u32, b: u32) -> u64 {
    let borrow = (b as u64).wrapping_sub(a as u64) >> 63;
    ct_barrier_u64(0u64.wrapping_sub(1 ^ borrow))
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
pub fn ct_nz_u64(a: u64) -> u64 {
    !ct_eq_u64(a, 0)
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

/// Best-effort constant-time zeroization barrier for secret buffers in `#![forbid(unsafe_code)]`.
#[inline(never)]
pub fn ct_zeroize_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        *b = black_box(0u8);
    }
    black_box(buf);
}

/// Branchless constant-time compare-and-swap for `u64`: ensures `*a <= *b`.
#[inline(always)]
pub fn ct_minmax_u64(a: &mut u64, b: &mut u64) {
    let va = *a;
    let vb = *b;
    let (_, borrow) = vb.overflowing_sub(va);
    let swap_mask = ct_barrier_u64(0u64.wrapping_sub(borrow as u64));
    let diff = (va ^ vb) & swap_mask;
    *a = va ^ diff;
    *b = vb ^ diff;
}

/// 4-wide AVX2-vectorizable branchless constant-time compare-and-swap for `u64`:
/// ensures `lo[k] <= hi[k]` for `k in 0..4` via sign-bit-flipped `i64` comparison (`vpcmpgtq`).
#[inline(always)]
fn ct_minmax_u64x4(lo: &mut [u64], hi: &mut [u64]) {
    debug_assert!(lo.len() >= 4 && hi.len() >= 4);
    let mut va = [0u64; 4];
    let mut vb = [0u64; 4];
    let mut mask = [0u64; 4];
    for k in 0..4 {
        va[k] = lo[k];
        vb[k] = hi[k];
        let sa = (va[k] ^ (1u64 << 63)) as i64;
        let sb = (vb[k] ^ (1u64 << 63)) as i64;
        mask[k] = 0u64.wrapping_sub((sa > sb) as u64);
    }
    let mask = black_box(mask);
    for k in 0..4 {
        let diff = (va[k] ^ vb[k]) & mask[k];
        lo[k] = va[k] ^ diff;
        hi[k] = vb[k] ^ diff;
    }
}

/// Data-oblivious constant-time DJB / Batcher odd-even merge sorting network for arbitrary `n`.
#[inline(never)]
pub fn ct_sort_u64_oblivious(x: &mut [u64]) {
    let n = x.len();
    if n < 2 {
        return;
    }
    let mut top = 1usize;
    while top < n - top {
        top += top;
    }
    let mut p = top;
    while p > 0 {
        let step = p << 1;
        let mut blk = 0usize;
        while blk + p < n {
            let lim = p.min(n - blk - p);
            let (lo, hi) = x[blk..blk + p + lim].split_at_mut(p);
            let mut k = 0usize;
            while k + 4 <= lim {
                ct_minmax_u64x4(&mut lo[k..k + 4], &mut hi[k..k + 4]);
                k += 4;
            }
            while k < lim {
                ct_minmax_u64(&mut lo[k], &mut hi[k]);
                k += 1;
            }
            blk += step;
        }
        let mut j = 0usize;
        let mut q = top;
        while q > p {
            while j + q < n {
                if (j & p) == 0 {
                    let rem_in_blk = p - (j & (p - 1));
                    let mut run = rem_in_blk.min(n - q - j);
                    while run >= 4 {
                        let mut a = [x[j + p], x[j + p + 1], x[j + p + 2], x[j + p + 3]];
                        let mut r = q;
                        while r > p {
                            let idx = j + r;
                            ct_minmax_u64x4(&mut a, &mut x[idx..idx + 4]);
                            r >>= 1;
                        }
                        x[j + p..j + p + 4].copy_from_slice(&a);
                        j += 4;
                        run -= 4;
                    }
                    while run > 0 {
                        let mut a = x[j + p];
                        let mut r = q;
                        while r > p {
                            let idx = j + r;
                            let mut b = x[idx];
                            ct_minmax_u64(&mut a, &mut b);
                            x[idx] = b;
                            r >>= 1;
                        }
                        x[j + p] = a;
                        j += 1;
                        run -= 1;
                    }
                } else {
                    j += p - (j & (p - 1));
                }
            }
            q >>= 1;
        }
        p >>= 1;
    }
}

const fn build_recip64_table() -> [u64; 257] {
    let mut tab = [0u64; 257];
    let mut d = 2usize;
    while d <= 256 {
        let num = (1u128 << 64) + (d as u128) - 1;
        tab[d] = (num / (d as u128)) as u64;
        d += 1;
    }
    tab
}

const RECIP64_SMALL: [u64; 257] = build_recip64_table();

/// Exact `(x / d, x % d)` for `x: u32` and `1 <= d <= 256` with ZERO hardware `div`/`idiv`.
#[inline(always)]
pub fn u32_div_mod_small_nodiv(x: u32, d: usize) -> (u32, usize) {
    debug_assert!((1..=256).contains(&d));
    if d == 1 {
        return (x, 0);
    }
    let m = RECIP64_SMALL[d] as u128;
    let q = (((x as u128) * m) >> 64) as u32;
    let r = (x - q * (d as u32)) as usize;
    (q, r)
}

#[inline(always)]
pub fn u32_mod_small_nodiv(x: u32, d: usize) -> usize {
    u32_div_mod_small_nodiv(x, d).1
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shake256::Shake256;
    use alloc::vec::Vec;

    #[test]
    fn test_ct_sort_u64_oblivious_arbitrary_lengths() {
        let mut rng = Shake256::new();
        rng.absorb(b"ct-sort-test-v6");
        for &n in &[0usize, 1, 2, 3, 7, 16, 128, 944, 1000] {
            let mut a: Vec<u64> = (0..n).map(|_| rng.next_u64()).collect();
            let mut b = a.clone();
            ct_sort_u64_oblivious(&mut a);
            b.sort_unstable();
            assert_eq!(a, b, "ct_sort_u64_oblivious failed for n={}", n);
        }
    }

    #[test]
    fn test_u32_mod_small_nodiv_exact() {
        for d in 1..=256usize {
            for &x in &[
                0u32,
                1,
                2,
                d as u32 - 1,
                d as u32,
                d as u32 + 1,
                0x1234_5678,
                u32::MAX,
            ] {
                assert_eq!(u32_mod_small_nodiv(x, d), (x as usize) % d);
            }
        }
    }
}
