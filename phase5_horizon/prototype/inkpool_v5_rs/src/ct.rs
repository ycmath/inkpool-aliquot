//! Constant-time branchless primitives with `std::hint::black_box` optimization barriers,
//! oblivious Bitonic sorting network (for LWR-v5 fixed-histogram L1-shell), and zero-`div`
//! exact modular reduction helpers.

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

/// Branchless constant-time compare-and-swap for `u64`: ensures `*a <= *b`.
#[inline(always)]
pub fn ct_minmax_u64(a: &mut u64, b: &mut u64) {
    let va = *a;
    let vb = *b;
    // `borrow = 1` iff `vb < va` (i.e., `va > vb`, swap needed!)
    let (_, borrow) = vb.overflowing_sub(va);
    let swap_mask = ct_barrier_u64(0u64.wrapping_sub(borrow as u64));
    let diff = (va ^ vb) & swap_mask;
    *a = va ^ diff;
    *b = vb ^ diff;
}

/// 192-bit oblivious sort key (`[u64; 3]` little-endian limbs, `key[2]` MSW) paired with a signed value tag.
/// Reduces LWR-v5 sort collision probability at `n = 944` from `2^{-37.236}` to `p_tie = C(944, 2) * 2^{-192} = 2^{-173.236}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CtSortKey192 {
    pub key: [u64; 3],
    pub tag: i16,
}

/// Branchless constant-time compare-and-swap for `CtSortKey192`: ensures `a.key <= b.key` (lexicographic MSW-first).
/// Equal keys are never swapped, keeping relative order strictly independent of secret sign tags.
#[inline(always)]
pub fn ct_minmax_key192(a: &mut CtSortKey192, b: &mut CtSortKey192) {
    let (_, borrow0) = b.key[0].overflowing_sub(a.key[0]);
    let (d1, b1a) = b.key[1].overflowing_sub(a.key[1]);
    let (_, b1b) = d1.overflowing_sub(borrow0 as u64);
    let borrow1 = b1a | b1b;
    let (d2, b2a) = b.key[2].overflowing_sub(a.key[2]);
    let (_, b2b) = d2.overflowing_sub(borrow1 as u64);
    let borrow = (b2a | b2b) as u64;
    let mask = ct_barrier_u64(0u64.wrapping_sub(borrow));
    for l in 0..3 {
        let diff = (a.key[l] ^ b.key[l]) & mask;
        a.key[l] ^= diff;
        b.key[l] ^= diff;
    }
    let mask16 = mask as u16;
    let tdiff = ((a.tag as u16) ^ (b.tag as u16)) & mask16;
    a.tag = ((a.tag as u16) ^ tdiff) as i16;
    b.tag = ((b.tag as u16) ^ tdiff) as i16;
}

#[inline(always)]
fn ct_sort_oblivious_with<T: Copy, F: FnMut(&mut T, &mut T)>(x: &mut [T], mut minmax: F) {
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
        // Stage 1: compare-exchange `(i, i + p)` across alternating blocks of size `p`
        let mut i = 0usize;
        while i + p < n {
            if (i & p) == 0 {
                let (lo, hi) = x.split_at_mut(i + p);
                minmax(&mut lo[i], &mut hi[0]);
            }
            i += 1;
        }
        // Stage 2: DJB odd-even merge pass — `j` advances monotonically across `q = top, top/2, ..., 2*p`
        // so the total network depth is exact O(n log^2 n) (NOT O(n log^3 n)!), 100% data-oblivious.
        let mut j = 0usize;
        let mut q = top;
        while q > p {
            while j + q < n {
                if (j & p) == 0 {
                    let mut a = x[j + p];
                    let mut r = q;
                    while r > p {
                        let idx = j + r;
                        let mut b = x[idx];
                        minmax(&mut a, &mut b);
                        x[idx] = b;
                        r >>= 1;
                    }
                    x[j + p] = a;
                }
                j += 1;
            }
            q >>= 1;
        }
        p >>= 1;
    }
}

/// Data-oblivious constant-time DJB / Batcher odd-even merge sorting network for arbitrary `n`!
/// Performs `O(n log^2 n)` fixed compare-and-swap stages with ZERO secret branches and ZERO secret indexing.
/// Produces exact ascending `u64` sort order identical to `slice.sort()` / `np.sort()`.
#[inline(never)]
pub fn ct_sort_u64_oblivious(x: &mut [u64]) {
    ct_sort_oblivious_with(x, ct_minmax_u64);
}

/// Data-oblivious constant-time DJB / Batcher sorting network for 192-bit `CtSortKey192` entries.
#[inline(never)]
pub fn ct_sort_key192_oblivious(x: &mut [CtSortKey192]) {
    ct_sort_oblivious_with(x, ct_minmax_key192);
}

/// Compile-time exact 64-bit reciprocal table for `d in 0..=256`:
/// For `d >= 2`, `RECIP64[d] = ceil(2^64 / d)`.
/// For any `x: u32` and `d in 2..=256`:
///   `q = ((x as u128) * (RECIP64[d] as u128)) >> 64` equals `x / d` EXACTLY with ZERO hardware `div`!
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

/// Exact `(x / d, x % d)` for `x: u32` and `1 <= d <= 256` with ZERO hardware `div`/`idiv` instructions!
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

/// Exact `x % d` for `x: u32` and `1 <= d <= 256` with ZERO hardware `div`/`idiv` instructions!
#[inline(always)]
pub fn u32_mod_small_nodiv(x: u32, d: usize) -> usize {
    u32_div_mod_small_nodiv(x, d).1
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shake256::Shake256;

    #[test]
    fn test_ct_sort_u64_oblivious_arbitrary_lengths() {
        let mut rng = Shake256::new();
        rng.absorb(b"ct-sort-test-v5");
        for &n in &[0usize, 1, 2, 3, 7, 16, 128, 928, 944, 1000] {
            let mut a: Vec<u64> = (0..n).map(|_| rng.next_u64()).collect();
            let mut b = a.clone();
            ct_sort_u64_oblivious(&mut a);
            b.sort_unstable();
            assert_eq!(a, b, "ct_sort_u64_oblivious failed for n={}", n);
        }
    }

    #[test]
    fn test_ct_minmax_key192_and_sort_oblivious() {
        // Limb borrow and boundary cases
        let mut a = CtSortKey192 { key: [0, 1, 0], tag: -3 };
        let mut b = CtSortKey192 { key: [u64::MAX, 0, 0], tag: 2 };
        ct_minmax_key192(&mut a, &mut b);
        assert_eq!(a, CtSortKey192 { key: [u64::MAX, 0, 0], tag: 2 });
        assert_eq!(b, CtSortKey192 { key: [0, 1, 0], tag: -3 });

        // Equal keys must NOT swap (sign-independent tie handling)
        let mut eq_a = CtSortKey192 { key: [7, 8, 9], tag: 3 };
        let mut eq_b = CtSortKey192 { key: [7, 8, 9], tag: -3 };
        ct_minmax_key192(&mut eq_a, &mut eq_b);
        assert_eq!(eq_a.tag, 3);
        assert_eq!(eq_b.tag, -3);

        // Full sort network equivalence against MSW-first (k2, k1, k0) ordering
        let mut rng = Shake256::new();
        rng.absorb(b"ct-sort-key192-test-v8");
        for &n in &[0usize, 1, 2, 3, 7, 16, 128, 928, 944, 1000] {
            let mut a: Vec<CtSortKey192> = (0..n)
                .map(|i| CtSortKey192 {
                    key: [rng.next_u64(), rng.next_u64(), rng.next_u64()],
                    tag: ((i % 7) as i16) - 3,
                })
                .collect();
            let mut b = a.clone();
            ct_sort_key192_oblivious(&mut a);
            b.sort_by_key(|e| (e.key[2], e.key[1], e.key[0]));
            assert_eq!(a, b, "ct_sort_key192_oblivious failed for n={}", n);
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
                0xFFFF_FFFE,
                u32::MAX,
            ] {
                assert_eq!(u32_mod_small_nodiv(x, d), (x as usize) % d);
            }
        }
    }
}
