//! Constant-Time `#![no_std]` + `alloc` 256-Way Bit-Sliced 4-Level Karatsuba
//! Kotter-Loidreau Gabidulin MRD Decoder
//! (`DFR = 0`, `#![forbid(unsafe_code)]`, 0 external crates, 0 secret branches, 0 hardware `div`).
//!
//! Architecture Breakthrough:
//!   - Packs ALL active polynomial & discrepancy slots `(v, n, u)` of `m=31`, `m=151` (`N=150, t=74`),
//!     and `m=173` (`N=168, t=83`) into a SINGLE 256-bit `Lane4([u64; 4])` per bit-plane (= 1 AVX2 YMM!):
//!       * `v[a]` at even slots `2*a` (`0 .. 2*v_len - 2`)
//!       * `n[b]` at odd slots `2*b + 1` (`1 .. 2*n_len - 1`)
//!       * `u[j]` at slots `u_off + j` (`u_off = 256 - r_used`)
//!
//!     At every step `i in 0..r_used`, active `(v, n)` slots (`<= min(2*i+3, max_vn)`) and active
//!     `u[i+1..r_used]` slots (`>= u_off + i + 1`) are STRICTLY DISJOINT (`226 <= 256` for `m=151`,
//!     `253 <= 256` for `m=173`!) — ZERO dynamic repacking, `x^[1]` shift is a single `<< 2` across `Lane4`!
//!   - Zero-spill `karat10_arr` + in-place `def_karat_fixed!` recursive stack-allocated Karatsuba
//!     bit-plane polynomial multiplication (`1/3` scratch footprint, L1-resident) + compile-time
//!     const-generic sparse-tap reduction (`M=151, RED=0x9` trinomial fast path -> 2 XORs/high-plane;
//!     `M=173, RED=0x125` pentanomial -> 4 XORs/high-plane!).

use alloc::vec;
use alloc::vec::Vec;
use core::array::from_fn;

use crate::ct::{ct_barrier_u64, ct_bit_to_mask_u64, ct_le_u32_to_u64};
use crate::gf_ct::{
    gf_and_mask, gf_ct_eq, gf_ct_nz, gf_ct_select, gf_xor, Gf2mField, GfElem, GF_ONE, GF_ZERO,
};
use crate::keccak_simd::Lane4;

/// Shift a 256-bit `Lane4` left by 2 bits across the four `u64` words.
#[inline(always)]
fn lane4_shl2(x: Lane4) -> Lane4 {
    Lane4([
        x.0[0] << 2,
        (x.0[1] << 2) | (x.0[0] >> 62),
        (x.0[2] << 2) | (x.0[1] >> 62),
        (x.0[3] << 2) | (x.0[2] >> 62),
    ])
}

/// Constant-time branchless select between two `Lane4`s (`mask_vec` already splatted from a
/// `ct_barrier_u64`-protected mask in `{0, u64::MAX}`).
#[inline(always)]
fn lane4_select_vec(mask_vec: Lane4, if_true: Lane4, if_false: Lane4) -> Lane4 {
    if_false.xor(mask_vec.and(if_true.xor(if_false)))
}

#[inline(always)]
fn mul5_arr(a: &[Lane4; 5], b: &[u64; 5]) -> [Lane4; 9] {
    let [a0, a1, a2, a3, a4] = *a;
    let b0 = Lane4::splat(b[0]);
    let b1 = Lane4::splat(b[1]);
    let b2 = Lane4::splat(b[2]);
    let b3 = Lane4::splat(b[3]);
    let b4 = Lane4::splat(b[4]);
    [
        a0.and(b0),
        a0.and(b1).xor(a1.and(b0)),
        a0.and(b2).xor(a1.and(b1)).xor(a2.and(b0)),
        a0.and(b3).xor(a1.and(b2)).xor(a2.and(b1).xor(a3.and(b0))),
        a0.and(b4)
            .xor(a1.and(b3))
            .xor(a2.and(b2).xor(a3.and(b1)))
            .xor(a4.and(b0)),
        a1.and(b4).xor(a2.and(b3)).xor(a3.and(b2).xor(a4.and(b1))),
        a2.and(b4).xor(a3.and(b3)).xor(a4.and(b2)),
        a3.and(b4).xor(a4.and(b3)),
        a4.and(b4),
    ]
}

#[inline(always)]
fn mul6_arr(a: &[Lane4; 6], b: &[u64; 6]) -> [Lane4; 11] {
    let [a0, a1, a2, a3, a4, a5] = *a;
    let b0 = Lane4::splat(b[0]);
    let b1 = Lane4::splat(b[1]);
    let b2 = Lane4::splat(b[2]);
    let b3 = Lane4::splat(b[3]);
    let b4 = Lane4::splat(b[4]);
    let b5 = Lane4::splat(b[5]);
    [
        a0.and(b0),
        a0.and(b1).xor(a1.and(b0)),
        a0.and(b2).xor(a1.and(b1)).xor(a2.and(b0)),
        a0.and(b3).xor(a1.and(b2)).xor(a2.and(b1).xor(a3.and(b0))),
        a0.and(b4)
            .xor(a1.and(b3))
            .xor(a2.and(b2).xor(a3.and(b1)))
            .xor(a4.and(b0)),
        a0.and(b5)
            .xor(a1.and(b4))
            .xor(a2.and(b3).xor(a3.and(b2)))
            .xor(a4.and(b1).xor(a5.and(b0))),
        a1.and(b5)
            .xor(a2.and(b4))
            .xor(a3.and(b3).xor(a4.and(b2)))
            .xor(a5.and(b1)),
        a2.and(b5).xor(a3.and(b4)).xor(a4.and(b3).xor(a5.and(b2))),
        a3.and(b5).xor(a4.and(b4)).xor(a5.and(b3)),
        a4.and(b5).xor(a5.and(b4)),
        a5.and(b5),
    ]
}

#[inline(never)]
fn karat10_arr(a: &[Lane4; 10], b: &[u64; 10], out: &mut [Lane4; 19]) {
    let a0: &[Lane4; 5] = a[0..5].try_into().unwrap();
    let a1: &[Lane4; 5] = a[5..10].try_into().unwrap();
    let b0: &[u64; 5] = b[0..5].try_into().unwrap();
    let b1: &[u64; 5] = b[5..10].try_into().unwrap();

    // Zero-spill schedule: keeps at most 9 Lane4 temporaries live simultaneously!
    let z0 = mul5_arr(a0, b0);
    out[0] = z0[0];
    out[1] = z0[1];
    out[2] = z0[2];
    out[3] = z0[3];
    out[4] = z0[4];
    out[5] = z0[5].xor(z0[0]);
    out[6] = z0[6].xor(z0[1]);
    out[7] = z0[7].xor(z0[2]);
    out[8] = z0[8].xor(z0[3]);
    out[9] = z0[4];
    out[10] = z0[5];
    out[11] = z0[6];
    out[12] = z0[7];
    out[13] = z0[8];

    let z2 = mul5_arr(a1, b1);
    out[5] = out[5].xor(z2[0]);
    out[6] = out[6].xor(z2[1]);
    out[7] = out[7].xor(z2[2]);
    out[8] = out[8].xor(z2[3]);
    out[9] = out[9].xor(z2[4]);
    out[10] = out[10].xor(z2[5]).xor(z2[0]);
    out[11] = out[11].xor(z2[6]).xor(z2[1]);
    out[12] = out[12].xor(z2[7]).xor(z2[2]);
    out[13] = out[13].xor(z2[8]).xor(z2[3]);
    out[14] = z2[4];
    out[15] = z2[5];
    out[16] = z2[6];
    out[17] = z2[7];
    out[18] = z2[8];

    let asum = [
        a0[0].xor(a1[0]),
        a0[1].xor(a1[1]),
        a0[2].xor(a1[2]),
        a0[3].xor(a1[3]),
        a0[4].xor(a1[4]),
    ];
    let bsum = [b0[0] ^ b1[0], b0[1] ^ b1[1], b0[2] ^ b1[2], b0[3] ^ b1[3], b0[4] ^ b1[4]];
    let z1 = mul5_arr(&asum, &bsum);
    for i in 0..9 {
        out[5 + i] = out[5 + i].xor(z1[i]);
    }
}

#[inline(never)]
fn karat12_arr(a: &[Lane4; 12], b: &[u64; 12], out: &mut [Lane4; 23]) {
    let a0: &[Lane4; 6] = a[0..6].try_into().unwrap();
    let a1: &[Lane4; 6] = a[6..12].try_into().unwrap();
    let b0: &[u64; 6] = b[0..6].try_into().unwrap();
    let b1: &[u64; 6] = b[6..12].try_into().unwrap();
    let z0 = mul6_arr(a0, b0);
    let z2 = mul6_arr(a1, b1);
    let asum = [
        a0[0].xor(a1[0]),
        a0[1].xor(a1[1]),
        a0[2].xor(a1[2]),
        a0[3].xor(a1[3]),
        a0[4].xor(a1[4]),
        a0[5].xor(a1[5]),
    ];
    let bsum = [
        b0[0] ^ b1[0],
        b0[1] ^ b1[1],
        b0[2] ^ b1[2],
        b0[3] ^ b1[3],
        b0[4] ^ b1[4],
        b0[5] ^ b1[5],
    ];
    let z1 = mul6_arr(&asum, &bsum);
    out[..6].copy_from_slice(&z0[..6]);
    for i in 0..5 {
        out[6 + i] = z0[6 + i].xor(z1[i]).xor(z2[i].xor(z0[i]));
    }
    out[11] = z1[5].xor(z2[5]).xor(z0[5]);
    for i in 6..11 {
        out[6 + i] = z2[i - 6].xor(z1[i]).xor(z2[i].xor(z0[i]));
    }
    out[17..23].copy_from_slice(&z2[5..11]);
}

#[inline(always)]
fn karat10_wrap(a: &[Lane4; 10], b: &[u64; 10], out: &mut [Lane4; 19], _scratch: &mut [Lane4]) {
    karat10_arr(a, b, out);
}

#[inline(always)]
fn karat12_wrap(a: &[Lane4; 12], b: &[u64; 12], out: &mut [Lane4; 23], _scratch: &mut [Lane4]) {
    karat12_arr(a, b, out);
}

macro_rules! def_karat_fixed {
    ($name:ident, $child:ident, $n:expr, $h:expr, $zlen:expr, $olen:expr) => {
        #[inline(never)]
        fn $name(a: &[Lane4; $n], b: &[u64; $n], out: &mut [Lane4; $olen], scratch: &mut [Lane4]) {
            let a0: &[Lane4; $h] = a[0..$h].try_into().unwrap();
            let a1: &[Lane4; $h] = a[$h..$n].try_into().unwrap();
            let b0: &[u64; $h] = b[0..$h].try_into().unwrap();
            let b1: &[u64; $h] = b[$h..$n].try_into().unwrap();
            let (z1_s, rem) = scratch.split_at_mut($zlen);
            let (asum_s, child) = rem.split_at_mut($h);
            let z1: &mut [Lane4; $zlen] = z1_s.try_into().unwrap();
            let asum: &mut [Lane4; $h] = asum_s.try_into().unwrap();

            // Write z0 directly to out[0..zlen] and z2 directly to out[2h..olen] (1/3 scratch RAM, L1-resident!)
            let (out_lo, out_hi_full) = out.split_at_mut(2 * $h);
            let z0_out: &mut [Lane4; $zlen] = (&mut out_lo[..$zlen]).try_into().unwrap();
            let z2_out: &mut [Lane4; $zlen] = out_hi_full.try_into().unwrap();
            $child(a0, b0, z0_out, child);
            $child(a1, b1, z2_out, child);

            let bsum: [u64; $h] = from_fn(|i| b0[i] ^ b1[i]);
            for i in 0..$h {
                asum[i] = a0[i].xor(a1[i]);
            }
            $child(asum, &bsum, z1, child);

            out[2 * $h - 1] = z1[$h - 1].xor(out[3 * $h - 1]).xor(out[$h - 1]);
            for i in 0..($h - 1) {
                let z0_lo = out[i];
                let z0_hi = out[$h + i];
                let z2_lo = out[2 * $h + i];
                let z2_hi = out[3 * $h + i];
                let mid = z0_hi.xor(z2_lo);
                out[$h + i] = mid.xor(z1[i]).xor(z0_lo);
                out[2 * $h + i] = mid.xor(z1[$h + i]).xor(z2_hi);
            }
        }
    };
}

def_karat_fixed!(karat20_arr, karat10_wrap, 20, 10, 19, 39);
def_karat_fixed!(karat40_arr, karat20_arr, 40, 20, 39, 79);
def_karat_fixed!(karat80_arr, karat40_arr, 80, 40, 79, 159);
def_karat_fixed!(karat160_arr, karat80_arr, 160, 80, 159, 319);

def_karat_fixed!(karat24_arr, karat12_wrap, 24, 12, 23, 47);
def_karat_fixed!(karat48_arr, karat24_arr, 48, 24, 47, 95);
def_karat_fixed!(karat96_arr, karat48_arr, 96, 48, 95, 191);
def_karat_fixed!(karat192_arr, karat96_arr, 192, 96, 191, 383);

/// Build a 256-bit `Lane4` mask with bits `lo..hi` set in `O(1)` (`0 <= lo <= hi <= 256`, public bounds).
#[inline(always)]
fn lane4_range_mask(lo: usize, hi: usize) -> Lane4 {
    let mut w = [0u64; 4];
    for (idx, slot) in w.iter_mut().enumerate() {
        let base = idx << 6;
        let start = lo.saturating_sub(base).min(64);
        let end = hi.saturating_sub(base).min(64);
        let len = end.saturating_sub(start);
        *slot = if len == 0 {
            0
        } else if len == 64 {
            u64::MAX
        } else {
            ((1u64 << len) - 1) << start
        };
    }
    Lane4(w)
}

/// Build a 256-bit `Lane4` mask in `O(1)` with even slots `{0, 2, .., 2*(v_cnt-1)}` and odd slots `{1, 3, .., 2*(n_cnt-1)+1}`.
#[inline(always)]
fn lane4_vn_mask(v_cnt: usize, n_cnt: usize) -> Lane4 {
    let ev = lane4_range_mask(0, 2 * v_cnt);
    let od = lane4_range_mask(0, 2 * n_cnt);
    Lane4([
        (ev.0[0] & 0x5555_5555_5555_5555) | (od.0[0] & 0xAAAA_AAAA_AAAA_AAAA),
        (ev.0[1] & 0x5555_5555_5555_5555) | (od.0[1] & 0xAAAA_AAAA_AAAA_AAAA),
        (ev.0[2] & 0x5555_5555_5555_5555) | (od.0[2] & 0xAAAA_AAAA_AAAA_AAAA),
        (ev.0[3] & 0x5555_5555_5555_5555) | (od.0[3] & 0xAAAA_AAAA_AAAA_AAAA),
    ])
}

/// Flat-scratch recursive bit-sliced Karatsuba polynomial multiplication of `a[0..n]` (`Lane4`)
/// by scalar bit-masks `b[0..n]` (`u64` in `{0, u64::MAX}`), XOR-accumulating into `out[0..2*n-1]`.
/// ZERO per-call stack arrays (`0` `__chkstk`), ZERO oversized `memset`, L1-resident scratch arena,
/// zero secret branches, and full AVX2 `vpand`/`vpxor` vectorization across all 256 slots!
#[inline(never)]
fn bs_poly_mul_karatsuba_xor(a: &[Lane4], b: &[u64], out: &mut [Lane4], scratch: &mut [Lane4]) {
    let n = a.len();
    debug_assert_eq!(b.len(), n);
    debug_assert!(out.len() >= 2 * n - 1);

    if n <= 12 {
        for i in 0..n {
            let ai = a[i].0;
            for j in 0..n {
                let bj = b[j];
                let dst = &mut out[i + j].0;
                for k in 0..4 {
                    dst[k] ^= ai[k] & bj;
                }
            }
        }
        return;
    }

    let lo = n >> 1;
    let hi = n - lo;
    let (a0, a1) = a.split_at(lo);
    let (b0, b1) = b.split_at(lo);

    let z0_len = 2 * lo - 1;
    let z2_len = 2 * hi - 1;

    // Carve exact-sized slices from flat scratch arena (zeroing ONLY active lengths!)
    let (z0, rem) = scratch.split_at_mut(z0_len);
    let (z2, rem) = rem.split_at_mut(z2_len);
    let (z1, rem) = rem.split_at_mut(z2_len);
    let (asum, child_scratch) = rem.split_at_mut(hi);

    z0.fill(Lane4::ZERO);
    z2.fill(Lane4::ZERO);
    z1.fill(Lane4::ZERO);

    bs_poly_mul_karatsuba_xor(a0, b0, z0, child_scratch);
    bs_poly_mul_karatsuba_xor(a1, b1, z2, child_scratch);

    let mut bsum = [0u64; 96];
    for i in 0..lo {
        for k in 0..4 {
            asum[i].0[k] = a0[i].0[k] ^ a1[i].0[k];
        }
        bsum[i] = b0[i] ^ b1[i];
    }
    if hi > lo {
        asum[lo] = a1[lo];
        bsum[lo] = b1[lo];
    }
    bs_poly_mul_karatsuba_xor(asum, &bsum[..hi], z1, child_scratch);

    for i in 0..z0_len {
        for k in 0..4 {
            out[i].0[k] ^= z0[i].0[k];
        }
    }
    let off2 = 2 * lo;
    for i in 0..z2_len {
        for k in 0..4 {
            out[i + off2].0[k] ^= z2[i].0[k];
        }
    }
    for i in 0..z0_len {
        for k in 0..4 {
            out[i + lo].0[k] ^= z1[i].0[k] ^ z2[i].0[k] ^ z0[i].0[k];
        }
    }
    for i in z0_len..z2_len {
        for k in 0..4 {
            out[i + lo].0[k] ^= z1[i].0[k] ^ z2[i].0[k];
        }
    }
}

/// Generic sparse-tap reduction of `(2*M - 1)` bit-planes modulo `X^M + RED`.
#[inline]
fn bs_reduce_generic<const M: usize, const RED: u64>(prod: &mut [Lane4], out: &mut [Lane4; M]) {
    let mut deg = 2 * M - 2;
    while deg >= M {
        let hi = prod[deg].0;
        let shift = deg - M;
        let mut r = RED;
        while r != 0 {
            let tap = r.trailing_zeros() as usize;
            let dst = &mut prod[shift + tap].0;
            for k in 0..4 {
                dst[k] ^= hi[k];
            }
            r &= r - 1;
        }
        deg -= 1;
    }
    out.copy_from_slice(&prod[..M]);
}

/// Const-generic sparse-tap reduction of `(2*M - 1)` bit-planes modulo `X^M + RED`,
/// with an unrolled trinomial fast path for `(M = 151, RED = 0x9)`!
#[inline]
fn bs_reduce_const<const M: usize, const RED: u64>(prod: &mut [Lane4], out: &mut [Lane4; M]) {
    if M == 151 && RED == 0x9 {
        let mut deg = 300usize;
        while deg >= 151 {
            let hi = prod[deg];
            let s = deg - 151;
            prod[s] = prod[s].xor(hi);
            prod[s + 3] = prod[s + 3].xor(hi);
            deg -= 1;
        }
        out.copy_from_slice(&prod[..M]);
        return;
    }
    bs_reduce_generic::<M, RED>(prod, out);
}

#[inline]
fn bs_mul_scalar_const<const M: usize, const RED: u64>(
    planes: &[Lane4; M],
    scalar: GfElem,
    prod: &mut [Lane4],
    scratch: &mut [Lane4],
    a192_buf: &mut [Lane4; 192],
    out: &mut [Lane4; M],
) {
    // Precondition invariant: caller initializes `a192_buf[M..]` to `Lane4::ZERO` and never mutates `[M..]`.
    if M == 151 {
        let a160: &mut [Lane4; 160] = (&mut a192_buf[..160]).try_into().unwrap();
        a160[..151].copy_from_slice(planes);
        let mut b160 = [0u64; 160];
        for (bit, slot) in b160.iter_mut().enumerate().take(151) {
            *slot = ct_bit_to_mask_u64((scalar[bit >> 6] >> (bit & 63)) & 1);
        }
        let out319: &mut [Lane4; 319] = (&mut prod[..319]).try_into().unwrap();
        karat160_arr(a160, &b160, out319, scratch);
        bs_reduce_const::<M, RED>(prod, out);
        return;
    }
    if M == 173 {
        a192_buf[..173].copy_from_slice(planes);
        let mut b192 = [0u64; 192];
        for (bit, slot) in b192.iter_mut().enumerate().take(173) {
            *slot = ct_bit_to_mask_u64((scalar[bit >> 6] >> (bit & 63)) & 1);
        }
        let out383: &mut [Lane4; 383] = (&mut prod[..383]).try_into().unwrap();
        karat192_arr(a192_buf, &b192, out383, scratch);
        bs_reduce_const::<M, RED>(prod, out);
        return;
    }
    let mut b_masks = [0u64; M];
    for (bit, slot) in b_masks.iter_mut().enumerate() {
        *slot = ct_bit_to_mask_u64((scalar[bit >> 6] >> (bit & 63)) & 1);
    }
    let plen = 2 * M - 1;
    prod[..plen].fill(Lane4::ZERO);
    bs_poly_mul_karatsuba_xor(planes, &b_masks, &mut prod[..plen], scratch);
    bs_reduce_const::<M, RED>(prod, out);
}

#[inline]
fn bs_sq_generic<const M: usize, const RED: u64>(
    planes: &[Lane4; M],
    prod: &mut [Lane4],
    out: &mut [Lane4; M],
) {
    let plen = 2 * M - 1;
    prod[..plen].fill(Lane4::ZERO);
    for b in 0..M {
        prod[2 * b] = planes[b];
    }
    bs_reduce_const::<M, RED>(prod, out);
}

#[inline]
fn bs_sq_const<const M: usize, const RED: u64>(
    planes: &[Lane4; M],
    prod: &mut [Lane4],
    out: &mut [Lane4; M],
) {
    if M == 151 && RED == 0x9 {
        // Exact closed-form squaring mod (X^151 + X^3 + 1): ZERO prod_buf zeroing, only 76 XORs!
        // Every index `0..150` is assigned via `=` prior to any `.xor(...)` read, so non-zero `out` reuse is sound.
        for b in 0..76 {
            out[2 * b] = planes[b];
        }
        for (b, &pb) in planes.iter().enumerate().take(150).skip(76) {
            let s = 2 * b - 151;
            out[s] = pb;
            out[s + 3] = out[s + 3].xor(pb);
        }
        let p150 = planes[150];
        out[149] = p150;
        out[1] = out[1].xor(p150);
        out[4] = out[4].xor(p150);
        return;
    }
    bs_sq_generic::<M, RED>(planes, prod, out);
}

#[inline(always)]
fn bs_unpack_slot<const M: usize>(planes: &[Lane4; M], slot: usize) -> GfElem {
    let word = slot >> 6;
    let bit = slot & 63;
    let mut out = GF_ZERO;
    for (b, pl) in planes.iter().enumerate() {
        let v = (pl.0[word] >> bit) & 1;
        out[b >> 6] |= v << (b & 63);
    }
    out
}

#[inline(always)]
fn bs_set_slot<const M: usize>(planes: &mut [Lane4; M], slot: usize, val: GfElem) {
    let word = slot >> 6;
    let mask_bit = 1u64 << (slot & 63);
    for (b, pl) in planes.iter_mut().enumerate() {
        let v = (val[b >> 6] >> (b & 63)) & 1;
        let bm = ct_bit_to_mask_u64(v) & mask_bit;
        pl.0[word] = (pl.0[word] & !mask_bit) | bm;
    }
}

/// Const-generic 256-way Bit-Sliced Karatsuba Gabidulin `[n_g, k_g]` MRD Encoder & Decoder (`DFR = 0`).
#[derive(Clone)]
pub struct GabidulinBitSlicedCt<const M: usize, const RED: u64> {
    pub n_g: usize,
    pub k_g: usize,
    pub t_rank: usize,
    pub g_basis: Vec<GfElem>,
    g_frob: Vec<Vec<GfElem>>,
}

impl<const M: usize, const RED: u64> GabidulinBitSlicedCt<M, RED> {
    pub fn new_canonical(n_g: usize, k_g: usize) -> Self {
        assert!(n_g <= M && k_g >= 1 && k_g < n_g);
        let t_rank = (n_g - k_g) >> 1;
        let r_used = k_g + 2 * t_rank;
        let v_len = t_rank + 1;
        let n_len = k_g + t_rank;
        // Verify strict single-Lane4 (256-slot) non-overlap invariant for all `i in 0..r_used`!
        // Tightened S3-A9 guard: `max_vn_slot < u_off + i` so `keep_mask` never retains the dead `u_off + i` slot.
        assert!(
            2 * k_g + 3 * t_rank < 255,
            "S3-A9 Lane4 slot invariant requires 2*k_g + 3*t_rank < 255 (got 2*{} + 3*{} = {})",
            k_g,
            t_rank,
            2 * k_g + 3 * t_rank
        );
        let u_off = 256usize.checked_sub(r_used).expect("r_used must fit in 256 slots");
        for i in 0..r_used {
            let lv_next = (i + 2).min(v_len);
            let ln_next = (i + 2).min(n_len);
            let max_vn_slot = (2 * (lv_next - 1)).max(2 * (ln_next - 1) + 1);
            assert!(
                max_vn_slot < u_off + i,
                "Interleaved Lane4 slot overlap at i={} (max_vn={}, u_cur={})",
                i,
                max_vn_slot,
                u_off + i
            );
        }

        let g_basis: Vec<GfElem> = (0..n_g)
            .map(|i| {
                let mut g = GF_ZERO;
                g[i >> 6] = 1u64 << (i & 63);
                g
            })
            .collect();
        let mut g_frob = vec![vec![GF_ZERO; n_g]; k_g];
        g_frob[0].copy_from_slice(&g_basis);
        for exp in 1..k_g {
            for i in 0..n_g {
                g_frob[exp][i] = Gf2mField::<M, RED>::sq_ct(g_frob[exp - 1][i]);
            }
        }
        Self {
            n_g,
            k_g,
            t_rank,
            g_basis,
            g_frob,
        }
    }

    pub fn encode_ct(&self, mu: &[GfElem]) -> Vec<GfElem> {
        assert_eq!(mu.len(), self.k_g);
        let mut cw = vec![GF_ZERO; self.n_g];
        for (j, &mj) in mu.iter().enumerate() {
            let plan = Gf2mField::<M, RED>::prepare_scalar(mj);
            let row = &self.g_frob[j];
            for i in 0..self.n_g {
                cw[i] = gf_xor(cw[i], Gf2mField::<M, RED>::mul_with_plan_ct(row[i], &plan));
            }
        }
        cw
    }

    /// 100% Constant-Time 256-Way Bit-Sliced Karatsuba Kotter-Loidreau Gabidulin Decoder (`DFR = 0`)!
    #[inline(never)]
    pub fn decode_ct(&self, received: &[GfElem]) -> Vec<GfElem> {
        assert_eq!(received.len(), self.n_g);
        let t = self.t_rank;
        let k_g = self.k_g;
        let v_len = t + 1;
        let n_len = k_g + t;
        let r_used = k_g + 2 * t;
        let u_off = 256 - r_used;

        // Initialize P0 = (v=0, n=1; u0 = g_basis) and P1 = (v=1, n=0; u1 = received)
        let mut p0 = [Lane4::ZERO; M];
        let mut p1 = [Lane4::ZERO; M];
        bs_set_slot::<M>(&mut p0, 1, GF_ONE); // n0[0] at slot 1
        bs_set_slot::<M>(&mut p1, 0, GF_ONE); // v1[0] at slot 0
        for (j, (&gb, &rcv)) in self.g_basis.iter().zip(received.iter()).enumerate().take(r_used) {
            bs_set_slot::<M>(&mut p0, u_off + j, Gf2mField::<M, RED>::mask_elem(gb));
            bs_set_slot::<M>(&mut p1, u_off + j, Gf2mField::<M, RED>::mask_elem(rcv));
        }
        let mut d0: u32 = 0;
        let mut d1: u32 = (k_g - 1) as u32;

        let mut src = [Lane4::ZERO; M];
        let mut dst = [Lane4::ZERO; M];
        let mut scaled = [Lane4::ZERO; M];
        let mut src_sq = [Lane4::ZERO; M];
        let mut src_mul = [Lane4::ZERO; M];
        let mut prod_buf = vec![Lane4::ZERO; (2 * M + 40).max(384)];
        let mut karatsuba_scratch = vec![Lane4::ZERO; (8 * M).max(64)];
        let mut a192_buf = [Lane4::ZERO; 192];

        for i in 0..r_used {
            let a0 = bs_unpack_slot::<M>(&p0, u_off + i);
            let a1 = bs_unpack_slot::<M>(&p1, u_off + i);
            let nz0 = gf_ct_nz(a0);
            let nz1 = gf_ct_nz(a1);
            let d0_le_d1 = ct_le_u32_to_u64(d0, d1);

            let shift0 = ct_barrier_u64(nz0 & ((!nz1) | d0_le_d1));
            let shift1 = ct_barrier_u64(nz1 & ((!nz0) | (!d0_le_d1)));
            let any_shift = ct_barrier_u64(shift0 | shift1);
            let elim = ct_barrier_u64(nz0 & nz1);
            let m_shift0 = Lane4::splat(shift0);
            let m_any_shift = Lane4::splat(any_shift);

            let u_src = gf_ct_select(shift0, a0, a1);
            let u_dst = gf_ct_select(shift0, a1, a0);
            let inv_u_src = Gf2mField::<M, RED>::inv_ct(u_src);
            let alpha = gf_and_mask(Gf2mField::<M, RED>::mul_ct(u_dst, inv_u_src), elim);

            let lv = (i + 1).min(v_len);
            let ln = (i + 1).min(n_len);
            let lv_next = (i + 2).min(v_len);
            let ln_next = (i + 2).min(n_len);

            let vn_prev_mask = lane4_vn_mask(lv, ln);
            let vn_next_mask = lane4_vn_mask(lv_next, ln_next);
            let vn_shift_mask = lane4_vn_mask(lv_next - 1, ln_next - 1);
            let u_rem_mask = lane4_range_mask(u_off + i + 1, 256);
            let act_prev_mask = vn_prev_mask.or(u_rem_mask);
            let keep_mask = vn_next_mask.or(u_rem_mask);

            // Branchless routing `(p0, p1) -> (src, dst)` and dead-slot (`u_off + i`) clearing
            for b in 0..M {
                src[b] = lane4_select_vec(m_shift0, p0[b], p1[b]).and(act_prev_mask);
                dst[b] = lane4_select_vec(m_shift0, p1[b], p0[b]).and(keep_mask);
            }

            // Step A: `dst <- dst ^ alpha * src` (when `elim == 0`, `alpha == 0` -> exact no-op!)
            bs_mul_scalar_const::<M, RED>(
                &src,
                alpha,
                &mut prod_buf,
                &mut karatsuba_scratch,
                &mut a192_buf,
                &mut scaled,
            );
            for b in 0..M {
                dst[b] = dst[b].xor(scaled[b].and(act_prev_mask));
            }

            // Step B: `src <- (x^[1] + u_src * x^[0]) o src` (masked by `any_shift`!)
            bs_sq_const::<M, RED>(&src, &mut prod_buf, &mut src_sq);
            bs_mul_scalar_const::<M, RED>(
                &src,
                u_src,
                &mut prod_buf,
                &mut karatsuba_scratch,
                &mut a192_buf,
                &mut src_mul,
            );
            for b in 0..M {
                let vn_sh = lane4_shl2(src_sq[b].and(vn_shift_mask));
                let vn_new = vn_sh.xor(src_mul[b]).and(vn_next_mask);
                let u_new = src_sq[b].xor(src_mul[b]).and(u_rem_mask);
                let nxt = vn_new.or(u_new);
                src[b] = lane4_select_vec(m_any_shift, nxt, src[b]);
            }

            // Branchless write-back `(src, dst) -> (p0, p1)`
            for b in 0..M {
                p0[b] = lane4_select_vec(m_shift0, src[b], dst[b]);
                p1[b] = lane4_select_vec(m_shift0, dst[b], src[b]);
            }

            d0 = d0.wrapping_add((shift0 & 1) as u32);
            d1 = d1.wrapping_add((shift1 & 1) as u32);
        }

        // Constant-time select winning generator (`d0 <= d1 ? p0 : p1`), masking dead `u`-slots
        let pick0 = Lane4::splat(ct_le_u32_to_u64(d0, d1));
        let vn_final_mask = lane4_vn_mask(v_len, n_len);
        let mut win = [Lane4::ZERO; M];
        for b in 0..M {
            win[b] = lane4_select_vec(pick0, p0[b], p1[b]).and(vn_final_mask);
        }

        // Constant-time bit-sliced Frobenius left-shift degree normalization (`t` fixed passes on `win`)
        for _ in 0..t {
            let vt = bs_unpack_slot::<M>(&win, 2 * t);
            let shift_mask = Lane4::splat(gf_ct_eq(vt, GF_ZERO));
            bs_sq_const::<M, RED>(&win, &mut prod_buf, &mut src_sq);
            for b in 0..M {
                let shifted = lane4_shl2(src_sq[b]).and(vn_final_mask);
                win[b] = lane4_select_vec(shift_mask, shifted, win[b]);
            }
        }

        // Minimal unpacking of only `(v_poly[min_v..v_len], n_poly[t..n_len])` needed for Ore back-substitution
        let min_v = t.saturating_sub(k_g - 1);
        let mut v_poly = vec![GF_ZERO; v_len];
        for (a, slot) in v_poly.iter_mut().enumerate().skip(min_v) {
            *slot = bs_unpack_slot::<M>(&win, 2 * a);
        }
        let mut n_poly = vec![GF_ZERO; n_len];
        for (b, slot) in n_poly.iter_mut().enumerate().skip(t) {
            *slot = bs_unpack_slot::<M>(&win, 2 * b + 1);
        }

        // Constant-time Ore q-division back-substitution `N = V o M` with division-free `t % M`
        let inv_vt = Gf2mField::<M, RED>::inv_ct(v_poly[t]);
        let mut t_mod_m = t;
        while t_mod_m >= M {
            t_mod_m -= M;
        }
        let inv_frob_shift = if t_mod_m == 0 { 0 } else { M - t_mod_m };
        let mut mu = vec![GF_ZERO; k_g];
        for j in (0..k_g).rev() {
            let mut rhs = n_poly[t + j];
            let max_i = (k_g - 1).min(t + j);
            for (i, &mu_i) in mu.iter().enumerate().take(max_i + 1).skip(j + 1) {
                let a = t + j - i;
                rhs = gf_xor(
                    rhs,
                    Gf2mField::<M, RED>::mul_ct(v_poly[a], Gf2mField::<M, RED>::frobenius_ct(mu_i, a)),
                );
            }
            let mj_pow = Gf2mField::<M, RED>::mul_ct(inv_vt, rhs);
            mu[j] = Gf2mField::<M, RED>::frobenius_ct(mj_pow, inv_frob_shift);
        }
        mu
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shake256::Shake256;

    /// Exact `F_2`-rank of a vector of `GF(2^M)` elements via Gaussian elimination.
    fn exact_f2_rank<const M: usize>(elems: &[GfElem]) -> usize {
        let mut basis: Vec<(usize, GfElem)> = Vec::new();
        for &e in elems {
            let mut v = e;
            for &(piv, b) in &basis {
                if ((v[piv >> 6] >> (piv & 63)) & 1) != 0 {
                    v = gf_xor(v, b);
                }
            }
            let mut hi = None;
            for bit in (0..M).rev() {
                if ((v[bit >> 6] >> (bit & 63)) & 1) != 0 {
                    hi = Some(bit);
                    break;
                }
            }
            if let Some(p) = hi {
                basis.push((p, v));
            }
        }
        basis.len()
    }

    /// Deterministically constructs an error vector of verified EXACT `F_2`-rank `target_rank`.
    fn sample_exact_rank_error<const M: usize, const RED: u64>(
        rng: &mut Shake256,
        n_g: usize,
        target_rank: usize,
    ) -> Vec<GfElem> {
        assert!(target_rank <= M && target_rank <= n_g);
        if target_rank == 0 {
            return vec![GF_ZERO; n_g];
        }
        let mut basis: Vec<GfElem> = Vec::with_capacity(target_rank);
        while basis.len() < target_rank {
            let cand = Gf2mField::<M, RED>::mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            basis.push(cand);
            if exact_f2_rank::<M>(&basis) < basis.len() {
                basis.pop();
            }
        }
        let mut err = vec![GF_ZERO; n_g];
        err[..target_rank].copy_from_slice(&basis[..target_rank]);
        for slot in err.iter_mut().take(n_g).skip(target_rank) {
            let m0 = rng.next_u64();
            let m1 = rng.next_u64();
            let mut e_i = GF_ZERO;
            for (bi, &eb) in basis.iter().enumerate() {
                let bit = if bi < 64 { (m0 >> bi) & 1 } else { (m1 >> (bi - 64)) & 1 };
                if bit != 0 {
                    e_i = gf_xor(e_i, eb);
                }
            }
            *slot = e_i;
        }
        for i in (1..n_g).rev() {
            let j = (rng.next_u64() as usize) % (i + 1);
            err.swap(i, j);
        }
        assert_eq!(exact_f2_rank::<M>(&err), target_rank);
        err
    }

    fn run_exact_rank_boundary_suite<const M: usize, const RED: u64>(n_g: usize, k_g: usize) {
        let mut rng = Shake256::new();
        rng.absorb(b"unified-bitsliced-gab-exact-rank-test");
        rng.absorb(&(M as u32).to_le_bytes());

        let t_max = (n_g - k_g) / 2;
        let gab = GabidulinBitSlicedCt::<M, RED>::new_canonical(n_g, k_g);
        let boundary_ranks = [0, 1, t_max / 2, t_max - 1, t_max];

        // Test BOTH zero message AND random non-zero message at EVERY exact rank `0, 1, t/2, t-1, t`!
        for &r_err in &boundary_ranks {
            for &use_zero_msg in &[true, false] {
                let mu: Vec<GfElem> = if use_zero_msg {
                    vec![GF_ZERO; k_g]
                } else {
                    let mut m: Vec<GfElem> = (0..k_g)
                        .map(|_| Gf2mField::<M, RED>::mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
                        .collect();
                    m[0][0] |= 1;
                    m
                };
                let cw = gab.encode_ct(&mu);
                let err = sample_exact_rank_error::<M, RED>(&mut rng, n_g, r_err);
                assert_eq!(exact_f2_rank::<M>(&err), r_err);
                let rx: Vec<GfElem> = cw.iter().zip(err.iter()).map(|(&a, &b)| gf_xor(a, b)).collect();
                let dec = gab.decode_ct(&rx);
                assert_eq!(
                    dec, mu,
                    "BitSliced Gabidulin failed M={}, exact r_err={}, zero_msg={}",
                    M, r_err, use_zero_msg
                );
            }
        }

        // Exact over-radius boundary `r_err = t + 1`: must NOT panic and must NOT falsely decode to `mu`
        let mut over_rank_mismatches = 0usize;
        for _ in 0..4 {
            let mut mu: Vec<GfElem> = (0..k_g)
                .map(|_| Gf2mField::<M, RED>::mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
                .collect();
            mu[0][0] |= 1;
            let cw = gab.encode_ct(&mu);
            let err_over = sample_exact_rank_error::<M, RED>(&mut rng, n_g, t_max + 1);
            assert_eq!(exact_f2_rank::<M>(&err_over), t_max + 1);
            let rx: Vec<GfElem> = cw.iter().zip(err_over.iter()).map(|(&a, &b)| gf_xor(a, b)).collect();
            if gab.decode_ct(&rx) != mu {
                over_rank_mismatches += 1;
            }
        }
        assert_eq!(
            over_rank_mismatches, 4,
            "Over-radius rank t+1 errors unexpectedly decoded to original message for M={}",
            M
        );
    }

    #[test]
    fn test_bitsliced_gabidulin_m31_m151_m173_all_boundary_ranks() {
        run_exact_rank_boundary_suite::<31, 0x9>(30, 9);
        run_exact_rank_boundary_suite::<151, 0x9>(150, 2);
        run_exact_rank_boundary_suite::<173, 0x125>(168, 2);
    }

    #[test]
    fn test_fast_paths_and_masks_differential_vs_generic() {
        let mut rng = Shake256::new();
        rng.absorb(b"unified-bitsliced-gab-diff-test");

        // 1. Differential test: `bs_reduce_const::<151, 0x9>` and `bs_sq_const::<151, 0x9>` vs generic
        let mut prod_fast = [Lane4::ZERO; 301];
        let mut prod_gen = [Lane4::ZERO; 301];
        let mut out_fast = [Lane4::ZERO; 151];
        let mut out_gen = [Lane4::ZERO; 151];
        let mut planes = [Lane4::ZERO; 151];
        let mut sq_prod = [Lane4::ZERO; 301];

        for trial in 0..16 {
            for slot in &mut prod_fast {
                *slot = Lane4([rng.next_u64(), rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            }
            prod_gen.copy_from_slice(&prod_fast);
            bs_reduce_const::<151, 0x9>(&mut prod_fast, &mut out_fast);
            bs_reduce_generic::<151, 0x9>(&mut prod_gen, &mut out_gen);
            assert_eq!(out_fast, out_gen, "bs_reduce fast-vs-generic mismatch at trial {}", trial);

            for slot in &mut planes {
                *slot = Lane4([rng.next_u64(), rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            }
            // Deliberately seed `out_fast` with non-zero garbage on odd trials to test overwrite soundness
            if trial % 2 == 1 {
                out_fast.fill(Lane4([u64::MAX; 4]));
            }
            bs_sq_const::<151, 0x9>(&planes, &mut sq_prod, &mut out_fast);
            bs_sq_generic::<151, 0x9>(&planes, &mut sq_prod, &mut out_gen);
            assert_eq!(out_fast, out_gen, "bs_sq fast-vs-generic mismatch at trial {}", trial);
        }

        // 2. Differential test: zero-spill `karat10_arr`, in-place `karat160_arr` & `karat192_arr` vs generic
        let mut scratch = vec![Lane4::ZERO; 8 * 192];
        let mut a192 = [Lane4::ZERO; 192];
        let mut b192 = [0u64; 192];
        for (a_slot, b_slot) in a192.iter_mut().zip(b192.iter_mut()) {
            *a_slot = Lane4([rng.next_u64(), rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            *b_slot = 0u64.wrapping_sub(rng.next_u64() & 1);
        }

        let mut out19_fast = [Lane4::ZERO; 19];
        let mut out19_gen = [Lane4::ZERO; 19];
        karat10_arr(a192[..10].try_into().unwrap(), b192[..10].try_into().unwrap(), &mut out19_fast);
        bs_poly_mul_karatsuba_xor(&a192[..10], &b192[..10], &mut out19_gen, &mut scratch);
        assert_eq!(out19_fast, out19_gen);

        let mut out319_fast = [Lane4::ZERO; 319];
        let mut out319_gen = [Lane4::ZERO; 319];
        karat160_arr(
            a192[..160].try_into().unwrap(),
            b192[..160].try_into().unwrap(),
            &mut out319_fast,
            &mut scratch,
        );
        bs_poly_mul_karatsuba_xor(&a192[..160], &b192[..160], &mut out319_gen, &mut scratch);
        assert_eq!(out319_fast, out319_gen);

        let mut out383_fast = [Lane4::ZERO; 383];
        let mut out383_gen = [Lane4::ZERO; 383];
        karat192_arr(&a192, &b192, &mut out383_fast, &mut scratch);
        bs_poly_mul_karatsuba_xor(&a192, &b192, &mut out383_gen, &mut scratch);
        assert_eq!(out383_fast, out383_gen);

        // 3. Differential test: O(1) `lane4_range_mask` & `lane4_vn_mask` vs scalar slot loops
        for &(lo, hi) in &[(0, 0), (0, 64), (64, 128), (1, 129), (87, 256), (0, 256)] {
            let mut exp = [0u64; 4];
            for idx in lo..hi {
                exp[idx >> 6] |= 1u64 << (idx & 63);
            }
            assert_eq!(lane4_range_mask(lo, hi), Lane4(exp));
        }
        for &(vc, nc) in &[(0, 0), (1, 1), (32, 33), (75, 76), (84, 85), (128, 128)] {
            let mut exp = [0u64; 4];
            for a in 0..vc {
                let s = 2 * a;
                exp[s >> 6] |= 1u64 << (s & 63);
            }
            for b in 0..nc {
                let s = 2 * b + 1;
                exp[s >> 6] |= 1u64 << (s & 63);
            }
            assert_eq!(lane4_vn_mask(vc, nc), Lane4(exp));
        }
    }

    #[test]
    #[should_panic(expected = "2*k_g + 3*t_rank < 255")]
    fn test_s3_a9_rejects_keep_mask_boundary_255() {
        // M=173, N=169, K=3, t=83 -> 2*3 + 3*83 = 255: hits keep_mask / u_off + i boundary!
        let _ = GabidulinBitSlicedCt::<173, 0x125>::new_canonical(169, 3);
    }

    #[test]
    fn test_s3_a9_deployed_168_2_and_boundary_254_pass() {
        // Deployed [168, 2] has 2*2 + 3*83 = 253 < 255; [169, 1] has 2*1 + 3*84 = 254 < 255.
        let gab168 = GabidulinBitSlicedCt::<173, 0x125>::new_canonical(168, 2);
        assert_eq!(gab168.t_rank, 83);
        let gab169_1 = GabidulinBitSlicedCt::<173, 0x125>::new_canonical(169, 1);
        assert_eq!(gab169_1.t_rank, 84);
        run_exact_rank_boundary_suite::<173, 0x125>(168, 2);
    }
}
