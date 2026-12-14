//! Constant-Time, Table-Free, `#![no_std]` + `alloc` Finite Field Engines (`#![forbid(unsafe_code)]`):
//!   1. `const`-generic `Gf2mField<const M: usize, const RED: u64>` (`2 <= M <= 192`, e.g.,
//!      `m=31/0x9`, `m=151/0x9` trinomial, `m=173/0x125` pentanomial) with SWAR Karatsuba `mul_ct`,
//!      bit-interleaving `sq_ct`, and Itoh-Tsujii `inv_ct`.
//!   2. Native Constant-Time Tower `GF(2^136) = GF(2^8)[Y] / (Y^17 + Y + 0x02)` (`Gf136`)
//!      powered by table-free branchless 16-way `u128`-SWAR AES-`GF(2^8)` (`0x11B`) arithmetic.

use alloc::vec;
use alloc::vec::Vec;

use crate::ct::{ct_barrier_u128, ct_barrier_u64, ct_barrier_u8, ct_bit_to_mask_u8, ct_eq_u64, ct_select_u64};

pub type GfElem = [u64; 3];

pub const GF_ZERO: GfElem = [0, 0, 0];
pub const GF_ONE: GfElem = [1, 0, 0];

#[inline(always)]
pub fn gf_ct_eq(a: GfElem, b: GfElem) -> u64 {
    let fold = (a[0] ^ b[0]) | (a[1] ^ b[1]) | (a[2] ^ b[2]);
    ct_eq_u64(fold, 0)
}

#[inline(always)]
pub fn gf_ct_nz(a: GfElem) -> u64 {
    !gf_ct_eq(a, GF_ZERO)
}

#[inline(always)]
pub fn gf_ct_select(mask: u64, if_true: GfElem, if_false: GfElem) -> GfElem {
    [
        ct_select_u64(mask, if_true[0], if_false[0]),
        ct_select_u64(mask, if_true[1], if_false[1]),
        ct_select_u64(mask, if_true[2], if_false[2]),
    ]
}

#[inline(always)]
pub fn gf_and_mask(a: GfElem, mask: u64) -> GfElem {
    let m = ct_barrier_u64(mask);
    [a[0] & m, a[1] & m, a[2] & m]
}

#[inline(always)]
pub fn gf_xor(a: GfElem, b: GfElem) -> GfElem {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]]
}

// ============================================================================
// 1. SWAR Carryless Multiplication & Bit-Interleaving Squaring (0 Tables!)
// ============================================================================

const M32: u64 = 0x1111_1111;
const M64: u64 = 0x1111_1111_1111_1111;

#[derive(Clone, Copy)]
pub struct Sw32Plan {
    y0: u64,
    y1: u64,
    y2: u64,
    y3: u64,
}

impl Sw32Plan {
    #[inline(always)]
    pub const fn new(y: u32) -> Self {
        let yb = y as u64;
        Self {
            y0: yb & M32,
            y1: (yb >> 1) & M32,
            y2: (yb >> 2) & M32,
            y3: (yb >> 3) & M32,
        }
    }

    #[inline(always)]
    pub fn clmul(self, x: u32) -> u64 {
        let xb = x as u64;
        let x0 = xb & M32;
        let x1 = (xb >> 1) & M32;
        let x2 = (xb >> 2) & M32;
        let x3 = (xb >> 3) & M32;

        let z0 = ((x0.wrapping_mul(self.y0)) & M64)
            ^ (((x1.wrapping_mul(self.y3)) & M64) << 4)
            ^ (((x2.wrapping_mul(self.y2)) & M64) << 4)
            ^ (((x3.wrapping_mul(self.y1)) & M64) << 4);

        let z1 = ((x0.wrapping_mul(self.y1)) & M64)
            ^ ((x1.wrapping_mul(self.y0)) & M64)
            ^ (((x2.wrapping_mul(self.y3)) & M64) << 4)
            ^ (((x3.wrapping_mul(self.y2)) & M64) << 4);

        let z2 = ((x0.wrapping_mul(self.y2)) & M64)
            ^ ((x1.wrapping_mul(self.y1)) & M64)
            ^ ((x2.wrapping_mul(self.y0)) & M64)
            ^ (((x3.wrapping_mul(self.y3)) & M64) << 4);

        let z3 = ((x0.wrapping_mul(self.y3)) & M64)
            ^ ((x1.wrapping_mul(self.y2)) & M64)
            ^ ((x2.wrapping_mul(self.y1)) & M64)
            ^ ((x3.wrapping_mul(self.y0)) & M64);

        z0 ^ (z1 << 1) ^ (z2 << 2) ^ (z3 << 3)
    }
}

#[derive(Clone, Copy)]
pub struct Sw64Plan {
    lo: Sw32Plan,
    hi: Sw32Plan,
    sum: Sw32Plan,
}

impl Sw64Plan {
    #[inline(always)]
    pub const fn new(b: u64) -> Self {
        let b_lo = b as u32;
        let b_hi = (b >> 32) as u32;
        Self {
            lo: Sw32Plan::new(b_lo),
            hi: Sw32Plan::new(b_hi),
            sum: Sw32Plan::new(b_lo ^ b_hi),
        }
    }

    #[inline(always)]
    pub fn clmul(self, a: u64) -> u128 {
        let a_lo = a as u32;
        let a_hi = (a >> 32) as u32;
        let z0 = self.lo.clmul(a_lo);
        let z2 = self.hi.clmul(a_hi);
        let z1 = self.sum.clmul(a_lo ^ a_hi) ^ z0 ^ z2;
        (z0 as u128) ^ ((z1 as u128) << 32) ^ ((z2 as u128) << 64)
    }
}

#[derive(Clone, Copy)]
pub struct GfScalarPlan {
    pub p0: Sw64Plan,
    pub p1: Sw64Plan,
    pub p2: Sw64Plan,
    pub p01: Sw64Plan,
    pub p02: Sw64Plan,
    pub p12: Sw64Plan,
}

impl GfScalarPlan {
    #[inline(always)]
    pub const fn new(b: GfElem) -> Self {
        Self {
            p0: Sw64Plan::new(b[0]),
            p1: Sw64Plan::new(b[1]),
            p2: Sw64Plan::new(b[2]),
            p01: Sw64Plan::new(b[0] ^ b[1]),
            p02: Sw64Plan::new(b[0] ^ b[2]),
            p12: Sw64Plan::new(b[1] ^ b[2]),
        }
    }

    #[inline(always)]
    pub fn clmul192(&self, a: GfElem) -> [u64; 6] {
        let p00 = self.p0.clmul(a[0]);
        let p11 = self.p1.clmul(a[1]);
        let p22 = self.p2.clmul(a[2]);

        let p01 = self.p01.clmul(a[0] ^ a[1]) ^ p00 ^ p11;
        let p02 = self.p02.clmul(a[0] ^ a[2]) ^ p00 ^ p22 ^ p11;
        let p12 = self.p12.clmul(a[1] ^ a[2]) ^ p11 ^ p22;

        let w0 = p00 as u64;
        let w1 = ((p00 >> 64) as u64) ^ (p01 as u64);
        let w2 = ((p01 >> 64) as u64) ^ (p02 as u64);
        let w3 = ((p02 >> 64) as u64) ^ (p12 as u64);
        let w4 = ((p12 >> 64) as u64) ^ (p22 as u64);
        let w5 = (p22 >> 64) as u64;
        [w0, w1, w2, w3, w4, w5]
    }

    #[inline(always)]
    pub fn clmul160(&self, a: GfElem) -> [u64; 6] {
        let p00 = self.p0.clmul(a[0]);
        let p11 = self.p1.clmul(a[1]);
        let p22 = self.p2.lo.clmul(a[2] as u32) as u128;

        let p01 = self.p01.clmul(a[0] ^ a[1]) ^ p00 ^ p11;
        let p02 = self.p02.clmul(a[0] ^ a[2]) ^ p00 ^ p22 ^ p11;
        let p12 = self.p12.clmul(a[1] ^ a[2]) ^ p11 ^ p22;

        let w0 = p00 as u64;
        let w1 = ((p00 >> 64) as u64) ^ (p01 as u64);
        let w2 = ((p01 >> 64) as u64) ^ (p02 as u64);
        let w3 = ((p02 >> 64) as u64) ^ (p12 as u64);
        let w4 = ((p12 >> 64) as u64) ^ (p22 as u64);
        [w0, w1, w2, w3, w4, 0]
    }
}

#[inline(always)]
pub fn spread_u32_to_u64(x: u32) -> u64 {
    let mut v = x as u64;
    v = (v | (v << 16)) & 0x0000_FFFF_0000_FFFF;
    v = (v | (v << 8)) & 0x00FF_00FF_00FF_00FF;
    v = (v | (v << 4)) & 0x0F0F_0F0F_0F0F_0F0F;
    v = (v | (v << 2)) & 0x3333_3333_3333_3333;
    v = (v | (v << 1)) & 0x5555_5555_5555_5555;
    v
}

#[inline(always)]
fn spread_4xu32_to_u64(xs: [u32; 4]) -> [u64; 4] {
    let mut v = [xs[0] as u64, xs[1] as u64, xs[2] as u64, xs[3] as u64];
    for x in &mut v {
        *x = (*x | (*x << 16)) & 0x0000_FFFF_0000_FFFF;
    }
    for x in &mut v {
        *x = (*x | (*x << 8)) & 0x00FF_00FF_00FF_00FF;
    }
    for x in &mut v {
        *x = (*x | (*x << 4)) & 0x0F0F_0F0F_0F0F_0F0F;
    }
    for x in &mut v {
        *x = (*x | (*x << 2)) & 0x3333_3333_3333_3333;
    }
    for x in &mut v {
        *x = (*x | (*x << 1)) & 0x5555_5555_5555_5555;
    }
    v
}

// ============================================================================
// 2. Const-Generic `Gf2mField<const M: usize, const RED: u64>`
// ============================================================================

#[inline(always)]
pub const fn elem_mask_const(m: usize) -> GfElem {
    if m <= 64 {
        let m0 = if m == 64 { u64::MAX } else { (1u64 << m) - 1 };
        [m0, 0, 0]
    } else if m <= 128 {
        let m1 = if m == 128 { u64::MAX } else { (1u64 << (m - 64)) - 1 };
        [u64::MAX, m1, 0]
    } else {
        let m2 = if m == 192 { u64::MAX } else { (1u64 << (m - 128)) - 1 };
        [u64::MAX, u64::MAX, m2]
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Gf2mField<const M: usize, const RED: u64>;

impl<const M: usize, const RED: u64> Gf2mField<M, RED> {
    pub const ELEM_MASK: GfElem = elem_mask_const(M);
    pub const ELEM_BYTES: usize = M.div_ceil(8);

    #[inline(always)]
    pub const fn new() -> Self {
        Self
    }

    #[inline(always)]
    pub const fn mask_elem(a: GfElem) -> GfElem {
        [
            a[0] & Self::ELEM_MASK[0],
            a[1] & Self::ELEM_MASK[1],
            a[2] & Self::ELEM_MASK[2],
        ]
    }

    #[inline(always)]
    pub const fn prepare_scalar(b: GfElem) -> GfScalarPlan {
        GfScalarPlan::new(Self::mask_elem(b))
    }

    #[inline(always)]
    fn sparse_mul_u64(v: u64) -> u128 {
        let v128 = v as u128;
        let mut out = 0u128;
        let mut r = RED;
        while r != 0 {
            let tz = r.trailing_zeros();
            out ^= v128 << tz;
            r &= r - 1;
        }
        out
    }

    #[inline(always)]
    fn sparse_mul_192(h: GfElem) -> [u64; 4] {
        let mut out = [0u64; 4];
        let mut r = RED;
        while r != 0 {
            let s = r.trailing_zeros();
            if s == 0 {
                out[0] ^= h[0];
                out[1] ^= h[1];
                out[2] ^= h[2];
            } else {
                let inv = 64 - s;
                out[0] ^= h[0] << s;
                out[1] ^= (h[1] << s) | (h[0] >> inv);
                out[2] ^= (h[2] << s) | (h[1] >> inv);
                out[3] ^= h[2] >> inv;
            }
            r &= r - 1;
        }
        out
    }

    #[inline(always)]
    pub fn reduce_64(prod: u128) -> GfElem {
        let m0 = Self::ELEM_MASK[0];
        let lo = (prod as u64) & m0;
        let hi = if M == 64 { (prod >> 64) as u64 } else { (prod >> M) as u64 };
        let t1 = Self::sparse_mul_u64(hi);
        let t1_lo = (t1 as u64) & m0;
        let t1_hi = if M == 64 { (t1 >> 64) as u64 } else { (t1 >> M) as u64 };
        let t2 = Self::sparse_mul_u64(t1_hi) as u64;
        [(lo ^ t1_lo ^ t2) & m0, 0, 0]
    }

    #[inline(always)]
    pub fn reduce_128(p_lo: u128, p_hi: u128) -> GfElem {
        let mask128 = (Self::ELEM_MASK[0] as u128) | ((Self::ELEM_MASK[1] as u128) << 64);
        let hi128 = if M == 128 {
            p_hi
        } else {
            (p_lo >> M) | (p_hi << (128 - M))
        };
        let lo128 = p_lo & mask128;
        let t1_a = Self::sparse_mul_u64(hi128 as u64);
        let t1_b = Self::sparse_mul_u64((hi128 >> 64) as u64);
        let t1_lo128 = t1_a ^ (t1_b << 64);
        let t1_hi128 = t1_b >> 64;
        let t1_rem = t1_lo128 & mask128;
        let t1_over = if M == 128 {
            t1_hi128 as u64
        } else {
            ((t1_lo128 >> M) | (t1_hi128 << (128 - M))) as u64
        };
        let t2 = Self::sparse_mul_u64(t1_over);
        let res = (lo128 ^ t1_rem ^ t2) & mask128;
        [res as u64, (res >> 64) as u64, 0]
    }

    #[inline(always)]
    pub fn reduce_192(prod: [u64; 6]) -> GfElem {
        let lo = [
            prod[0] & Self::ELEM_MASK[0],
            prod[1] & Self::ELEM_MASK[1],
            prod[2] & Self::ELEM_MASK[2],
        ];
        let hi = if M == 192 {
            [prod[3], prod[4], prod[5]]
        } else {
            let s = M - 128;
            let inv_s = 64 - s;
            [
                (prod[2] >> s) | (prod[3] << inv_s),
                (prod[3] >> s) | (prod[4] << inv_s),
                (prod[4] >> s) | (prod[5] << inv_s),
            ]
        };

        if M == 151 && RED == 0x9 {
            let t0 = hi[0] ^ (hi[0] << 3);
            let t1 = hi[1] ^ ((hi[1] << 3) | (hi[0] >> 61));
            let t2 = hi[2] ^ ((hi[2] << 3) | (hi[1] >> 61));
            let t3 = hi[2] >> 61;
            let over = (t2 >> 23) | (t3 << 41);
            let f0 = over ^ (over << 3);
            let f1 = over >> 61;
            return [lo[0] ^ t0 ^ f0, lo[1] ^ t1 ^ f1, (lo[2] ^ t2) & Self::ELEM_MASK[2]];
        }
        if M == 173 && RED == 0x125 {
            let t0 = hi[0] ^ (hi[0] << 2) ^ (hi[0] << 5) ^ (hi[0] << 8);
            let t1 = hi[1]
                ^ ((hi[1] << 2) | (hi[0] >> 62))
                ^ ((hi[1] << 5) | (hi[0] >> 59))
                ^ ((hi[1] << 8) | (hi[0] >> 56));
            let t2 = hi[2]
                ^ ((hi[2] << 2) | (hi[1] >> 62))
                ^ ((hi[2] << 5) | (hi[1] >> 59))
                ^ ((hi[2] << 8) | (hi[1] >> 56));
            let t3 = (hi[2] >> 62) ^ (hi[2] >> 59) ^ (hi[2] >> 56);
            let over = (t2 >> 45) | (t3 << 19);
            let f0 = over ^ (over << 2) ^ (over << 5) ^ (over << 8);
            let f1 = (over >> 62) ^ (over >> 59) ^ (over >> 56);
            return [lo[0] ^ t0 ^ f0, lo[1] ^ t1 ^ f1, (lo[2] ^ t2) & Self::ELEM_MASK[2]];
        }

        let t1 = Self::sparse_mul_192(hi);
        let t1_lo = [
            t1[0] & Self::ELEM_MASK[0],
            t1[1] & Self::ELEM_MASK[1],
            t1[2] & Self::ELEM_MASK[2],
        ];
        let over64 = if M == 192 {
            t1[3]
        } else {
            let s = M - 128;
            (t1[2] >> s) | (t1[3] << (64 - s))
        };
        let t2 = Self::sparse_mul_u64(over64);
        [
            (lo[0] ^ t1_lo[0] ^ (t2 as u64)) & Self::ELEM_MASK[0],
            (lo[1] ^ t1_lo[1] ^ ((t2 >> 64) as u64)) & Self::ELEM_MASK[1],
            (lo[2] ^ t1_lo[2]) & Self::ELEM_MASK[2],
        ]
    }

    #[inline(always)]
    pub fn mul_with_plan_ct(a: GfElem, plan: &GfScalarPlan) -> GfElem {
        let a = Self::mask_elem(a);
        if M <= 64 {
            Self::reduce_64(plan.p0.clmul(a[0]))
        } else if M <= 128 {
            let z0 = plan.p0.clmul(a[0]);
            let z2 = plan.p1.clmul(a[1]);
            let z1 = plan.p01.clmul(a[0] ^ a[1]) ^ z0 ^ z2;
            Self::reduce_128(z0 ^ (z1 << 64), z2 ^ (z1 >> 64))
        } else if M <= 160 {
            Self::reduce_192(plan.clmul160(a))
        } else {
            Self::reduce_192(plan.clmul192(a))
        }
    }

    #[inline(always)]
    pub fn mul_ct(a: GfElem, b: GfElem) -> GfElem {
        let plan = Self::prepare_scalar(b);
        Self::mul_with_plan_ct(a, &plan)
    }

    #[inline(always)]
    pub fn sq_ct(a: GfElem) -> GfElem {
        let a = Self::mask_elem(a);
        if M <= 64 {
            let lo = spread_u32_to_u64(a[0] as u32);
            let hi = spread_u32_to_u64((a[0] >> 32) as u32);
            Self::reduce_64((lo as u128) | ((hi as u128) << 64))
        } else if M <= 128 {
            let w0 = spread_u32_to_u64(a[0] as u32);
            let w1 = spread_u32_to_u64((a[0] >> 32) as u32);
            let w2 = spread_u32_to_u64(a[1] as u32);
            let w3 = spread_u32_to_u64((a[1] >> 32) as u32);
            Self::reduce_128(
                (w0 as u128) | ((w1 as u128) << 64),
                (w2 as u128) | ((w3 as u128) << 64),
            )
        } else if M <= 160 {
            let s4 = spread_4xu32_to_u64([
                a[0] as u32,
                (a[0] >> 32) as u32,
                a[1] as u32,
                (a[1] >> 32) as u32,
            ]);
            let prod = [s4[0], s4[1], s4[2], s4[3], spread_u32_to_u64(a[2] as u32), 0];
            Self::reduce_192(prod)
        } else {
            let prod = [
                spread_u32_to_u64(a[0] as u32),
                spread_u32_to_u64((a[0] >> 32) as u32),
                spread_u32_to_u64(a[1] as u32),
                spread_u32_to_u64((a[1] >> 32) as u32),
                spread_u32_to_u64(a[2] as u32),
                spread_u32_to_u64((a[2] >> 32) as u32),
            ];
            Self::reduce_192(prod)
        }
    }

    #[inline]
    pub fn frobenius_ct(a: GfElem, k_exp: usize) -> GfElem {
        let mut k = k_exp;
        while k >= M {
            k -= M;
        }
        let mut cur = Self::mask_elem(a);
        for _ in 0..k {
            cur = Self::sq_ct(cur);
        }
        cur
    }

    pub fn inv_ct(a: GfElem) -> GfElem {
        let a = Self::mask_elem(a);
        let exp = M - 1;
        let top_bit = (usize::BITS - 1 - exp.leading_zeros()) as usize;

        let mut acc = a;
        let mut cur_k = 1usize;

        for bit_pos in (0..top_bit).rev() {
            let shifted = Self::frobenius_ct(acc, cur_k);
            acc = Self::mul_ct(shifted, acc);
            cur_k <<= 1;

            if ((exp >> bit_pos) & 1) != 0 {
                let sq = Self::sq_ct(acc);
                acc = Self::mul_ct(sq, a);
                cur_k += 1;
            }
        }
        debug_assert_eq!(cur_k, exp);
        Self::sq_ct(acc)
    }

    pub fn pack_bitstream(elems: &[GfElem]) -> Vec<u8> {
        let total_bits = elems.len() * M;
        let mut out = vec![0u8; total_bits.div_ceil(8)];
        let mut bit_pos = 0usize;
        for &el in elems {
            let v = Self::mask_elem(el);
            let mut rem = M;
            let mut limb_idx = 0usize;
            while rem > 0 {
                let take = rem.min(64);
                let mut chunk = v[limb_idx];
                if take < 64 {
                    chunk &= (1u64 << take) - 1;
                }
                let byte_off = bit_pos >> 3;
                let bit_off = bit_pos & 7;
                let shifted = (chunk as u128) << bit_off;
                let n_wr = ((bit_off + take + 7) >> 3).min(out.len() - byte_off);
                let bytes = shifted.to_le_bytes();
                for j in 0..n_wr {
                    out[byte_off + j] |= bytes[j];
                }
                bit_pos += take;
                rem -= take;
                limb_idx += 1;
            }
        }
        out
    }

    pub fn unpack_bitstream_checked(bytes: &[u8], count: usize) -> Option<Vec<GfElem>> {
        let total_bits = count * M;
        let expected_bytes = total_bits.div_ceil(8);
        if bytes.len() != expected_bytes {
            return None;
        }
        let rem = total_bits & 7;
        if rem != 0 {
            let spare_mask = !((1u8 << rem) - 1);
            if (bytes[expected_bytes - 1] & spare_mask) != 0 {
                return None;
            }
        }
        Some(Self::unpack_bitstream_unchecked(bytes, count))
    }

    pub fn unpack_bitstream_unchecked(bytes: &[u8], count: usize) -> Vec<GfElem> {
        let total_bits = count * M;
        assert!(bytes.len() * 8 >= total_bits);
        let mut out = vec![GF_ZERO; count];
        let mut bit_pos = 0usize;
        for el in &mut out {
            let mut v = GF_ZERO;
            let mut rem = M;
            let mut limb_idx = 0usize;
            while rem > 0 {
                let take = rem.min(64);
                let byte_off = bit_pos >> 3;
                let bit_off = bit_pos & 7;
                let n_rd = ((bit_off + take + 7) >> 3).min(bytes.len() - byte_off);
                let mut tmp = [0u8; 16];
                tmp[..n_rd].copy_from_slice(&bytes[byte_off..byte_off + n_rd]);
                let raw = (u128::from_le_bytes(tmp) >> bit_off) as u64;
                let masked = if take == 64 { raw } else { raw & ((1u64 << take) - 1) };
                v[limb_idx] = masked;
                bit_pos += take;
                rem -= take;
                limb_idx += 1;
            }
            *el = v;
        }
        out
    }
}

// ============================================================================
// 3. Native Constant-Time Tower `GF(2^136) = GF(2^8)[Y] / (Y^17 + Y + 0x02)`
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Gf136 {
    pub lo: u128,
    pub top: u8,
}

pub const GF136_ZERO: Gf136 = Gf136 { lo: 0, top: 0 };

#[inline(always)]
pub const fn aes_xtime_u128(v: u128) -> u128 {
    let hi = (v & 0x8080_8080_8080_8080_8080_8080_8080_8080u128) >> 7;
    let sh = (v << 1) & 0xFEFE_FEFE_FEFE_FEFE_FEFE_FEFE_FEFE_FEFEu128;
    sh ^ hi.wrapping_mul(0x1B)
}

#[inline(always)]
pub const fn aes_xtime_u8(v: u8) -> u8 {
    let hi = v >> 7;
    (v << 1) ^ hi.wrapping_mul(0x1B)
}

#[inline(always)]
pub const fn gf136_aes_xtime(a: Gf136) -> Gf136 {
    Gf136 {
        lo: aes_xtime_u128(a.lo),
        top: aes_xtime_u8(a.top),
    }
}

#[inline(always)]
pub fn gf136_scale_aes_ct(a: Gf136, s: u8) -> Gf136 {
    let mut cur_lo = a.lo;
    let mut cur_top = a.top;
    let mut acc_lo = 0u128;
    let mut acc_top = 0u8;
    for bit in 0..8 {
        let m8 = ct_bit_to_mask_u8((s >> bit) & 1);
        let m128 = ct_barrier_u128(0u128.wrapping_sub(((s >> bit) & 1) as u128));
        acc_lo ^= cur_lo & m128;
        acc_top ^= cur_top & m8;
        cur_lo = aes_xtime_u128(cur_lo);
        cur_top = aes_xtime_u8(cur_top);
    }
    Gf136 {
        lo: acc_lo,
        top: acc_top,
    }
}

#[inline(always)]
pub const fn gf136_mul_by_y(a: Gf136) -> Gf136 {
    let c16 = a.top;
    let next_top = (a.lo >> 120) as u8;
    let shifted_lo = a.lo << 8;
    let fold = ((c16 as u128) << 8) ^ (aes_xtime_u8(c16) as u128);
    Gf136 {
        lo: shifted_lo ^ fold,
        top: next_top,
    }
}

impl Gf136 {
    #[inline(always)]
    pub fn from_bytes(b: &[u8; 17]) -> Self {
        let mut lo_b = [0u8; 16];
        lo_b.copy_from_slice(&b[0..16]);
        Self {
            lo: u128::from_le_bytes(lo_b),
            top: b[16],
        }
    }

    #[inline(always)]
    pub fn from_slice_le(b: &[u8]) -> Self {
        let mut arr = [0u8; 17];
        let n = b.len().min(17);
        arr[..n].copy_from_slice(&b[..n]);
        Self::from_bytes(&arr)
    }

    #[inline(always)]
    pub fn to_bytes(self) -> [u8; 17] {
        let mut out = [0u8; 17];
        out[0..16].copy_from_slice(&self.lo.to_le_bytes());
        out[16] = self.top;
        out
    }

    #[inline(always)]
    pub const fn xor(self, rhs: Self) -> Self {
        Self {
            lo: self.lo ^ rhs.lo,
            top: self.top ^ rhs.top,
        }
    }

    #[inline(always)]
    pub fn and_mask_u8(self, mask: u8) -> Self {
        let m8 = ct_barrier_u8(mask);
        let m128 = ct_barrier_u128(0u128.wrapping_sub((m8 & 1) as u128));
        Self {
            lo: self.lo & m128,
            top: self.top & m8,
        }
    }

    #[inline(always)]
    pub const fn byte_at(self, idx: usize) -> u8 {
        if idx < 16 {
            ((self.lo >> (8 * idx)) & 0xFF) as u8
        } else {
            self.top
        }
    }
}

#[inline]
pub fn gf136_mul_bounded_ct<const ACTIVE_B: usize>(a: Gf136, b: Gf136) -> Gf136 {
    let mut acc = gf136_scale_aes_ct(a, b.byte_at(ACTIVE_B - 1));
    let mut j = ACTIVE_B - 1;
    while j > 0 {
        j -= 1;
        acc = gf136_mul_by_y(acc).xor(gf136_scale_aes_ct(a, b.byte_at(j)));
    }
    acc
}

/// Constant-time `GF(2^136)` multiplication with PUBLICLY known byte-width `active_b` (`1..=17`) of `b`.
#[inline]
pub fn gf136_mul_active_ct(a: Gf136, b: Gf136, active_b: usize) -> Gf136 {
    match active_b {
        4 => gf136_mul_bounded_ct::<4>(a, b),
        15 => gf136_mul_bounded_ct::<15>(a, b),
        16 => gf136_mul_bounded_ct::<16>(a, b),
        17 => gf136_mul_bounded_ct::<17>(a, b),
        _ => {
            debug_assert!((1..=17).contains(&active_b));
            let mut acc = gf136_scale_aes_ct(a, b.byte_at(active_b - 1));
            let mut j = active_b - 1;
            while j > 0 {
                j -= 1;
                acc = gf136_mul_by_y(acc).xor(gf136_scale_aes_ct(a, b.byte_at(j)));
            }
            acc
        }
    }
}

#[inline]
pub fn gf136_mul_ct(a: Gf136, b: Gf136) -> Gf136 {
    gf136_mul_bounded_ct::<17>(a, b)
}

/// Exact constant-time `sum_{g=0..135} B_g * tags[g]` in `GF(2^136)`, where `B_g = (1 << g)` little-endian.
#[inline]
pub fn tag_bits136_to_gf136_ct(tags: &[Gf136]) -> Gf136 {
    assert_eq!(tags.len(), 136);
    let mut acc = GF136_ZERO;
    for q in (0..17).rev() {
        let mut row = GF136_ZERO;
        for r in (0..8).rev() {
            row = gf136_aes_xtime(row).xor(tags[8 * q + r]);
        }
        acc = gf136_mul_by_y(acc).xor(row);
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shake256::Shake256;

    #[test]
    fn test_gf2m_and_gf136_basis_folding() {
        let mut rng = Shake256::new();
        rng.absorb(b"p6-gf-ct-test");

        type F151 = Gf2mField<151, 0x9>;
        for _ in 0..20 {
            let a = F151::mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            let b = F151::mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            assert_eq!(F151::sq_ct(a), F151::mul_ct(a, a));
            assert_eq!(F151::mul_ct(a, b), F151::mul_ct(b, a));
            if a != GF_ZERO {
                assert_eq!(F151::mul_ct(a, F151::inv_ct(a)), GF_ONE);
            }
        }

        // Verify `tag_bits136_to_gf136_ct` matches explicit sum of `gf136_mul_ct(B_g, tags[g])`!
        let mut tags = [GF136_ZERO; 136];
        for t in &mut tags {
            let mut b = [0u8; 17];
            rng.squeeze(&mut b);
            *t = Gf136::from_bytes(&b);
        }
        let fast = tag_bits136_to_gf136_ct(&tags);
        let mut slow = GF136_ZERO;
        for (g, &tg) in tags.iter().enumerate() {
            let mut bg = [0u8; 17];
            bg[g >> 3] = 1u8 << (g & 7);
            slow = slow.xor(gf136_mul_ct(Gf136::from_bytes(&bg), tg));
        }
        assert_eq!(fast, slow);
    }
}
