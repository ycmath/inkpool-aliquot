//! Constant-time, table-free, zero-dependency `F_{2^m}` binary extension field arithmetic
//! upgraded to `GfElem192([u64; 3])` supporting ALL degrees `2 <= m <= 192` (including hardened
//! `m = 163`, `m = 179`, `m = 191` post-Bardet-2020 rank-metric fields!).
//!
//! Architecture:
//!   1. `clmul32_swar_ct` / `clmul64_swar_ct` / `clmul192_swar_ct`: 100% branchless, loop-free
//!      4-stride SWAR + 3-limb Karatsuba carryless multiplication in pure safe Rust (`0` tables!).
//!   2. `Gf2mField`: General constant-time `F_{2^m}` (`2 <= m <= 192`) with fast constant-time
//!      SWAR polynomial folding when `poly_lo` fits in `u64` and `2 * deg(poly_lo) < m`,
//!      precomputed public Frobenius bit-maps (`z -> z^{2^k}`), and `O(log m)` Itoh-Tsujii inversion!
//!   3. VOLE extension field helpers (`F_{2^128}` `0x87`, AES-`F_{2^8}` `0x11B`, and `F_{2^136}`).

use crate::ct::{ct_barrier_u64, ct_barrier_u8, ct_eq_u64, ct_select_u64};

/// 192-bit binary polynomial / field element (`[lo, mid, hi]` little-endian `u64` limbs).
pub type GfElem = [u64; 3];

pub const GF_ZERO: GfElem = [0, 0, 0];
pub const GF_ONE: GfElem = [1, 0, 0];

#[inline(always)]
pub fn gf_barrier(a: GfElem) -> GfElem {
    [
        ct_barrier_u64(a[0]),
        ct_barrier_u64(a[1]),
        ct_barrier_u64(a[2]),
    ]
}

/// Returns `u64::MAX` if `a == b`, else `0` in constant time.
#[inline(always)]
pub fn gf_ct_eq(a: GfElem, b: GfElem) -> u64 {
    let fold = (a[0] ^ b[0]) | (a[1] ^ b[1]) | (a[2] ^ b[2]);
    ct_eq_u64(fold, 0)
}

/// Returns `u64::MAX` if `a != 0`, else `0` in constant time.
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

#[inline(always)]
pub fn gf_from_u64(v: u64) -> GfElem {
    [v, 0, 0]
}

/// Loop-free, branchless, table-free 32x32 -> 64-bit carryless multiplication (`GF(2)[X]`)
/// via 4-stride SWAR nibbles (`max overlap = 8 < 16 = 2^4`, zero inter-lane carry leakage!).
#[inline(always)]
pub fn clmul32_swar_ct(x: u32, y: u32) -> u64 {
    const M32: u64 = 0x1111_1111;
    const M64: u64 = 0x1111_1111_1111_1111;

    let xb = x as u64;
    let yb = y as u64;

    let x0 = xb & M32;
    let x1 = (xb >> 1) & M32;
    let x2 = (xb >> 2) & M32;
    let x3 = (xb >> 3) & M32;

    let y0 = yb & M32;
    let y1 = (yb >> 1) & M32;
    let y2 = (yb >> 2) & M32;
    let y3 = (yb >> 3) & M32;

    let z0 = ((x0.wrapping_mul(y0)) & M64)
        ^ (((x1.wrapping_mul(y3)) & M64) << 4)
        ^ (((x2.wrapping_mul(y2)) & M64) << 4)
        ^ (((x3.wrapping_mul(y1)) & M64) << 4);

    let z1 = ((x0.wrapping_mul(y1)) & M64)
        ^ ((x1.wrapping_mul(y0)) & M64)
        ^ (((x2.wrapping_mul(y3)) & M64) << 4)
        ^ (((x3.wrapping_mul(y2)) & M64) << 4);

    let z2 = ((x0.wrapping_mul(y2)) & M64)
        ^ ((x1.wrapping_mul(y1)) & M64)
        ^ ((x2.wrapping_mul(y0)) & M64)
        ^ (((x3.wrapping_mul(y3)) & M64) << 4);

    let z3 = ((x0.wrapping_mul(y3)) & M64)
        ^ ((x1.wrapping_mul(y2)) & M64)
        ^ ((x2.wrapping_mul(y1)) & M64)
        ^ ((x3.wrapping_mul(y0)) & M64);

    z0 ^ (z1 << 1) ^ (z2 << 2) ^ (z3 << 3)
}

/// Loop-free, branchless, table-free 64x64 -> 128-bit carryless multiplication via Karatsuba.
#[inline(always)]
pub fn clmul64_swar_ct(a: u64, b: u64) -> u128 {
    let a_lo = a as u32;
    let a_hi = (a >> 32) as u32;
    let b_lo = b as u32;
    let b_hi = (b >> 32) as u32;

    let z0 = clmul32_swar_ct(a_lo, b_lo);
    let z2 = clmul32_swar_ct(a_hi, b_hi);
    let z1 = clmul32_swar_ct(a_lo ^ a_hi, b_lo ^ b_hi) ^ z0 ^ z2;

    (z0 as u128) ^ ((z1 as u128) << 32) ^ ((z2 as u128) << 64)
}

/// Loop-free, branchless 3-limb (`192x192 -> 384-bit`, `[u64; 6]`) Karatsuba carryless multiplication
/// using ONLY 6 calls to `clmul64_swar_ct`!
#[inline(always)]
pub fn clmul192_swar_ct(a: GfElem, b: GfElem) -> [u64; 6] {
    let p00 = clmul64_swar_ct(a[0], b[0]);
    let p11 = clmul64_swar_ct(a[1], b[1]);
    let p22 = clmul64_swar_ct(a[2], b[2]);

    let p01 = clmul64_swar_ct(a[0] ^ a[1], b[0] ^ b[1]) ^ p00 ^ p11;
    let p02 = clmul64_swar_ct(a[0] ^ a[2], b[0] ^ b[2]) ^ p00 ^ p22 ^ p11;
    let p12 = clmul64_swar_ct(a[1] ^ a[2], b[1] ^ b[2]) ^ p11 ^ p22;

    // Assemble `p00 + (p01 << 64) + (p02 << 128) + (p12 << 192) + (p22 << 256)`
    let w0 = p00 as u64;
    let w1 = ((p00 >> 64) as u64) ^ (p01 as u64);
    let w2 = ((p01 >> 64) as u64) ^ (p02 as u64);
    let w3 = ((p02 >> 64) as u64) ^ (p12 as u64);
    let w4 = ((p12 >> 64) as u64) ^ (p22 as u64);
    let w5 = (p22 >> 64) as u64;
    [w0, w1, w2, w3, w4, w5]
}

/// Multiply a 3-limb (`<= 192`-bit) polynomial `h` by a small `<= 64`-bit polynomial `poly64`,
/// returning a 4-limb (`256`-bit) result `[u64; 4]`.
#[inline(always)]
fn clmul192_by_u64_ct(h: GfElem, poly64: u64) -> [u64; 4] {
    let t0 = clmul64_swar_ct(h[0], poly64);
    let t1 = clmul64_swar_ct(h[1], poly64);
    let t2 = clmul64_swar_ct(h[2], poly64);
    [
        t0 as u64,
        ((t0 >> 64) as u64) ^ (t1 as u64),
        ((t1 >> 64) as u64) ^ (t2 as u64),
        (t2 >> 64) as u64,
    ]
}

/// Canonical low-weight irreducible polynomials `P(X) = X^m + poly_lo` over `F_2` (`poly_lo < 2^64`).
pub fn canonical_irreducible_poly_lo(m: usize) -> u64 {
    match m {
        2 => (1 << 1) | 1,                                // X^2 + X + 1
        4 => (1 << 1) | 1,                                // X^4 + X + 1
        6 => (1 << 1) | 1,                                // X^6 + X + 1
        8 => (1 << 4) | (1 << 3) | (1 << 1) | 1,          // X^8 + X^4 + X^3 + X + 1 (0x1B)
        12 => (1 << 6) | (1 << 4) | (1 << 1) | 1,         // X^12 + X^6 + X^4 + X + 1
        16 => (1 << 5) | (1 << 3) | (1 << 1) | 1,         // X^16 + X^5 + X^3 + X + 1
        17 => (1 << 3) | 1,                               // X^17 + X^3 + 1
        19 => (1 << 5) | (1 << 2) | (1 << 1) | 1,         // X^19 + X^5 + X^2 + X + 1
        23 => (1 << 5) | 1,                               // X^23 + X^5 + 1
        24 => (1 << 4) | (1 << 3) | (1 << 1) | 1,         // X^24 + X^4 + X^3 + X + 1
        29 => (1 << 2) | 1,                               // X^29 + X^2 + 1
        31 => (1 << 3) | 1,                               // X^31 + X^3 + 1
        32 => (1 << 22) | (1 << 2) | (1 << 1) | 1,        // X^32 + X^22 + X^2 + X + 1
        37 => (1 << 6) | (1 << 4) | (1 << 1) | 1,         // X^37 + X^6 + X^4 + X + 1
        41 => (1 << 3) | 1,                               // X^41 + X^3 + 1
        43 => (1 << 6) | (1 << 4) | (1 << 3) | 1,         // X^43 + X^6 + X^4 + X^3 + 1
        47 => (1 << 5) | 1,                               // X^47 + X^5 + 1
        53 => (1 << 6) | (1 << 2) | (1 << 1) | 1,         // X^53 + X^6 + X^2 + X + 1
        59 => (1 << 7) | (1 << 4) | (1 << 2) | 1,         // X^59 + X^7 + X^4 + X^2 + 1
        61 => (1 << 5) | (1 << 2) | (1 << 1) | 1,         // X^61 + X^5 + X^2 + X + 1
        64 => (1 << 4) | (1 << 3) | (1 << 1) | 1,         // X^64 + X^4 + X^3 + X + 1 (0x1B)
        67 => (1 << 5) | (1 << 2) | (1 << 1) | 1,         // X^67 + X^5 + X^2 + X + 1
        79 => (1 << 9) | 1,                               // X^79 + X^9 + 1
        83 => (1 << 7) | (1 << 4) | (1 << 2) | 1,         // X^83 + X^7 + X^4 + X^2 + 1
        89 => (1 << 38) | 1,                              // X^89 + X^38 + 1
        97 => (1 << 6) | 1,                               // X^97 + X^6 + 1
        113 => (1 << 9) | 1,                              // X^113 + X^9 + 1
        127 => (1 << 1) | 1,                              // X^127 + X + 1
        128 => (1 << 7) | (1 << 2) | (1 << 1) | 1,        // X^128 + X^7 + X^2 + X + 1 (0x87)
        151 => (1 << 3) | 1,                              // X^151 + X^3 + 1
        163 => (1 << 7) | (1 << 6) | (1 << 3) | 1,        // NIST FIPS 186-4 B-163: X^163 + X^7 + X^6 + X^3 + 1 (0xC9)
        173 => (1 << 8) | (1 << 5) | (1 << 2) | 1,        // Rabin-verified X^173 + X^8 + X^5 + X^2 + 1 (0x125)
        179 => (1 << 4) | (1 << 2) | (1 << 1) | 1,        // X^179 + X^4 + X^2 + X + 1
        191 => (1 << 9) | 1,                              // X^191 + X^9 + 1
        192 => (1 << 7) | (1 << 2) | (1 << 1) | 1,        // X^192 + X^7 + X^2 + X + 1
        _ => panic!("Unsupported default degree m={}; pass explicit poly_lo to Gf2mField::with_poly", m),
    }
}

#[inline(always)]
fn elem_mask_for_m(m: usize) -> GfElem {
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

/// Extract bits `[m .. m + 192)` from a 6-limb (`384`-bit) product `w[0..6]` when `129 <= m <= 192`.
#[inline(always)]
fn shift_right_384_ge128(w: &[u64; 6], m: usize) -> GfElem {
    if m == 192 {
        return [w[3], w[4], w[5]];
    }
    let s = m - 128; // 1 <= s <= 63
    let inv_s = 64 - s;
    [
        (w[2] >> s) | (w[3] << inv_s),
        (w[3] >> s) | (w[4] << inv_s),
        (w[4] >> s) | (w[5] << inv_s),
    ]
}

/// Extract bits `[m .. 256)` (guaranteed `< 64` bits when `2 * deg(poly_lo) < m` and `m >= 129`)
/// from a 4-limb (`256`-bit) intermediate `t[0..4]`.
#[inline(always)]
fn shift_right_256_ge128_u64(t: &[u64; 4], m: usize) -> u64 {
    if m == 192 {
        return t[3];
    }
    let s = m - 128; // 1 <= s <= 63
    (t[2] >> s) | (t[3] << (64 - s))
}

/// Constant-time `F_{2^m}` (`2 <= m <= 192`) arithmetic engine.
#[derive(Clone)]
pub struct Gf2mField {
    pub m: usize,
    pub poly_lo: u64,
    pub elem_mask: GfElem,
    pub elem_bytes: usize,
    can_fast_fold: bool,
    high_red: Vec<GfElem>,
    frob_imgs: Vec<Vec<GfElem>>,
}

impl Gf2mField {
    pub fn new(m: usize) -> Self {
        Self::with_poly(m, canonical_irreducible_poly_lo(m))
    }

    pub fn with_poly(m: usize, poly_lo: u64) -> Self {
        assert!((2..=192).contains(&m));
        let elem_mask = elem_mask_for_m(m);
        if m < 64 {
            assert_eq!(poly_lo & !elem_mask[0], 0);
        }
        assert_eq!(poly_lo & 1, 1, "Irreducible polynomial must have constant term 1");

        let poly_deg_lo = 63usize.saturating_sub(poly_lo.leading_zeros() as usize);
        let can_fast_fold = m >= 8 && (poly_deg_lo * 2 < m);

        // Precompute `X^{m + d} mod P(X)` for `d = 0 .. m`
        let mut high_red = vec![GF_ZERO; m];
        let mut cur = [poly_lo, 0, 0];
        for d in 0..m {
            high_red[d] = cur;
            let top_limb = (m - 1) >> 6;
            let top_bit = (cur[top_limb] >> ((m - 1) & 63)) & 1;
            let s2 = (cur[2] << 1) | (cur[1] >> 63);
            let s1 = (cur[1] << 1) | (cur[0] >> 63);
            let s0 = (cur[0] << 1) ^ (if top_bit != 0 { poly_lo } else { 0 });
            cur = [s0 & elem_mask[0], s1 & elem_mask[1], s2 & elem_mask[2]];
        }

        let mut field = Self {
            m,
            poly_lo,
            elem_mask,
            elem_bytes: (m + 7) / 8,
            can_fast_fold,
            high_red,
            frob_imgs: Vec::new(),
        };

        let mut frob_imgs = vec![vec![GF_ZERO; m]; m];
        for b in 0..m {
            let mut unit = GF_ZERO;
            unit[b >> 6] = 1u64 << (b & 63);
            frob_imgs[0][b] = unit;
        }
        for k in 1..m {
            for b in 0..m {
                let prev = frob_imgs[k - 1][b];
                frob_imgs[k][b] = field.mul_ct(prev, prev);
            }
        }
        field.frob_imgs = frob_imgs;
        field
    }

    #[inline(always)]
    pub fn mask_elem(&self, a: GfElem) -> GfElem {
        [
            a[0] & self.elem_mask[0],
            a[1] & self.elem_mask[1],
            a[2] & self.elem_mask[2],
        ]
    }

    #[inline(always)]
    pub fn add(&self, a: GfElem, b: GfElem) -> GfElem {
        [
            (a[0] ^ b[0]) & self.elem_mask[0],
            (a[1] ^ b[1]) & self.elem_mask[1],
            (a[2] ^ b[2]) & self.elem_mask[2],
        ]
    }

    /// 100% branchless, table-free constant-time multiplication in `F_{2^m}` (`2 <= m <= 192`).
    #[inline]
    pub fn mul_ct(&self, a: GfElem, b: GfElem) -> GfElem {
        let a = gf_barrier(self.mask_elem(a));
        let b = gf_barrier(self.mask_elem(b));

        // Fast path 1: `m <= 64` (1-limb `u64` SWAR)
        if self.m <= 64 {
            let prod = clmul64_swar_ct(a[0], b[0]);
            let m0 = self.elem_mask[0];
            if self.can_fast_fold {
                let lo = (prod as u64) & m0;
                let hi = if self.m == 64 {
                    (prod >> 64) as u64
                } else {
                    (prod >> self.m) as u64
                };
                let t1 = clmul64_swar_ct(hi, self.poly_lo);
                let t1_lo = (t1 as u64) & m0;
                let t1_hi = if self.m == 64 {
                    (t1 >> 64) as u64
                } else {
                    (t1 >> self.m) as u64
                };
                let t2 = clmul64_swar_ct(t1_hi, self.poly_lo) as u64;
                return [(lo ^ t1_lo ^ t2) & m0, 0, 0];
            } else {
                let mut acc = (prod as u64) & m0;
                let hi = (prod >> self.m) as u64;
                for d in 0..(self.m - 1) {
                    let mask = 0u64.wrapping_sub((hi >> d) & 1);
                    acc ^= self.high_red[d][0] & mask;
                }
                return [acc & m0, 0, 0];
            }
        }

        // Fast path 2: `65 <= m <= 128` (2-limb `u128` SWAR)
        if self.m <= 128 {
            let a_lo = a[0];
            let a_hi = a[1];
            let b_lo = b[0];
            let b_hi = b[1];
            let z0 = clmul64_swar_ct(a_lo, b_lo);
            let z2 = clmul64_swar_ct(a_hi, b_hi);
            let z1 = clmul64_swar_ct(a_lo ^ a_hi, b_lo ^ b_hi) ^ z0 ^ z2;
            let p_lo = z0 ^ (z1 << 64);
            let p_hi = z2 ^ (z1 >> 64);
            let mask128 = (self.elem_mask[0] as u128) | ((self.elem_mask[1] as u128) << 64);
            let hi128 = if self.m == 128 {
                p_hi
            } else {
                (p_lo >> self.m) | (p_hi << (128 - self.m))
            };

            if self.can_fast_fold {
                let lo128 = p_lo & mask128;
                let t1_a = clmul64_swar_ct(hi128 as u64, self.poly_lo);
                let t1_b = clmul64_swar_ct((hi128 >> 64) as u64, self.poly_lo);
                let t1_lo128 = t1_a ^ (t1_b << 64);
                let t1_hi128 = t1_b >> 64;
                let t1_rem = t1_lo128 & mask128;
                let t1_over = if self.m == 128 {
                    t1_hi128 as u64
                } else {
                    ((t1_lo128 >> self.m) | (t1_hi128 << (128 - self.m))) as u64
                };
                let t2 = clmul64_swar_ct(t1_over, self.poly_lo);
                let res = (lo128 ^ t1_rem ^ t2) & mask128;
                return [res as u64, (res >> 64) as u64, 0];
            } else {
                let mut acc = p_lo & mask128;
                for d in 0..(self.m - 1) {
                    let bit = ((hi128 >> d) & 1) as u128;
                    let mask = 0u128.wrapping_sub(bit);
                    let hr = (self.high_red[d][0] as u128) | ((self.high_red[d][1] as u128) << 64);
                    acc ^= hr & mask;
                }
                let res = acc & mask128;
                return [res as u64, (res >> 64) as u64, 0];
            }
        }

        // General path 3: `129 <= m <= 192` (3-limb `[u64; 3]` Karatsuba SWAR — e.g. `m = 163`, `179`, `191`!)
        let prod = clmul192_swar_ct(a, b);
        let hi = shift_right_384_ge128(&prod, self.m);
        if self.can_fast_fold {
            let lo = [
                prod[0] & self.elem_mask[0],
                prod[1] & self.elem_mask[1],
                prod[2] & self.elem_mask[2],
            ];
            let t1 = clmul192_by_u64_ct(hi, self.poly_lo);
            let t1_lo = [
                t1[0] & self.elem_mask[0],
                t1[1] & self.elem_mask[1],
                t1[2] & self.elem_mask[2],
            ];
            let over64 = shift_right_256_ge128_u64(&t1, self.m);
            let t2 = clmul64_swar_ct(over64, self.poly_lo);
            let t2_0 = t2 as u64;
            let t2_1 = (t2 >> 64) as u64;
            [
                (lo[0] ^ t1_lo[0] ^ t2_0) & self.elem_mask[0],
                (lo[1] ^ t1_lo[1] ^ t2_1) & self.elem_mask[1],
                (lo[2] ^ t1_lo[2]) & self.elem_mask[2],
            ]
        } else {
            let mut acc = [
                prod[0] & self.elem_mask[0],
                prod[1] & self.elem_mask[1],
                prod[2] & self.elem_mask[2],
            ];
            for d in 0..(self.m - 1) {
                let bit = (hi[d >> 6] >> (d & 63)) & 1;
                let mask = 0u64.wrapping_sub(bit);
                let hr = self.high_red[d];
                acc[0] ^= hr[0] & mask;
                acc[1] ^= hr[1] & mask;
                acc[2] ^= hr[2] & mask;
            }
            self.mask_elem(acc)
        }
    }

    #[inline(always)]
    pub fn sq_ct(&self, a: GfElem) -> GfElem {
        self.frobenius_ct(a, 1)
    }

    /// 100% constant-time `k`-fold Frobenius automorphism `a -> a^{2^k}` in `F_{2^m}` (`k` is public!).
    #[inline]
    pub fn frobenius_ct(&self, a: GfElem, k_exp: usize) -> GfElem {
        let k = k_exp % self.m;
        if k == 0 {
            return self.mask_elem(a);
        }
        let imgs = &self.frob_imgs[k];
        let z = gf_barrier(self.mask_elem(a));
        let mut out = GF_ZERO;
        for b in 0..self.m {
            let bit = (z[b >> 6] >> (b & 63)) & 1;
            let mask = 0u64.wrapping_sub(bit);
            let im = imgs[b];
            out[0] ^= im[0] & mask;
            out[1] ^= im[1] & mask;
            out[2] ^= im[2] & mask;
        }
        gf_barrier(out)
    }

    /// 100% constant-time multiplicative inverse `a^{2^m - 2}` via Itoh-Tsujii binary addition chain!
    pub fn inv_ct(&self, a: GfElem) -> GfElem {
        let a = self.mask_elem(a);
        let exp = self.m - 1;
        let top_bit = (usize::BITS - 1 - exp.leading_zeros()) as usize;

        let mut acc = a;
        let mut cur_k = 1usize;

        for bit_pos in (0..top_bit).rev() {
            let shifted = self.frobenius_ct(acc, cur_k);
            acc = self.mul_ct(shifted, acc);
            cur_k <<= 1;

            if ((exp >> bit_pos) & 1) != 0 {
                let sq = self.frobenius_ct(acc, 1);
                acc = self.mul_ct(sq, a);
                cur_k += 1;
            }
        }
        debug_assert_eq!(cur_k, exp);
        self.frobenius_ct(acc, 1)
    }

    /// Tightly pack `elems` into `ceil(elems.len() * m / 8)` little-endian bits (`0` wasted padding bits ->
    /// `0.5000` colloidal bit density, strictly zeroing any `0..7` trailing bits in the final byte!).
    pub fn pack_bitstream(&self, elems: &[GfElem]) -> Vec<u8> {
        let total_bits = elems.len() * self.m;
        let mut out = vec![0u8; (total_bits + 7) / 8];
        let mut bit_pos = 0usize;
        for &el in elems {
            let v = self.mask_elem(el);
            for b in 0..self.m {
                let bit = ((v[b >> 6] >> (b & 63)) & 1) as u8;
                out[bit_pos >> 3] |= bit << (bit_pos & 7);
                bit_pos += 1;
            }
        }
        out
    }

    /// Unpack `count` elements from a tight bitstream AND return `(elems, spare_bits_are_zero_mask)`.
    /// Checking `spare_bits_are_zero` prevents non-canonical spare-bit malleability!
    pub fn unpack_bitstream_checked(&self, bytes: &[u8], count: usize) -> Option<Vec<GfElem>> {
        let total_bits = count * self.m;
        let expected_bytes = (total_bits + 7) / 8;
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
        Some(self.unpack_bitstream_unchecked(bytes, count))
    }

    /// Constant-time bitstream unpacker (never branches on spare bits; used inside FO-CCA2 Decaps
    /// where `ct == ct_hat` already enforces canonical zero spare bits in constant time!).
    pub fn unpack_bitstream_unchecked(&self, bytes: &[u8], count: usize) -> Vec<GfElem> {
        let total_bits = count * self.m;
        assert!(bytes.len() * 8 >= total_bits);
        let mut out = vec![GF_ZERO; count];
        let mut bit_pos = 0usize;
        for el in &mut out {
            let mut v = GF_ZERO;
            for b in 0..self.m {
                let bit = ((bytes[bit_pos >> 3] >> (bit_pos & 7)) & 1) as u64;
                v[b >> 6] |= bit << (b & 63);
                bit_pos += 1;
            }
            *el = v;
        }
        out
    }
}

// ============================================================================
// VOLE Extension Field Helpers (`F_{2^128}` `0x87`, AES-`F_{2^8}` `0x11B`, and `F_{2^136}`)
// ============================================================================

/// Branchless AES `xtime` (`a * 0x02` mod `X^8 + X^4 + X^3 + X + 1`, `0x11B`).
#[inline(always)]
pub fn aes_xtime_ct(a: u8) -> u8 {
    let hi_mask = ct_barrier_u8(0u8.wrapping_sub(a >> 7));
    (a << 1) ^ (0x1Bu8 & hi_mask)
}

/// Branchless constant-time multiplication in AES-`GF(2^8)` (`0x11B`, 0 lookup tables!).
#[inline(always)]
pub fn aes_mul_ct(mut a: u8, b: u8) -> u8 {
    let mut res = 0u8;
    for bit in 0..8 {
        let mask = ct_barrier_u8(0u8.wrapping_sub((b >> bit) & 1));
        res ^= a & mask;
        a = aes_xtime_ct(a);
    }
    res
}

/// Branchless constant-time inversion `a^254` in AES-`GF(2^8)` (`inv(0) = 0`, 0 lookup tables!).
#[inline]
pub fn aes_inv_ct(a: u8) -> u8 {
    let a2 = aes_mul_ct(a, a);
    let a3 = aes_mul_ct(a2, a);
    let a6 = aes_mul_ct(a3, a3);
    let a12 = aes_mul_ct(a6, a6);
    let a15 = aes_mul_ct(a12, a3);
    let a30 = aes_mul_ct(a15, a15);
    let a60 = aes_mul_ct(a30, a30);
    let a120 = aes_mul_ct(a60, a60);
    let a127 = aes_mul_ct(a120, aes_mul_ct(a6, a));
    aes_mul_ct(a127, a127)
}

/// Branchless constant-time trace `Tr_{GF(2^8)/GF(2)}(a) in {0, 1}` over AES-`GF(2^8)` (`0x11B`).
/// Note: in `F_2[X]/(X^8 + X^4 + X^3 + X + 1)`, `Tr(X^k) = 1` iff `k in {0, 1?}` — compute exact `sum_{j=0}^7 a^{2^j} & 1`!
#[inline(always)]
pub fn aes_trace_ct(a: u8) -> u8 {
    let mut sq = a;
    let mut acc = 0u8;
    for _ in 0..8 {
        acc ^= sq;
        sq = aes_mul_ct(sq, sq);
    }
    ct_barrier_u8(acc & 1)
}

/// Fast constant-time multiplication in `F_{2^136} = F_{2^8}[Y] / (Y^17 + Y + 0x02)`.
#[inline]
pub fn gf2_136_mul_ct(a: &[u8; 17], b: &[u8; 17]) -> [u8; 17] {
    let mut b_shifts = [[0u8; 17]; 8];
    b_shifts[0] = *b;
    for bit in 1..8 {
        for j in 0..17 {
            b_shifts[bit][j] = aes_xtime_ct(b_shifts[bit - 1][j]);
        }
    }
    let mut prod = [0u8; 33];
    for i in 0..17 {
        let ai = a[i];
        for bit in 0..8 {
            let mask = ct_barrier_u8(0u8.wrapping_sub((ai >> bit) & 1));
            let bs = &b_shifts[bit];
            for j in 0..17 {
                prod[i + j] ^= bs[j] & mask;
            }
        }
    }
    for k in (17..=32).rev() {
        let ck = prod[k];
        prod[k - 16] ^= ck;
        prod[k - 17] ^= aes_xtime_ct(ck);
    }
    let mut out = [0u8; 17];
    out.copy_from_slice(&prod[..17]);
    out
}

/// Combine 136 bit-tags `tags[0..136]` (each `[u8; 17]` in `F_{2^136}`) under standard basis
/// `beta_{8*r + gamma} = z^gamma * Y^r` into `sum_{t=0}^{135} tags[t] * beta_t` in constant time.
pub fn tag_bits136_to_field_ct(tags: &[[u8; 17]]) -> [u8; 17] {
    assert_eq!(tags.len(), 136);
    let mut prod = [0u8; 33];
    for r in 0..17 {
        let base = 8 * r;
        let mut row_comb = tags[base + 7];
        for gamma in (0..7).rev() {
            for j in 0..17 {
                row_comb[j] = aes_xtime_ct(row_comb[j]) ^ tags[base + gamma][j];
            }
        }
        for j in 0..17 {
            prod[r + j] ^= row_comb[j];
        }
    }
    for k in (17..=32).rev() {
        let ck = prod[k];
        prod[k - 16] ^= ck;
        prod[k - 17] ^= aes_xtime_ct(ck);
    }
    let mut out = [0u8; 17];
    out.copy_from_slice(&prod[..17]);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shake256::Shake256;

    #[test]
    fn test_gf2m_192_identities_and_m163_itoh_tsujii_inversion() {
        let mut rng = Shake256::new();
        rng.absorb(b"test-gf2m-192-m163");

        for m in [16usize, 31, 47, 53, 64, 97, 127, 128, 151, 163, 179, 191, 192] {
            let f = Gf2mField::new(m);
            assert_eq!(f.inv_ct(GF_ZERO), GF_ZERO);
            assert_eq!(f.inv_ct(GF_ONE), GF_ONE);

            for _ in 0..40 {
                let a = f.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
                let b = f.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
                let c = f.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]);

                assert_eq!(f.mul_ct(a, b), f.mul_ct(b, a));
                assert_eq!(f.mul_ct(a, f.add(b, c)), f.add(f.mul_ct(a, b), f.mul_ct(a, c)));
                assert_eq!(f.frobenius_ct(f.add(a, b), 7), f.add(f.frobenius_ct(a, 7), f.frobenius_ct(b, 7)));
                assert_eq!(f.frobenius_ct(a, 2), f.mul_ct(f.mul_ct(a, a), f.mul_ct(a, a)));

                if a != GF_ZERO {
                    let inv_a = f.inv_ct(a);
                    assert_eq!(f.mul_ct(a, inv_a), GF_ONE, "Itoh-Tsujii failed at m={}", m);
                }
            }

            // Bitstream roundtrip check
            let sample: Vec<GfElem> = (0..13)
                .map(|_| f.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
                .collect();
            let packed = f.pack_bitstream(&sample);
            assert_eq!(f.unpack_bitstream_checked(&packed, 13).unwrap(), sample);
        }
    }
}
