//! Pure Safe-Rust (`#![no_std]`, `#![forbid(unsafe_code)]`, 0 external crates)
//! True Lane-Parallel AVX2-Auto-Vectorizable `Keccak-f[1600]x4` (`Lane4([u64; 4])`, 32B aligned)
//! for FIPS-202 `SHAKE128` / `SHAKE256`.

use core::hint::black_box;
use core::mem::swap;

use crate::shake256::RC;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C, align(32))]
pub struct Lane4(pub [u64; 4]);

impl Lane4 {
    pub const ZERO: Self = Self([0u64; 4]);

    #[inline(always)]
    pub const fn splat(v: u64) -> Self {
        Self([v, v, v, v])
    }

    #[inline(always)]
    pub const fn xor(self, rhs: Self) -> Self {
        Self([
            self.0[0] ^ rhs.0[0],
            self.0[1] ^ rhs.0[1],
            self.0[2] ^ rhs.0[2],
            self.0[3] ^ rhs.0[3],
        ])
    }

    #[inline(always)]
    pub const fn and(self, rhs: Self) -> Self {
        Self([
            self.0[0] & rhs.0[0],
            self.0[1] & rhs.0[1],
            self.0[2] & rhs.0[2],
            self.0[3] & rhs.0[3],
        ])
    }

    #[inline(always)]
    pub const fn andnot(self, rhs: Self) -> Self {
        Self([
            (!self.0[0]) & rhs.0[0],
            (!self.0[1]) & rhs.0[1],
            (!self.0[2]) & rhs.0[2],
            (!self.0[3]) & rhs.0[3],
        ])
    }

    #[inline(always)]
    pub const fn or(self, rhs: Self) -> Self {
        Self([
            self.0[0] | rhs.0[0],
            self.0[1] | rhs.0[1],
            self.0[2] | rhs.0[2],
            self.0[3] | rhs.0[3],
        ])
    }

    #[inline(always)]
    pub const fn rol<const R: u32>(self) -> Self {
        Self([
            self.0[0].rotate_left(R),
            self.0[1].rotate_left(R),
            self.0[2].rotate_left(R),
            self.0[3].rotate_left(R),
        ])
    }

    #[inline(always)]
    pub const fn bitnot(self) -> Self {
        Self([!self.0[0], !self.0[1], !self.0[2], !self.0[3]])
    }
}

#[inline(always)]
fn xrol4_avx2(src: &Lane4, d: &Lane4, r: u32, z: &Lane4) -> Lane4 {
    let nr = 64 - r;
    let mut out = [0u64; 4];
    for (k, dst) in out.iter_mut().enumerate() {
        let t = src.0[k] ^ d.0[k];
        // `wrapping_add(z.0[k])` (z=0 via black_box outside loop) is non-associative with `^`,
        // preventing LLVM from scalarizing to `rorx` (store-forwarding stalls) and unlocking
        // 100% native 256-bit AVX2 `vpsllq + vpsrlq + vpxor` in pure safe Rust!
        *dst = (t << r).wrapping_add(z.0[k]) ^ (t >> nr);
    }
    Lane4(out)
}

#[inline(always)]
fn keccak_round_x4_avx2(src: &[Lane4; 25], dst: &mut [Lane4; 25], rc: u64, z: &Lane4) {
    let mut c = [Lane4::ZERO; 5];
    for x in 0..5 {
        for k in 0..4 {
            c[x].0[k] = src[x].0[k]
                ^ src[x + 5].0[k]
                ^ src[x + 10].0[k]
                ^ src[x + 15].0[k]
                ^ src[x + 20].0[k];
        }
    }
    let mut d = [Lane4::ZERO; 5];
    for x in 0..5 {
        let cm = &c[(x + 4) % 5];
        let cp = &c[(x + 1) % 5];
        for k in 0..4 {
            d[x].0[k] = cm.0[k] ^ ((cp.0[k] << 1).wrapping_add(z.0[k]) ^ (cp.0[k] >> 63));
        }
    }

    let mut b0 = Lane4::ZERO;
    for k in 0..4 {
        b0.0[k] = src[0].0[k] ^ d[0].0[k];
    }
    let b1 = xrol4_avx2(&src[6], &d[1], 44, z);
    let b2 = xrol4_avx2(&src[12], &d[2], 43, z);
    let b3 = xrol4_avx2(&src[18], &d[3], 21, z);
    let b4 = xrol4_avx2(&src[24], &d[4], 14, z);
    for k in 0..4 {
        dst[0].0[k] = b0.0[k] ^ ((!b1.0[k]) & b2.0[k]) ^ rc;
        dst[1].0[k] = b1.0[k] ^ ((!b2.0[k]) & b3.0[k]);
        dst[2].0[k] = b2.0[k] ^ ((!b3.0[k]) & b4.0[k]);
        dst[3].0[k] = b3.0[k] ^ ((!b4.0[k]) & b0.0[k]);
        dst[4].0[k] = b4.0[k] ^ ((!b0.0[k]) & b1.0[k]);
    }

    let b0 = xrol4_avx2(&src[3], &d[3], 28, z);
    let b1 = xrol4_avx2(&src[9], &d[4], 20, z);
    let b2 = xrol4_avx2(&src[10], &d[0], 3, z);
    let b3 = xrol4_avx2(&src[16], &d[1], 45, z);
    let b4 = xrol4_avx2(&src[22], &d[2], 61, z);
    for k in 0..4 {
        dst[5].0[k] = b0.0[k] ^ ((!b1.0[k]) & b2.0[k]);
        dst[6].0[k] = b1.0[k] ^ ((!b2.0[k]) & b3.0[k]);
        dst[7].0[k] = b2.0[k] ^ ((!b3.0[k]) & b4.0[k]);
        dst[8].0[k] = b3.0[k] ^ ((!b4.0[k]) & b0.0[k]);
        dst[9].0[k] = b4.0[k] ^ ((!b0.0[k]) & b1.0[k]);
    }

    let b0 = xrol4_avx2(&src[1], &d[1], 1, z);
    let b1 = xrol4_avx2(&src[7], &d[2], 6, z);
    let b2 = xrol4_avx2(&src[13], &d[3], 25, z);
    let b3 = xrol4_avx2(&src[19], &d[4], 8, z);
    let b4 = xrol4_avx2(&src[20], &d[0], 18, z);
    for k in 0..4 {
        dst[10].0[k] = b0.0[k] ^ ((!b1.0[k]) & b2.0[k]);
        dst[11].0[k] = b1.0[k] ^ ((!b2.0[k]) & b3.0[k]);
        dst[12].0[k] = b2.0[k] ^ ((!b3.0[k]) & b4.0[k]);
        dst[13].0[k] = b3.0[k] ^ ((!b4.0[k]) & b0.0[k]);
        dst[14].0[k] = b4.0[k] ^ ((!b0.0[k]) & b1.0[k]);
    }

    let b0 = xrol4_avx2(&src[4], &d[4], 27, z);
    let b1 = xrol4_avx2(&src[5], &d[0], 36, z);
    let b2 = xrol4_avx2(&src[11], &d[1], 10, z);
    let b3 = xrol4_avx2(&src[17], &d[2], 15, z);
    let b4 = xrol4_avx2(&src[23], &d[3], 56, z);
    for k in 0..4 {
        dst[15].0[k] = b0.0[k] ^ ((!b1.0[k]) & b2.0[k]);
        dst[16].0[k] = b1.0[k] ^ ((!b2.0[k]) & b3.0[k]);
        dst[17].0[k] = b2.0[k] ^ ((!b3.0[k]) & b4.0[k]);
        dst[18].0[k] = b3.0[k] ^ ((!b4.0[k]) & b0.0[k]);
        dst[19].0[k] = b4.0[k] ^ ((!b0.0[k]) & b1.0[k]);
    }

    let b0 = xrol4_avx2(&src[2], &d[2], 62, z);
    let b1 = xrol4_avx2(&src[8], &d[3], 55, z);
    let b2 = xrol4_avx2(&src[14], &d[4], 39, z);
    let b3 = xrol4_avx2(&src[15], &d[0], 41, z);
    let b4 = xrol4_avx2(&src[21], &d[1], 2, z);
    for k in 0..4 {
        dst[20].0[k] = b0.0[k] ^ ((!b1.0[k]) & b2.0[k]);
        dst[21].0[k] = b1.0[k] ^ ((!b2.0[k]) & b3.0[k]);
        dst[22].0[k] = b2.0[k] ^ ((!b3.0[k]) & b4.0[k]);
        dst[23].0[k] = b3.0[k] ^ ((!b4.0[k]) & b0.0[k]);
        dst[24].0[k] = b4.0[k] ^ ((!b0.0[k]) & b1.0[k]);
    }
}

#[inline(never)]
pub fn keccak_f1600_x4_with_tmp(s: &mut [Lane4; 25], tmp: &mut [Lane4; 25]) {
    let z = black_box(Lane4::ZERO);
    let mut a: &mut [Lane4; 25] = s;
    let mut b: &mut [Lane4; 25] = tmp;
    for &rc_val in &RC {
        keccak_round_x4_avx2(a, b, rc_val, &z);
        swap(&mut a, &mut b);
    }
}

#[inline(never)]
pub fn keccak_f1600_x4(s: &mut [Lane4; 25]) {
    let mut tmp = [Lane4::ZERO; 25];
    keccak_f1600_x4_with_tmp(s, &mut tmp);
}

#[derive(Clone, Copy)]
pub struct ShortPrefix4x<const RATE: usize> {
    base_blk: [u8; RATE],
    prefix_len: usize,
}

impl<const RATE: usize> ShortPrefix4x<RATE> {
    pub fn new(common: &[&[u8]]) -> Self {
        let mut base_blk = [0u8; RATE];
        let mut off = 0usize;
        for c in common {
            assert!(off + c.len() < RATE, "ShortPrefix4x overflow");
            base_blk[off..off + c.len()].copy_from_slice(c);
            off += c.len();
        }
        Self {
            base_blk,
            prefix_len: off,
        }
    }

    #[inline(always)]
    pub fn eval_4x(&self, per_lane: [&[u8]; 4], outs: [&mut [u8]; 4]) {
        let lane_len = per_lane[0].len();
        let total_in = self.prefix_len + lane_len;
        debug_assert!(total_in < RATE);

        let mut blk0 = self.base_blk;
        let mut blk1 = self.base_blk;
        let mut blk2 = self.base_blk;
        let mut blk3 = self.base_blk;
        let off = self.prefix_len;
        blk0[off..total_in].copy_from_slice(per_lane[0]);
        blk1[off..total_in].copy_from_slice(per_lane[1]);
        blk2[off..total_in].copy_from_slice(per_lane[2]);
        blk3[off..total_in].copy_from_slice(per_lane[3]);

        blk0[total_in] ^= 0x1F;
        blk1[total_in] ^= 0x1F;
        blk2[total_in] ^= 0x1F;
        blk3[total_in] ^= 0x1F;
        blk0[RATE - 1] ^= 0x80;
        blk1[RATE - 1] ^= 0x80;
        blk2[RATE - 1] ^= 0x80;
        blk3[RATE - 1] ^= 0x80;

        let mut state = [Lane4::ZERO; 25];
        let touched_words = (total_in / 8) + 1;
        for (i, st_word) in state.iter_mut().enumerate().take(touched_words) {
            let bo = 8 * i;
            *st_word = Lane4([
                u64::from_le_bytes(blk0[bo..bo + 8].try_into().unwrap()),
                u64::from_le_bytes(blk1[bo..bo + 8].try_into().unwrap()),
                u64::from_le_bytes(blk2[bo..bo + 8].try_into().unwrap()),
                u64::from_le_bytes(blk3[bo..bo + 8].try_into().unwrap()),
            ]);
        }
        let last_w = (RATE / 8) - 1;
        if touched_words <= last_w {
            let bo = 8 * last_w;
            state[last_w] = Lane4([
                u64::from_le_bytes(blk0[bo..bo + 8].try_into().unwrap()),
                u64::from_le_bytes(blk1[bo..bo + 8].try_into().unwrap()),
                u64::from_le_bytes(blk2[bo..bo + 8].try_into().unwrap()),
                u64::from_le_bytes(blk3[bo..bo + 8].try_into().unwrap()),
            ]);
        }

        let mut tmp = [Lane4::ZERO; 25];
        let [mut o0, mut o1, mut o2, mut o3] = outs;
        let mut rem = o0.len();
        while rem > 0 {
            keccak_f1600_x4_with_tmp(&mut state, &mut tmp);
            let chunk = rem.min(RATE);
            let full_words = chunk >> 3;
            for (i, st_word) in state.iter().enumerate().take(full_words) {
                let bo = 8 * i;
                let [w0, w1, w2, w3] = st_word.0;
                o0[bo..bo + 8].copy_from_slice(&w0.to_le_bytes());
                o1[bo..bo + 8].copy_from_slice(&w1.to_le_bytes());
                o2[bo..bo + 8].copy_from_slice(&w2.to_le_bytes());
                o3[bo..bo + 8].copy_from_slice(&w3.to_le_bytes());
            }
            let tail = chunk & 7;
            if tail != 0 {
                let bo = 8 * full_words;
                let [w0, w1, w2, w3] = state[full_words].0;
                o0[bo..bo + tail].copy_from_slice(&w0.to_le_bytes()[..tail]);
                o1[bo..bo + tail].copy_from_slice(&w1.to_le_bytes()[..tail]);
                o2[bo..bo + tail].copy_from_slice(&w2.to_le_bytes()[..tail]);
                o3[bo..bo + tail].copy_from_slice(&w3.to_le_bytes()[..tail]);
            }
            o0 = &mut o0[chunk..];
            o1 = &mut o1[chunk..];
            o2 = &mut o2[chunk..];
            o3 = &mut o3[chunk..];
            rem -= chunk;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shake256::{shake128_once, shake256_once};
    use alloc::vec;

    #[test]
    fn test_short_prefix_4x_bit_exact() {
        let inputs = [
            b"lane-000".as_slice(),
            b"lane-111",
            b"lane-222",
            b"lane-333",
        ];
        for out_len in [4usize, 19, 32, 88, 136, 168, 250] {
            let pref128 = ShortPrefix4x::<168>::new(&[b"Dom128|", b"Salt16Bytes01234"]);
            let mut o0 = vec![0u8; out_len];
            let mut o1 = vec![0u8; out_len];
            let mut o2 = vec![0u8; out_len];
            let mut o3 = vec![0u8; out_len];
            pref128.eval_4x(inputs, [&mut o0, &mut o1, &mut o2, &mut o3]);
            for (i, got) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                let mut exp = vec![0u8; out_len];
                shake128_once(&[b"Dom128|", b"Salt16Bytes01234", inputs[i]], &mut exp);
                assert_eq!(got, &exp);
            }

            let pref256 = ShortPrefix4x::<136>::new(&[b"Dom256|"]);
            pref256.eval_4x(inputs, [&mut o0, &mut o1, &mut o2, &mut o3]);
            for (i, got) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                let mut exp = vec![0u8; out_len];
                shake256_once(&[b"Dom256|", inputs[i]], &mut exp);
                assert_eq!(got, &exp);
            }
        }
    }
}
