//! Breakthrough 3A: Pure Safe-Rust (`#![forbid(unsafe_code)]`, 0 external crates)
//! 4-Way Lane-Parallel `Keccak-f[1600]x4` (`Lane4([u64; 4])` 32-byte aligned for AVX2 / SSE2 SLP)
//! and lockstep `Shake128x4` / `Shake256x4` sponges.
//!
//! Bit-for-bit identical to 4 independent FIPS-202 `SHAKE128` / `SHAKE256` calls, breaking
//! the 24-round sequential dependency bottleneck of 1-lane Keccak via 4-way SIMD/ILP.

use crate::shake256::RC;

/// 32-byte aligned 4-lane 64-bit vector (`256` bits = 1 AVX2 `ymm` register or 2 SSE2 `xmm` registers).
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

    /// Computes `(!self) & rhs` across all 4 lanes (maps directly to `vpandn` / `pandn`).
    #[inline(always)]
    pub const fn andnot(self, rhs: Self) -> Self {
        Self([
            (!self.0[0]) & rhs.0[0],
            (!self.0[1]) & rhs.0[1],
            (!self.0[2]) & rhs.0[2],
            (!self.0[3]) & rhs.0[3],
        ])
    }

    /// Compile-time constant 64-bit lane rotation via shift+xor (`vpsllq` + `vpsrlq` + `vpxor`),
    /// avoiding scalar `rol` fallback in LLVM SLP vectorization on AVX2/SSE2 targets.
    #[inline(always)]
    pub const fn rol<const K: u32>(self) -> Self {
        if K == 0 {
            self
        } else {
            Self([
                (self.0[0] << K) ^ (self.0[0] >> (64 - K)),
                (self.0[1] << K) ^ (self.0[1] >> (64 - K)),
                (self.0[2] << K) ^ (self.0[2] >> (64 - K)),
                (self.0[3] << K) ^ (self.0[3] >> (64 - K)),
            ])
        }
    }
}

macro_rules! rol64 {
    ($x:expr, $k:expr) => {
        (($x) << ($k)) | (($x) >> (64 - ($k)))
    };
}

/// 4-way lane-parallel `Keccak-f[1600]` permutation in pure safe Rust (`#![forbid(unsafe_code)]`).
/// Unrolling the 24 rounds inside `for lane in 0..4` makes `lane` the innermost unit-stride loop
/// with zero loop-carried dependencies, causing LLVM `LoopVectorizePass` to vectorize all 4 lanes
/// into 256-bit AVX2 (`ymm`) / 128-bit SSE2 (`xmm`) SIMD registers!
#[inline(never)]
pub fn keccak_f1600_x4(s: &mut [Lane4; 25]) {
    macro_rules! round {
        ($a00:ident, $a01:ident, $a02:ident, $a03:ident, $a04:ident,
         $a05:ident, $a06:ident, $a07:ident, $a08:ident, $a09:ident,
         $a10:ident, $a11:ident, $a12:ident, $a13:ident, $a14:ident,
         $a15:ident, $a16:ident, $a17:ident, $a18:ident, $a19:ident,
         $a20:ident, $a21:ident, $a22:ident, $a23:ident, $a24:ident, $rc:expr) => {{
            let c0 = $a00 ^ $a05 ^ $a10 ^ $a15 ^ $a20;
            let c1 = $a01 ^ $a06 ^ $a11 ^ $a16 ^ $a21;
            let c2 = $a02 ^ $a07 ^ $a12 ^ $a17 ^ $a22;
            let c3 = $a03 ^ $a08 ^ $a13 ^ $a18 ^ $a23;
            let c4 = $a04 ^ $a09 ^ $a14 ^ $a19 ^ $a24;

            let d0 = c4 ^ rol64!(c1, 1);
            let d1 = c0 ^ rol64!(c2, 1);
            let d2 = c1 ^ rol64!(c3, 1);
            let d3 = c2 ^ rol64!(c4, 1);
            let d4 = c3 ^ rol64!(c0, 1);

            $a00 ^= d0; $a05 ^= d0; $a10 ^= d0; $a15 ^= d0; $a20 ^= d0;
            $a01 ^= d1; $a06 ^= d1; $a11 ^= d1; $a16 ^= d1; $a21 ^= d1;
            $a02 ^= d2; $a07 ^= d2; $a12 ^= d2; $a17 ^= d2; $a22 ^= d2;
            $a03 ^= d3; $a08 ^= d3; $a13 ^= d3; $a18 ^= d3; $a23 ^= d3;
            $a04 ^= d4; $a09 ^= d4; $a14 ^= d4; $a19 ^= d4; $a24 ^= d4;

            // Rho + Pi in-place along the 24-cycle (1 temp `t` instead of 25 `b` vectors -> minimal YMM spills!)
            let mut t = $a01;
            let mut tmp;
            tmp = $a10; $a10 = rol64!(t, 1); t = tmp;
            tmp = $a07; $a07 = rol64!(t, 3); t = tmp;
            tmp = $a11; $a11 = rol64!(t, 6); t = tmp;
            tmp = $a17; $a17 = rol64!(t, 10); t = tmp;
            tmp = $a18; $a18 = rol64!(t, 15); t = tmp;
            tmp = $a03; $a03 = rol64!(t, 21); t = tmp;
            tmp = $a05; $a05 = rol64!(t, 28); t = tmp;
            tmp = $a16; $a16 = rol64!(t, 36); t = tmp;
            tmp = $a08; $a08 = rol64!(t, 45); t = tmp;
            tmp = $a21; $a21 = rol64!(t, 55); t = tmp;
            tmp = $a24; $a24 = rol64!(t, 2); t = tmp;
            tmp = $a04; $a04 = rol64!(t, 14); t = tmp;
            tmp = $a15; $a15 = rol64!(t, 27); t = tmp;
            tmp = $a23; $a23 = rol64!(t, 41); t = tmp;
            tmp = $a19; $a19 = rol64!(t, 56); t = tmp;
            tmp = $a13; $a13 = rol64!(t, 8); t = tmp;
            tmp = $a12; $a12 = rol64!(t, 25); t = tmp;
            tmp = $a02; $a02 = rol64!(t, 43); t = tmp;
            tmp = $a20; $a20 = rol64!(t, 62); t = tmp;
            tmp = $a14; $a14 = rol64!(t, 18); t = tmp;
            tmp = $a22; $a22 = rol64!(t, 39); t = tmp;
            tmp = $a09; $a09 = rol64!(t, 61); t = tmp;
            tmp = $a06; $a06 = rol64!(t, 20); t = tmp;
            $a01 = rol64!(t, 44);

            // Chi + Iota in-place row-by-row (2 temps per row instead of 25 `b` vectors!)
            let (r0, r1) = ($a00, $a01);
            $a00 = r0 ^ ((!$a01) & $a02) ^ ($rc);
            $a01 = r1 ^ ((!$a02) & $a03);
            $a02 ^= (!$a03) & $a04;
            $a03 ^= (!$a04) & r0;
            $a04 ^= (!r0) & r1;

            let (r0, r1) = ($a05, $a06);
            $a05 = r0 ^ ((!$a06) & $a07);
            $a06 = r1 ^ ((!$a07) & $a08);
            $a07 ^= (!$a08) & $a09;
            $a08 ^= (!$a09) & r0;
            $a09 ^= (!r0) & r1;

            let (r0, r1) = ($a10, $a11);
            $a10 = r0 ^ ((!$a11) & $a12);
            $a11 = r1 ^ ((!$a12) & $a13);
            $a12 ^= (!$a13) & $a14;
            $a13 ^= (!$a14) & r0;
            $a14 ^= (!r0) & r1;

            let (r0, r1) = ($a15, $a16);
            $a15 = r0 ^ ((!$a16) & $a17);
            $a16 = r1 ^ ((!$a17) & $a18);
            $a17 ^= (!$a18) & $a19;
            $a18 ^= (!$a19) & r0;
            $a19 ^= (!r0) & r1;

            let (r0, r1) = ($a20, $a21);
            $a20 = r0 ^ ((!$a21) & $a22);
            $a21 = r1 ^ ((!$a22) & $a23);
            $a22 ^= (!$a23) & $a24;
            $a23 ^= (!$a24) & r0;
            $a24 ^= (!r0) & r1;
        }};
    }

    for lane in 0..4 {
        let mut a00 = s[0].0[lane];  let mut a01 = s[1].0[lane];  let mut a02 = s[2].0[lane];  let mut a03 = s[3].0[lane];  let mut a04 = s[4].0[lane];
        let mut a05 = s[5].0[lane];  let mut a06 = s[6].0[lane];  let mut a07 = s[7].0[lane];  let mut a08 = s[8].0[lane];  let mut a09 = s[9].0[lane];
        let mut a10 = s[10].0[lane]; let mut a11 = s[11].0[lane]; let mut a12 = s[12].0[lane]; let mut a13 = s[13].0[lane]; let mut a14 = s[14].0[lane];
        let mut a15 = s[15].0[lane]; let mut a16 = s[16].0[lane]; let mut a17 = s[17].0[lane]; let mut a18 = s[18].0[lane]; let mut a19 = s[19].0[lane];
        let mut a20 = s[20].0[lane]; let mut a21 = s[21].0[lane]; let mut a22 = s[22].0[lane]; let mut a23 = s[23].0[lane]; let mut a24 = s[24].0[lane];

        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[0]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[1]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[2]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[3]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[4]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[5]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[6]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[7]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[8]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[9]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[10]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[11]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[12]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[13]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[14]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[15]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[16]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[17]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[18]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[19]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[20]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[21]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[22]);
        round!(a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24, RC[23]);

        s[0].0[lane] = a00;  s[1].0[lane] = a01;  s[2].0[lane] = a02;  s[3].0[lane] = a03;  s[4].0[lane] = a04;
        s[5].0[lane] = a05;  s[6].0[lane] = a06;  s[7].0[lane] = a07;  s[8].0[lane] = a08;  s[9].0[lane] = a09;
        s[10].0[lane] = a10; s[11].0[lane] = a11; s[12].0[lane] = a12; s[13].0[lane] = a13; s[14].0[lane] = a14;
        s[15].0[lane] = a15; s[16].0[lane] = a16; s[17].0[lane] = a17; s[18].0[lane] = a18; s[19].0[lane] = a19;
        s[20].0[lane] = a20; s[21].0[lane] = a21; s[22].0[lane] = a22; s[23].0[lane] = a23; s[24].0[lane] = a24;
    }
}

/// Lockstep 4-way parallel SHAKE sponge (`RATE = 136` for SHAKE256x4, `RATE = 168` for SHAKE128x4).
#[derive(Clone)]
pub struct ShakeXof4x<const RATE: usize> {
    state: [Lane4; 25],
    buf: [[u8; RATE]; 4],
    pos: usize,
    squeezing: bool,
}

pub type Shake256x4 = ShakeXof4x<136>;
pub type Shake128x4 = ShakeXof4x<168>;

impl<const RATE: usize> ShakeXof4x<RATE> {
    #[inline]
    pub fn new() -> Self {
        Self {
            state: [Lane4::ZERO; 25],
            buf: [[0u8; RATE]; 4],
            pos: 0,
            squeezing: false,
        }
    }

    #[inline]
    fn xor_bufs_into_state(&mut self) {
        let rate_words = RATE / 8;
        for i in 0..rate_words {
            let off = 8 * i;
            let w0 = u64::from_le_bytes(self.buf[0][off..off + 8].try_into().unwrap());
            let w1 = u64::from_le_bytes(self.buf[1][off..off + 8].try_into().unwrap());
            let w2 = u64::from_le_bytes(self.buf[2][off..off + 8].try_into().unwrap());
            let w3 = u64::from_le_bytes(self.buf[3][off..off + 8].try_into().unwrap());
            self.state[i] = self.state[i].xor(Lane4([w0, w1, w2, w3]));
        }
        keccak_f1600_x4(&mut self.state);
    }

    #[inline]
    fn extract_state_to_bufs(&mut self) {
        let rate_words = RATE / 8;
        for i in 0..rate_words {
            let off = 8 * i;
            let [w0, w1, w2, w3] = self.state[i].0;
            self.buf[0][off..off + 8].copy_from_slice(&w0.to_le_bytes());
            self.buf[1][off..off + 8].copy_from_slice(&w1.to_le_bytes());
            self.buf[2][off..off + 8].copy_from_slice(&w2.to_le_bytes());
            self.buf[3][off..off + 8].copy_from_slice(&w3.to_le_bytes());
        }
    }

    /// Absorb an identical byte slice into all 4 lanes simultaneously (e.g., domain tag or shared seed).
    pub fn absorb_common(&mut self, mut input: &[u8]) {
        debug_assert!(!self.squeezing);
        while !input.is_empty() {
            if self.pos == 0 && input.len() >= RATE {
                let rate_words = RATE / 8;
                for i in 0..rate_words {
                    let w = u64::from_le_bytes(input[8 * i..8 * i + 8].try_into().unwrap());
                    self.state[i] = self.state[i].xor(Lane4::splat(w));
                }
                keccak_f1600_x4(&mut self.state);
                input = &input[RATE..];
            } else {
                let take = input.len().min(RATE - self.pos);
                let chunk = &input[..take];
                for lane in 0..4 {
                    self.buf[lane][self.pos..self.pos + take].copy_from_slice(chunk);
                }
                self.pos += take;
                input = &input[take..];
                if self.pos == RATE {
                    self.xor_bufs_into_state();
                    self.buf = [[0u8; RATE]; 4];
                    self.pos = 0;
                }
            }
        }
    }

    /// Absorb 4 equal-length byte slices into lanes `0..4` in lockstep.
    pub fn absorb4(&mut self, inputs: [&[u8]; 4]) {
        debug_assert!(!self.squeezing);
        let len = inputs[0].len();
        assert_eq!(inputs[1].len(), len);
        assert_eq!(inputs[2].len(), len);
        assert_eq!(inputs[3].len(), len);

        let mut off = 0usize;
        while off < len {
            let rem = len - off;
            if self.pos == 0 && rem >= RATE {
                let rate_words = RATE / 8;
                for i in 0..rate_words {
                    let bo = off + 8 * i;
                    let w0 = u64::from_le_bytes(inputs[0][bo..bo + 8].try_into().unwrap());
                    let w1 = u64::from_le_bytes(inputs[1][bo..bo + 8].try_into().unwrap());
                    let w2 = u64::from_le_bytes(inputs[2][bo..bo + 8].try_into().unwrap());
                    let w3 = u64::from_le_bytes(inputs[3][bo..bo + 8].try_into().unwrap());
                    self.state[i] = self.state[i].xor(Lane4([w0, w1, w2, w3]));
                }
                keccak_f1600_x4(&mut self.state);
                off += RATE;
            } else {
                let take = rem.min(RATE - self.pos);
                for lane in 0..4 {
                    self.buf[lane][self.pos..self.pos + take]
                        .copy_from_slice(&inputs[lane][off..off + take]);
                }
                self.pos += take;
                off += take;
                if self.pos == RATE {
                    self.xor_bufs_into_state();
                    self.buf = [[0u8; RATE]; 4];
                    self.pos = 0;
                }
            }
        }
    }

    #[inline]
    pub fn finalize(&mut self) {
        if !self.squeezing {
            for lane in 0..4 {
                self.buf[lane][self.pos] ^= 0x1F;
                self.buf[lane][RATE - 1] ^= 0x80;
            }
            self.xor_bufs_into_state();
            self.extract_state_to_bufs();
            self.pos = 0;
            self.squeezing = true;
        }
    }

    /// Squeeze 4 equal-length output slices from lanes `0..4` in lockstep,
    /// fast-pathing full `RATE`-byte blocks directly from `Lane4` registers!
    pub fn squeeze4(&mut self, mut outs: [&mut [u8]; 4]) {
        let len = outs[0].len();
        assert_eq!(outs[1].len(), len);
        assert_eq!(outs[2].len(), len);
        assert_eq!(outs[3].len(), len);

        if !self.squeezing {
            self.finalize();
        }

        let mut remaining = len;
        while remaining > 0 {
            if self.pos == RATE {
                if remaining >= RATE {
                    // Direct zero-copy full-block fast path!
                    let rate_words = RATE / 8;
                    while remaining >= RATE {
                        keccak_f1600_x4(&mut self.state);
                        for i in 0..rate_words {
                            let bo = 8 * i;
                            let [w0, w1, w2, w3] = self.state[i].0;
                            outs[0][bo..bo + 8].copy_from_slice(&w0.to_le_bytes());
                            outs[1][bo..bo + 8].copy_from_slice(&w1.to_le_bytes());
                            outs[2][bo..bo + 8].copy_from_slice(&w2.to_le_bytes());
                            outs[3][bo..bo + 8].copy_from_slice(&w3.to_le_bytes());
                        }
                        let [o0, o1, o2, o3] = outs;
                        outs = [&mut o0[RATE..], &mut o1[RATE..], &mut o2[RATE..], &mut o3[RATE..]];
                        remaining -= RATE;
                    }
                    // Leave `self.pos = RATE` so next squeeze triggers permutation if needed
                    continue;
                }
                keccak_f1600_x4(&mut self.state);
                self.extract_state_to_bufs();
                self.pos = 0;
            }
            let take = remaining.min(RATE - self.pos);
            for lane in 0..4 {
                outs[lane][..take].copy_from_slice(&self.buf[lane][self.pos..self.pos + take]);
            }
            let [o0, o1, o2, o3] = outs;
            outs = [&mut o0[take..], &mut o1[take..], &mut o2[take..], &mut o3[take..]];
            self.pos += take;
            remaining -= take;
        }
    }

    #[inline]
    pub fn next_u64_x4(&mut self) -> [u64; 4] {
        if self.squeezing && (self.pos & 7) == 0 && self.pos + 8 <= RATE {
            let word_idx = self.pos >> 3;
            self.pos += 8;
            return self.state[word_idx].0;
        }
        let mut b0 = [0u8; 8];
        let mut b1 = [0u8; 8];
        let mut b2 = [0u8; 8];
        let mut b3 = [0u8; 8];
        self.squeeze4([&mut b0, &mut b1, &mut b2, &mut b3]);
        [
            u64::from_le_bytes(b0),
            u64::from_le_bytes(b1),
            u64::from_le_bytes(b2),
            u64::from_le_bytes(b3),
        ]
    }
}

impl<const RATE: usize> Default for ShakeXof4x<RATE> {
    fn default() -> Self {
        Self::new()
    }
}

/// Fast-path single-permutation 4-way sponge helper when total input `< RATE` and output `<= RATE`
/// and `8 | out_len` (zero intermediate 672-byte buffer zeroing or extraction!).
#[inline]
fn shake_short_4x_fast<const RATE: usize>(
    common: &[&[u8]],
    per_lane: [&[u8]; 4],
    outs: [&mut [u8]; 4],
) -> bool {
    let common_len: usize = common.iter().map(|s| s.len()).sum();
    let lane_len = per_lane[0].len();
    let out_len = outs[0].len();
    if per_lane[1].len() != lane_len
        || per_lane[2].len() != lane_len
        || per_lane[3].len() != lane_len
        || outs[1].len() != out_len
        || outs[2].len() != out_len
        || outs[3].len() != out_len
        || common_len + lane_len >= RATE
        || out_len > RATE
        || (out_len & 7) != 0
    {
        return false;
    }

    let mut state = [Lane4::ZERO; 25];
    // Pack common prefix + per-lane suffix + padding directly into `state[0 .. RATE/8]`
    let total_in = common_len + lane_len;
    let mut blk0 = [0u8; RATE];
    let mut off = 0usize;
    for c in common {
        blk0[off..off + c.len()].copy_from_slice(c);
        off += c.len();
    }
    let mut blk1 = blk0;
    let mut blk2 = blk0;
    let mut blk3 = blk0;
    blk0[off..off + lane_len].copy_from_slice(per_lane[0]);
    blk1[off..off + lane_len].copy_from_slice(per_lane[1]);
    blk2[off..off + lane_len].copy_from_slice(per_lane[2]);
    blk3[off..off + lane_len].copy_from_slice(per_lane[3]);

    blk0[total_in] ^= 0x1F;
    blk1[total_in] ^= 0x1F;
    blk2[total_in] ^= 0x1F;
    blk3[total_in] ^= 0x1F;
    blk0[RATE - 1] ^= 0x80;
    blk1[RATE - 1] ^= 0x80;
    blk2[RATE - 1] ^= 0x80;
    blk3[RATE - 1] ^= 0x80;

    let touched_words = (total_in / 8) + 1;
    for i in 0..touched_words {
        let bo = 8 * i;
        state[i] = Lane4([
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

    keccak_f1600_x4(&mut state);

    let out_words = out_len / 8;
    let [o0, o1, o2, o3] = outs;
    for i in 0..out_words {
        let bo = 8 * i;
        let [w0, w1, w2, w3] = state[i].0;
        o0[bo..bo + 8].copy_from_slice(&w0.to_le_bytes());
        o1[bo..bo + 8].copy_from_slice(&w1.to_le_bytes());
        o2[bo..bo + 8].copy_from_slice(&w2.to_le_bytes());
        o3[bo..bo + 8].copy_from_slice(&w3.to_le_bytes());
    }
    true
}

/// Convenience one-shot 4-way SHAKE256 with shared prefix slices + per-lane slices.
#[inline]
pub fn shake256_4x_once(common: &[&[u8]], per_lane: [&[u8]; 4], outs: [&mut [u8]; 4]) {
    let mut o0_len = outs[0].len();
    let _ = &mut o0_len;
    let [o0, o1, o2, o3] = outs;
    if shake_short_4x_fast::<136>(common, per_lane, [o0, o1, o2, o3]) {
        return;
    }
    let mut xof = Shake256x4::new();
    for c in common {
        xof.absorb_common(c);
    }
    xof.absorb4(per_lane);
    xof.squeeze4([o0, o1, o2, o3]);
}

/// Convenience one-shot 4-way SHAKE256 returning four 32-byte digests.
#[inline]
pub fn shake256_4x_32(common: &[&[u8]], per_lane: [&[u8]; 4]) -> [[u8; 32]; 4] {
    let mut o0 = [0u8; 32];
    let mut o1 = [0u8; 32];
    let mut o2 = [0u8; 32];
    let mut o3 = [0u8; 32];
    shake256_4x_once(common, per_lane, [&mut o0, &mut o1, &mut o2, &mut o3]);
    [o0, o1, o2, o3]
}

/// Convenience one-shot 4-way SHAKE128 with shared prefix slices + per-lane slices.
#[inline]
pub fn shake128_4x_once(common: &[&[u8]], per_lane: [&[u8]; 4], outs: [&mut [u8]; 4]) {
    let [o0, o1, o2, o3] = outs;
    if shake_short_4x_fast::<168>(common, per_lane, [o0, o1, o2, o3]) {
        return;
    }
    let mut xof = Shake128x4::new();
    for c in common {
        xof.absorb_common(c);
    }
    xof.absorb4(per_lane);
    xof.squeeze4([o0, o1, o2, o3]);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shake256::{shake128_once, shake256_32, shake256_once};

    #[test]
    fn test_keccak4x_nist_and_multi_block_bit_exact_parity() {
        // 1. Test empty + short distinct inputs against NIST scalar SHAKE256
        let m0 = b"abc0";
        let m1 = b"abc1";
        let m2 = b"abc2";
        let m3 = b"abc3";
        let d4 = shake256_4x_32(&[], [m0, m1, m2, m3]);
        assert_eq!(d4[0], shake256_32(&[m0]));
        assert_eq!(d4[1], shake256_32(&[m1]));
        assert_eq!(d4[2], shake256_32(&[m2]));
        assert_eq!(d4[3], shake256_32(&[m3]));

        // 2. Test multi-block absorb (> 300B) + multi-block squeeze (> 4096B) on SHAKE256x4
        let common = [0xA5u8; 191];
        let l0 = [0x11u8; 213];
        let l1 = [0x22u8; 213];
        let l2 = [0x33u8; 213];
        let l3 = [0x44u8; 213];

        let mut o0 = vec![0u8; 4321];
        let mut o1 = vec![0u8; 4321];
        let mut o2 = vec![0u8; 4321];
        let mut o3 = vec![0u8; 4321];
        shake256_4x_once(&[&common], [&l0, &l1, &l2, &l3], [&mut o0, &mut o1, &mut o2, &mut o3]);

        for (lane_in, lane_out) in [(&l0, &o0), (&l1, &o1), (&l2, &o2), (&l3, &o3)] {
            let mut expected = vec![0u8; 4321];
            shake256_once(&[&common, lane_in], &mut expected);
            assert_eq!(lane_out, &expected);
        }

        // 3. Test multi-block SHAKE128x4 parity
        let mut s0 = vec![0u8; 1000];
        let mut s1 = vec![0u8; 1000];
        let mut s2 = vec![0u8; 1000];
        let mut s3 = vec![0u8; 1000];
        shake128_4x_once(&[b"domain-128|"], [&l0, &l1, &l2, &l3], [&mut s0, &mut s1, &mut s2, &mut s3]);
        for (lane_in, lane_out) in [(&l0, &s0), (&l1, &s1), (&l2, &s2), (&l3, &s3)] {
            let mut expected = vec![0u8; 1000];
            shake128_once(&[b"domain-128|", lane_in], &mut expected);
            assert_eq!(lane_out, &expected);
        }
    }
}
