//! Pure Safe-Rust (`#![forbid(unsafe_code)]`, 0 external crates)
//! True Lane-Parallel AVX2-Auto-Vectorizable `Keccak-f[1600]x4` (`Lane4([u64; 4])`, 32B aligned)
//! and `Keccak-f[1600]x8` (`8`-way batch sponge) for FIPS-202 `SHAKE128` / `SHAKE256`.

use crate::shake256::RC;

/// 32-byte aligned 4-lane 64-bit vector (`256` bits = 1 AVX2 `ymm` register).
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

    /// Computes `(!self) & rhs` across all 4 lanes (lowers directly to AVX2 `vpandn`).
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
fn keccak_round_rowwise_4x(src: &[Lane4; 25], dst: &mut [Lane4; 25], rc: u64) {
    // Lane-loop ping-pong across `src -> dst` triggers LLVM LoopVectorize into
    // pure 256-bit AVX2 (`vpxor`/`vpandn`/`vpsllq`/`vpsrlq`/`vpor`/`vpshufb`)
    // with ZERO `rorx` domain crossings; row-wise Chi caps live registers under 16 YMMs.
    for l in 0..4 {
        let c0 = src[0].0[l] ^ src[5].0[l] ^ src[10].0[l] ^ src[15].0[l] ^ src[20].0[l];
        let c1 = src[1].0[l] ^ src[6].0[l] ^ src[11].0[l] ^ src[16].0[l] ^ src[21].0[l];
        let c2 = src[2].0[l] ^ src[7].0[l] ^ src[12].0[l] ^ src[17].0[l] ^ src[22].0[l];
        let c3 = src[3].0[l] ^ src[8].0[l] ^ src[13].0[l] ^ src[18].0[l] ^ src[23].0[l];
        let c4 = src[4].0[l] ^ src[9].0[l] ^ src[14].0[l] ^ src[19].0[l] ^ src[24].0[l];
        let d0 = c4 ^ ((c1 << 1) ^ (c1 >> 63));
        let d1 = c0 ^ ((c2 << 1) ^ (c2 >> 63));
        let d2 = c1 ^ ((c3 << 1) ^ (c3 >> 63));
        let d3 = c2 ^ ((c4 << 1) ^ (c4 >> 63));
        let d4 = c3 ^ ((c0 << 1) ^ (c0 >> 63));

        // Chi row 0
        let b0 = src[0].0[l] ^ d0;
        let x = src[6].0[l] ^ d1; let b1 = (x << 44) ^ (x >> 20);
        let x = src[12].0[l] ^ d2; let b2 = (x << 43) ^ (x >> 21);
        let x = src[18].0[l] ^ d3; let b3 = (x << 21) ^ (x >> 43);
        let x = src[24].0[l] ^ d4; let b4 = (x << 14) ^ (x >> 50);
        dst[0].0[l] = b0 ^ ((!b1) & b2) ^ rc;
        dst[1].0[l] = b1 ^ ((!b2) & b3);
        dst[2].0[l] = b2 ^ ((!b3) & b4);
        dst[3].0[l] = b3 ^ ((!b4) & b0);
        dst[4].0[l] = b4 ^ ((!b0) & b1);

        // Chi row 1
        let x = src[3].0[l] ^ d3; let b0 = (x << 28) ^ (x >> 36);
        let x = src[9].0[l] ^ d4; let b1 = (x << 20) ^ (x >> 44);
        let x = src[10].0[l] ^ d0; let b2 = (x << 3) ^ (x >> 61);
        let x = src[16].0[l] ^ d1; let b3 = (x << 45) ^ (x >> 19);
        let x = src[22].0[l] ^ d2; let b4 = (x << 61) ^ (x >> 3);
        dst[5].0[l] = b0 ^ ((!b1) & b2);
        dst[6].0[l] = b1 ^ ((!b2) & b3);
        dst[7].0[l] = b2 ^ ((!b3) & b4);
        dst[8].0[l] = b3 ^ ((!b4) & b0);
        dst[9].0[l] = b4 ^ ((!b0) & b1);

        // Chi row 2
        let x = src[1].0[l] ^ d1; let b0 = (x << 1) ^ (x >> 63);
        let x = src[7].0[l] ^ d2; let b1 = (x << 6) ^ (x >> 58);
        let x = src[13].0[l] ^ d3; let b2 = (x << 25) ^ (x >> 39);
        let x = src[19].0[l] ^ d4; let b3 = (x << 8) ^ (x >> 56);
        let x = src[20].0[l] ^ d0; let b4 = (x << 18) ^ (x >> 46);
        dst[10].0[l] = b0 ^ ((!b1) & b2);
        dst[11].0[l] = b1 ^ ((!b2) & b3);
        dst[12].0[l] = b2 ^ ((!b3) & b4);
        dst[13].0[l] = b3 ^ ((!b4) & b0);
        dst[14].0[l] = b4 ^ ((!b0) & b1);

        // Chi row 3
        let x = src[4].0[l] ^ d4; let b0 = (x << 27) ^ (x >> 37);
        let x = src[5].0[l] ^ d0; let b1 = (x << 36) ^ (x >> 28);
        let x = src[11].0[l] ^ d1; let b2 = (x << 10) ^ (x >> 54);
        let x = src[17].0[l] ^ d2; let b3 = (x << 15) ^ (x >> 49);
        let x = src[23].0[l] ^ d3; let b4 = (x << 56) ^ (x >> 8);
        dst[15].0[l] = b0 ^ ((!b1) & b2);
        dst[16].0[l] = b1 ^ ((!b2) & b3);
        dst[17].0[l] = b2 ^ ((!b3) & b4);
        dst[18].0[l] = b3 ^ ((!b4) & b0);
        dst[19].0[l] = b4 ^ ((!b0) & b1);

        // Chi row 4
        let x = src[2].0[l] ^ d2; let b0 = (x << 62) ^ (x >> 2);
        let x = src[8].0[l] ^ d3; let b1 = (x << 55) ^ (x >> 9);
        let x = src[14].0[l] ^ d4; let b2 = (x << 39) ^ (x >> 25);
        let x = src[15].0[l] ^ d0; let b3 = (x << 41) ^ (x >> 23);
        let x = src[21].0[l] ^ d1; let b4 = (x << 2) ^ (x >> 62);
        dst[20].0[l] = b0 ^ ((!b1) & b2);
        dst[21].0[l] = b1 ^ ((!b2) & b3);
        dst[22].0[l] = b2 ^ ((!b3) & b4);
        dst[23].0[l] = b3 ^ ((!b4) & b0);
        dst[24].0[l] = b4 ^ ((!b0) & b1);
    }
}

/// True 4-way lane-parallel `Keccak-f[1600]` permutation in pure safe Rust (`#![forbid(unsafe_code)]`).
/// Uses row-wise 2-round ping-pong over aligned `[Lane4; 25]` so LLVM emits native 256-bit AVX2
/// `ymm` operations (`vpxor`, `vpandn`, `vpsllq`, `vpsrlq`, `vpor`, `vpshufb`) with ZERO `rorx`.
#[inline(never)]
pub fn keccak_f1600_x4(s: &mut [Lane4; 25]) {
    let mut tmp = [Lane4::ZERO; 25];
    for r in 0..12 {
        keccak_round_rowwise_4x(s, &mut tmp, RC[2 * r]);
        keccak_round_rowwise_4x(&tmp, s, RC[2 * r + 1]);
    }
}

/// 8-way Keccak state (`2 x Lane4` = 8 parallel FIPS-202 instances, zero YMM register spill on AVX2!).
#[derive(Clone, Copy)]
pub struct State8 {
    pub lo: [Lane4; 25],
    pub hi: [Lane4; 25],
}

impl State8 {
    pub const ZERO: Self = Self {
        lo: [Lane4::ZERO; 25],
        hi: [Lane4::ZERO; 25],
    };
}

#[inline(always)]
pub fn keccak_f1600_x8(s: &mut State8) {
    keccak_f1600_x4(&mut s.lo);
    keccak_f1600_x4(&mut s.hi);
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
                for (buf_lane, in_lane) in self.buf.iter_mut().zip(inputs.iter()) {
                    buf_lane[self.pos..self.pos + take]
                        .copy_from_slice(&in_lane[off..off + take]);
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
                    continue;
                }
                keccak_f1600_x4(&mut self.state);
                self.extract_state_to_bufs();
                self.pos = 0;
            }
            let take = remaining.min(RATE - self.pos);
            for (out_lane, buf_lane) in outs.iter_mut().zip(self.buf.iter()) {
                out_lane[..take].copy_from_slice(&buf_lane[self.pos..self.pos + take]);
            }
            let [o0, o1, o2, o3] = outs;
            outs = [&mut o0[take..], &mut o1[take..], &mut o2[take..], &mut o3[take..]];
            self.pos += take;
            remaining -= take;
        }
    }
}

impl<const RATE: usize> Default for ShakeXof4x<RATE> {
    fn default() -> Self {
        Self::new()
    }
}

/// Single-permutation fast path supporting ANY `out_len <= RATE` (including non-multiples of 8
/// such as `out_len = 70, 75, 85, 90, 100` bytes in Axis 5A leaf expansion!) and multi-block squeeze!
#[inline]
fn shake_short_in_4x_fast<const RATE: usize>(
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
    {
        return false;
    }

    let mut state = [Lane4::ZERO; 25];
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

    let [mut o0, mut o1, mut o2, mut o3] = outs;
    let mut rem = out_len;
    while rem > 0 {
        keccak_f1600_x4(&mut state);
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
    true
}

/// Pre-prepared common-prefix 4-way single-absorb sponge template (avoids rebuilding `blk0`
/// across tens of thousands of leaves / grinding nonces with identical domain+salt prefix!).
#[derive(Clone, Copy)]
pub struct ShortPrefix4x<const RATE: usize> {
    base_words: [u64; 21],
    base_blk: [u8; RATE],
    prefix_len: usize,
}

impl<const RATE: usize> ShortPrefix4x<RATE> {
    pub fn new(common: &[&[u8]]) -> Self {
        assert!(RATE <= 168 && RATE % 8 == 0);
        let mut base_blk = [0u8; RATE];
        let mut off = 0usize;
        for c in common {
            assert!(off + c.len() < RATE, "ShortPrefix4x overflow");
            base_blk[off..off + c.len()].copy_from_slice(c);
            off += c.len();
        }
        let mut base_words = [0u64; 21];
        let rate_words = RATE / 8;
        for (i, w) in base_words.iter_mut().enumerate().take(rate_words) {
            let bo = 8 * i;
            *w = u64::from_le_bytes(base_blk[bo..bo + 8].try_into().unwrap());
        }
        Self {
            base_words,
            base_blk,
            prefix_len: off,
        }
    }

    /// Packs common prefix + per-lane `(idx: u32, seed: &[u8; 16])` + `0x1F` + `0x80` directly
    /// into `[Lane4; 25]` words with ZERO `[u8; RATE]` x 4 copies.
    #[inline(always)]
    fn build_u32_seed16_state(&self, idxs: [u32; 4], seeds: [&[u8; 16]; 4]) -> [Lane4; 25] {
        debug_assert!(self.prefix_len + 20 < RATE);
        let mut state = [Lane4::ZERO; 25];
        let w0 = self.prefix_len >> 3;
        let shift = (self.prefix_len & 7) << 3;
        for (i, st) in state.iter_mut().enumerate().take(w0 + 1) {
            *st = Lane4::splat(self.base_words[i]);
        }
        let last_w = (RATE / 8) - 1;
        state[last_w].0[0] ^= 0x80u64 << 56;
        state[last_w].0[1] ^= 0x80u64 << 56;
        state[last_w].0[2] ^= 0x80u64 << 56;
        state[last_w].0[3] ^= 0x80u64 << 56;

        let mut p0 = [0u64; 4];
        let mut p1 = [0u64; 4];
        let mut p2 = [0u64; 4];
        for lane in 0..4 {
            let s_lo = u64::from_le_bytes(seeds[lane][0..8].try_into().unwrap());
            let s_hi = u64::from_le_bytes(seeds[lane][8..16].try_into().unwrap());
            p0[lane] = (idxs[lane] as u64) | (s_lo << 32);
            p1[lane] = (s_lo >> 32) | (s_hi << 32);
            p2[lane] = (s_hi >> 32) | (0x1Fu64 << 32);
        }
        if shift == 0 {
            state[w0] = state[w0].xor(Lane4(p0));
            state[w0 + 1] = state[w0 + 1].xor(Lane4(p1));
            state[w0 + 2] = state[w0 + 2].xor(Lane4(p2));
        } else {
            let rsh = 64 - shift;
            state[w0] = state[w0].xor(Lane4([p0[0] << shift, p0[1] << shift, p0[2] << shift, p0[3] << shift]));
            state[w0 + 1] = state[w0 + 1].xor(Lane4([
                (p1[0] << shift) | (p0[0] >> rsh),
                (p1[1] << shift) | (p0[1] >> rsh),
                (p1[2] << shift) | (p0[2] >> rsh),
                (p1[3] << shift) | (p0[3] >> rsh),
            ]));
            state[w0 + 2] = state[w0 + 2].xor(Lane4([
                (p2[0] << shift) | (p1[0] >> rsh),
                (p2[1] << shift) | (p1[1] >> rsh),
                (p2[2] << shift) | (p1[2] >> rsh),
                (p2[3] << shift) | (p1[3] >> rsh),
            ]));
            let v3 = Lane4([p2[0] >> rsh, p2[1] >> rsh, p2[2] >> rsh, p2[3] >> rsh]);
            state[w0 + 3] = state[w0 + 3].xor(v3);
        }
        state
    }

    /// Ultra-fast `H_BTree` specialization: 20-byte `(idx, seed16)` per-lane input -> `32 B` (`(Seed16, Seed16)`) per lane.
    #[inline(always)]
    pub fn eval_u32_seed16_to_32b_4x(
        &self,
        idxs: [u32; 4],
        seeds: [&[u8; 16]; 4],
    ) -> [([u8; 16], [u8; 16]); 4] {
        let mut state = self.build_u32_seed16_state(idxs, seeds);
        keccak_f1600_x4(&mut state);
        let mut out = [([0u8; 16], [0u8; 16]); 4];
        for (lane, slot) in out.iter_mut().enumerate() {
            slot.0[0..8].copy_from_slice(&state[0].0[lane].to_le_bytes());
            slot.0[8..16].copy_from_slice(&state[1].0[lane].to_le_bytes());
            slot.1[0..8].copy_from_slice(&state[2].0[lane].to_le_bytes());
            slot.1[8..16].copy_from_slice(&state[3].0[lane].to_le_bytes());
        }
        out
    }

    /// Zero-copy `H_Leaf` specialization: 20-byte `(idx, seed16)` per-lane input -> arbitrary `outs` (`<= 168 B` or larger).
    #[inline(always)]
    pub fn eval_u32_seed16_4x(
        &self,
        idxs: [u32; 4],
        seeds: [&[u8; 16]; 4],
        outs: [&mut [u8]; 4],
    ) {
        let mut state = self.build_u32_seed16_state(idxs, seeds);
        let [mut o0, mut o1, mut o2, mut o3] = outs;
        let mut rem = o0.len();
        while rem > 0 {
            keccak_f1600_x4(&mut state);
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

    /// Zero-copy `H_Grind` specialization: 4-byte `u32` nonce per lane, returning the raw squeezed
    /// `Keccak-f[1600]x4` state so callers check `w_mask` on `state[0]` before extracting digest bytes.
    #[inline(always)]
    pub fn eval_u32_state_4x(&self, nonces: [u32; 4]) -> [Lane4; 25] {
        debug_assert!(self.prefix_len + 4 < RATE);
        let mut state = [Lane4::ZERO; 25];
        let w0 = self.prefix_len >> 3;
        let shift = (self.prefix_len & 7) << 3;
        for (i, st) in state.iter_mut().enumerate().take(w0 + 1) {
            *st = Lane4::splat(self.base_words[i]);
        }
        let last_w = (RATE / 8) - 1;
        state[last_w].0[0] ^= 0x80u64 << 56;
        state[last_w].0[1] ^= 0x80u64 << 56;
        state[last_w].0[2] ^= 0x80u64 << 56;
        state[last_w].0[3] ^= 0x80u64 << 56;

        let p0 = [
            (nonces[0] as u64) | (0x1Fu64 << 32),
            (nonces[1] as u64) | (0x1Fu64 << 32),
            (nonces[2] as u64) | (0x1Fu64 << 32),
            (nonces[3] as u64) | (0x1Fu64 << 32),
        ];
        if shift == 0 {
            state[w0] = state[w0].xor(Lane4(p0));
        } else {
            let rsh = 64 - shift;
            state[w0] = state[w0].xor(Lane4([p0[0] << shift, p0[1] << shift, p0[2] << shift, p0[3] << shift]));
            state[w0 + 1] = state[w0 + 1].xor(Lane4([p0[0] >> rsh, p0[1] >> rsh, p0[2] >> rsh, p0[3] >> rsh]));
        }
        keccak_f1600_x4(&mut state);
        state
    }

    #[inline(always)]
    pub fn extract_lane_bytes(state: &[Lane4; 25], lane: usize, out: &mut [u8]) {
        debug_assert!(out.len() <= RATE);
        let full_words = out.len() >> 3;
        for (i, st_word) in state.iter().enumerate().take(full_words) {
            let bo = 8 * i;
            out[bo..bo + 8].copy_from_slice(&st_word.0[lane].to_le_bytes());
        }
        let tail = out.len() & 7;
        if tail != 0 {
            let bo = 8 * full_words;
            out[bo..bo + tail].copy_from_slice(&state[full_words].0[lane].to_le_bytes()[..tail]);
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

        let [mut o0, mut o1, mut o2, mut o3] = outs;
        let mut rem = o0.len();
        while rem > 0 {
            keccak_f1600_x4(&mut state);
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

#[inline]
pub fn shake256_4x_once(common: &[&[u8]], per_lane: [&[u8]; 4], outs: [&mut [u8]; 4]) {
    let [o0, o1, o2, o3] = outs;
    if shake_short_in_4x_fast::<136>(common, per_lane, [o0, o1, o2, o3]) {
        return;
    }
    let mut xof = Shake256x4::new();
    for c in common {
        xof.absorb_common(c);
    }
    xof.absorb4(per_lane);
    xof.squeeze4([o0, o1, o2, o3]);
}

#[inline]
pub fn shake128_4x_once(common: &[&[u8]], per_lane: [&[u8]; 4], outs: [&mut [u8]; 4]) {
    let [o0, o1, o2, o3] = outs;
    if shake_short_in_4x_fast::<168>(common, per_lane, [o0, o1, o2, o3]) {
        return;
    }
    let mut xof = Shake128x4::new();
    for c in common {
        xof.absorb_common(c);
    }
    xof.absorb4(per_lane);
    xof.squeeze4([o0, o1, o2, o3]);
}

#[inline]
pub fn shake256_8x_once(common: &[&[u8]], per_lane: [&[u8]; 8], outs: [&mut [u8]; 8]) {
    let [o0, o1, o2, o3, o4, o5, o6, o7] = outs;
    shake256_4x_once(common, [per_lane[0], per_lane[1], per_lane[2], per_lane[3]], [o0, o1, o2, o3]);
    shake256_4x_once(common, [per_lane[4], per_lane[5], per_lane[6], per_lane[7]], [o4, o5, o6, o7]);
}

#[inline]
pub fn shake128_8x_once(common: &[&[u8]], per_lane: [&[u8]; 8], outs: [&mut [u8]; 8]) {
    let [o0, o1, o2, o3, o4, o5, o6, o7] = outs;
    shake128_4x_once(common, [per_lane[0], per_lane[1], per_lane[2], per_lane[3]], [o0, o1, o2, o3]);
    shake128_4x_once(common, [per_lane[4], per_lane[5], per_lane[6], per_lane[7]], [o4, o5, o6, o7]);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shake256::{shake128_once, shake256_once};

    #[test]
    fn test_keccak_4x_8x_bit_exact_with_scalar_including_odd_lengths() {
        for out_len in [4usize, 16, 20, 32, 70, 75, 85, 90, 100, 136, 168, 250, 500] {
            let mut ref_outs = vec![vec![0u8; out_len]; 8];
            let inputs = [
                b"lane-000".as_slice(),
                b"lane-111",
                b"lane-222",
                b"lane-333",
                b"lane-444",
                b"lane-555",
                b"lane-666",
                b"lane-777",
            ];
            for i in 0..8 {
                shake128_once(&[b"TestDomain|", b"Salt16Bytes01234", inputs[i]], &mut ref_outs[i]);
            }
            let mut o0 = vec![0u8; out_len];
            let mut o1 = vec![0u8; out_len];
            let mut o2 = vec![0u8; out_len];
            let mut o3 = vec![0u8; out_len];
            let mut o4 = vec![0u8; out_len];
            let mut o5 = vec![0u8; out_len];
            let mut o6 = vec![0u8; out_len];
            let mut o7 = vec![0u8; out_len];
            shake128_8x_once(
                &[b"TestDomain|", b"Salt16Bytes01234"],
                inputs,
                [&mut o0, &mut o1, &mut o2, &mut o3, &mut o4, &mut o5, &mut o6, &mut o7],
            );
            for (got, exp) in [&o0, &o1, &o2, &o3, &o4, &o5, &o6, &o7].into_iter().zip(ref_outs.iter()) {
                assert_eq!(got, exp, "shake128_8x mismatch at out_len={}", out_len);
            }

            // Also verify shake256_4x_once
            let mut r256 = vec![vec![0u8; out_len]; 4];
            for i in 0..4 {
                shake256_once(&[b"Test256|", inputs[i]], &mut r256[i]);
            }
            shake256_4x_once(
                &[b"Test256|"],
                [inputs[0], inputs[1], inputs[2], inputs[3]],
                [&mut o0, &mut o1, &mut o2, &mut o3],
            );
            for (got, exp) in [&o0, &o1, &o2, &o3].into_iter().zip(r256.iter()) {
                assert_eq!(got, exp, "shake256_4x mismatch at out_len={}", out_len);
            }
        }
    }

    #[test]
    fn test_short_prefix_word_fastpaths_match_scalar_all_alignments_and_rate_boundary() {
        let seeds: [[u8; 16]; 4] = [
            [0x11; 16],
            [0x22; 16],
            [0x33; 16],
            [0x44; 16],
        ];
        let idxs = [17u32, 1024, 65535, 1_000_007];
        for pref_len in [0usize, 1, 7, 8, 35, 47, 64, 131, 147] {
            let pref: Vec<u8> = (0..pref_len).map(|i| (i as u8).wrapping_mul(37).wrapping_add(1)).collect();
            if pref_len + 20 < 168 {
                let sp128 = ShortPrefix4x::<168>::new(&[&pref]);
                let out_32 = sp128.eval_u32_seed16_to_32b_4x(idxs, [&seeds[0], &seeds[1], &seeds[2], &seeds[3]]);
                for l in 0..4 {
                    let mut exp = [0u8; 32];
                    shake128_once(&[&pref, &idxs[l].to_le_bytes(), &seeds[l]], &mut exp);
                    let mut got = [0u8; 32];
                    got[..16].copy_from_slice(&out_32[l].0);
                    got[16..].copy_from_slice(&out_32[l].1);
                    assert_eq!(got, exp, "eval_u32_seed16_to_32b_4x mismatch at pref_len={}", pref_len);
                }

                for out_len in [32usize, 70, 73, 168] {
                    let mut o0 = vec![0u8; out_len];
                    let mut o1 = vec![0u8; out_len];
                    let mut o2 = vec![0u8; out_len];
                    let mut o3 = vec![0u8; out_len];
                    sp128.eval_u32_seed16_4x(
                        idxs,
                        [&seeds[0], &seeds[1], &seeds[2], &seeds[3]],
                        [&mut o0, &mut o1, &mut o2, &mut o3],
                    );
                    for (l, got) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                        let mut exp = vec![0u8; out_len];
                        shake128_once(&[&pref, &idxs[l].to_le_bytes(), &seeds[l]], &mut exp);
                        assert_eq!(got, &exp, "eval_u32_seed16_4x mismatch at pref_len={} out_len={}", pref_len, out_len);
                    }
                }
            }
            if pref_len + 4 < 136 {
                let sp256 = ShortPrefix4x::<136>::new(&[&pref]);
                let st = sp256.eval_u32_state_4x(idxs);
                for (l, &idx) in idxs.iter().enumerate() {
                    for n_bytes in [4usize, 19, 20, 21, 32] {
                        let mut got = vec![0u8; n_bytes];
                        ShortPrefix4x::<136>::extract_lane_bytes(&st, l, &mut got);
                        let mut exp = vec![0u8; n_bytes];
                        shake256_once(&[&pref, &idx.to_le_bytes()], &mut exp);
                        assert_eq!(got, exp, "eval_u32_state_4x mismatch at pref_len={} n_bytes={}", pref_len, n_bytes);
                    }
                }
            }
        }
    }
}
