//! Self-contained FIPS-202 Keccak-f[1600] sponge and SHAKE128 / SHAKE256 XOF.
//! Zero external dependencies, `#![forbid(unsafe_code)]` clean, constant-time permutation.
//! Inherited directly from `orthos_rs::shake256`.

const RC: [u64; 24] = [
    0x0000_0000_0000_0001, 0x0000_0000_0000_8082,
    0x8000_0000_0000_808a, 0x8000_0000_8000_8000,
    0x0000_0000_0000_808b, 0x0000_0000_8000_0001,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8009,
    0x0000_0000_0000_008a, 0x0000_0000_0000_0088,
    0x0000_0000_8000_8009, 0x0000_0000_8000_000a,
    0x0000_0000_8000_808b, 0x8000_0000_0000_008b,
    0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080,
    0x0000_0000_0000_800a, 0x8000_0000_8000_000a,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080,
    0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];

#[inline(always)]
pub fn keccak_f1600(s: &mut [u64; 25]) {
    let mut a00 = s[0];  let mut a01 = s[1];  let mut a02 = s[2];  let mut a03 = s[3];  let mut a04 = s[4];
    let mut a05 = s[5];  let mut a06 = s[6];  let mut a07 = s[7];  let mut a08 = s[8];  let mut a09 = s[9];
    let mut a10 = s[10]; let mut a11 = s[11]; let mut a12 = s[12]; let mut a13 = s[13]; let mut a14 = s[14];
    let mut a15 = s[15]; let mut a16 = s[16]; let mut a17 = s[17]; let mut a18 = s[18]; let mut a19 = s[19];
    let mut a20 = s[20]; let mut a21 = s[21]; let mut a22 = s[22]; let mut a23 = s[23]; let mut a24 = s[24];

    for &rc in &RC {
        // Theta
        let c0 = a00 ^ a05 ^ a10 ^ a15 ^ a20;
        let c1 = a01 ^ a06 ^ a11 ^ a16 ^ a21;
        let c2 = a02 ^ a07 ^ a12 ^ a17 ^ a22;
        let c3 = a03 ^ a08 ^ a13 ^ a18 ^ a23;
        let c4 = a04 ^ a09 ^ a14 ^ a19 ^ a24;

        let d0 = c4 ^ c1.rotate_left(1);
        let d1 = c0 ^ c2.rotate_left(1);
        let d2 = c1 ^ c3.rotate_left(1);
        let d3 = c2 ^ c4.rotate_left(1);
        let d4 = c3 ^ c0.rotate_left(1);

        a00 ^= d0; a05 ^= d0; a10 ^= d0; a15 ^= d0; a20 ^= d0;
        a01 ^= d1; a06 ^= d1; a11 ^= d1; a16 ^= d1; a21 ^= d1;
        a02 ^= d2; a07 ^= d2; a12 ^= d2; a17 ^= d2; a22 ^= d2;
        a03 ^= d3; a08 ^= d3; a13 ^= d3; a18 ^= d3; a23 ^= d3;
        a04 ^= d4; a09 ^= d4; a14 ^= d4; a19 ^= d4; a24 ^= d4;

        // Rho + Pi (fully unrolled constant rotations)
        let b00 = a00;
        let b10 = a01.rotate_left(1);
        let b07 = a10.rotate_left(3);
        let b11 = a07.rotate_left(6);
        let b17 = a11.rotate_left(10);
        let b18 = a17.rotate_left(15);
        let b03 = a18.rotate_left(21);
        let b05 = a03.rotate_left(28);
        let b16 = a05.rotate_left(36);
        let b08 = a16.rotate_left(45);
        let b21 = a08.rotate_left(55);
        let b24 = a21.rotate_left(2);
        let b04 = a24.rotate_left(14);
        let b15 = a04.rotate_left(27);
        let b23 = a15.rotate_left(41);
        let b19 = a23.rotate_left(56);
        let b13 = a19.rotate_left(8);
        let b12 = a13.rotate_left(25);
        let b02 = a12.rotate_left(43);
        let b20 = a02.rotate_left(62);
        let b14 = a20.rotate_left(18);
        let b22 = a14.rotate_left(39);
        let b09 = a22.rotate_left(61);
        let b06 = a09.rotate_left(20);
        let b01 = a06.rotate_left(44);

        // Chi + Iota
        a00 = b00 ^ ((!b01) & b02) ^ rc;
        a01 = b01 ^ ((!b02) & b03);
        a02 = b02 ^ ((!b03) & b04);
        a03 = b03 ^ ((!b04) & b00);
        a04 = b04 ^ ((!b00) & b01);

        a05 = b05 ^ ((!b06) & b07);
        a06 = b06 ^ ((!b07) & b08);
        a07 = b07 ^ ((!b08) & b09);
        a08 = b08 ^ ((!b09) & b05);
        a09 = b09 ^ ((!b05) & b06);

        a10 = b10 ^ ((!b11) & b12);
        a11 = b11 ^ ((!b12) & b13);
        a12 = b12 ^ ((!b13) & b14);
        a13 = b13 ^ ((!b14) & b10);
        a14 = b14 ^ ((!b10) & b11);

        a15 = b15 ^ ((!b16) & b17);
        a16 = b16 ^ ((!b17) & b18);
        a17 = b17 ^ ((!b18) & b19);
        a18 = b18 ^ ((!b19) & b15);
        a19 = b19 ^ ((!b15) & b16);

        a20 = b20 ^ ((!b21) & b22);
        a21 = b21 ^ ((!b22) & b23);
        a22 = b22 ^ ((!b23) & b24);
        a23 = b23 ^ ((!b24) & b20);
        a24 = b24 ^ ((!b20) & b21);
    }

    s[0] = a00;  s[1] = a01;  s[2] = a02;  s[3] = a03;  s[4] = a04;
    s[5] = a05;  s[6] = a06;  s[7] = a07;  s[8] = a08;  s[9] = a09;
    s[10] = a10; s[11] = a11; s[12] = a12; s[13] = a13; s[14] = a14;
    s[15] = a15; s[16] = a16; s[17] = a17; s[18] = a18; s[19] = a19;
    s[20] = a20; s[21] = a21; s[22] = a22; s[23] = a23; s[24] = a24;
}

#[derive(Clone)]
pub struct ShakeXof<const RATE: usize> {
    state: [u64; 25],
    buf: [u8; RATE],
    pos: usize,
    squeezing: bool,
}

pub type Shake256 = ShakeXof<136>;
pub type Shake128 = ShakeXof<168>;

impl<const RATE: usize> ShakeXof<RATE> {
    #[inline]
    pub fn new() -> Self {
        Self {
            state: [0u64; 25],
            buf: [0u8; RATE],
            pos: 0,
            squeezing: false,
        }
    }

    #[inline]
    fn xor_block_into_state(&mut self) {
        for i in 0..(RATE / 8) {
            let mut lane = [0u8; 8];
            lane.copy_from_slice(&self.buf[8 * i..8 * i + 8]);
            self.state[i] ^= u64::from_le_bytes(lane);
        }
        keccak_f1600(&mut self.state);
    }

    #[inline]
    fn extract_state_to_buf(&mut self) {
        for i in 0..(RATE / 8) {
            self.buf[8 * i..8 * i + 8].copy_from_slice(&self.state[i].to_le_bytes());
        }
    }

    pub fn absorb(&mut self, mut input: &[u8]) {
        debug_assert!(!self.squeezing);
        while !input.is_empty() {
            let take = input.len().min(RATE - self.pos);
            self.buf[self.pos..self.pos + take].copy_from_slice(&input[..take]);
            self.pos += take;
            input = &input[take..];
            if self.pos == RATE {
                self.xor_block_into_state();
                self.buf = [0u8; RATE];
                self.pos = 0;
            }
        }
    }

    #[inline]
    pub fn finalize(&mut self) {
        if !self.squeezing {
            self.buf[self.pos] ^= 0x1F;
            self.buf[RATE - 1] ^= 0x80;
            self.xor_block_into_state();
            self.extract_state_to_buf();
            self.pos = 0;
            self.squeezing = true;
        }
    }

    pub fn squeeze(&mut self, mut out: &mut [u8]) {
        if !self.squeezing {
            self.finalize();
        }
        while !out.is_empty() {
            if self.pos == RATE {
                keccak_f1600(&mut self.state);
                self.extract_state_to_buf();
                self.pos = 0;
            }
            let take = out.len().min(RATE - self.pos);
            out[..take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            out = &mut out[take..];
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.squeeze(&mut b);
        u64::from_le_bytes(b)
    }

    #[inline]
    pub fn next_u32(&mut self) -> u32 {
        let mut b = [0u8; 4];
        self.squeeze(&mut b);
        u32::from_le_bytes(b)
    }

    #[inline]
    pub fn next_u16(&mut self) -> u16 {
        let mut b = [0u8; 2];
        self.squeeze(&mut b);
        u16::from_le_bytes(b)
    }

    #[inline]
    pub fn next_u8(&mut self) -> u8 {
        let mut b = [0u8; 1];
        self.squeeze(&mut b);
        b[0]
    }
}

impl<const RATE: usize> Default for ShakeXof<RATE> {
    fn default() -> Self {
        Self::new()
    }
}

pub fn shake256_once(parts: &[&[u8]], out: &mut [u8]) {
    let mut xof = Shake256::new();
    for p in parts {
        xof.absorb(p);
    }
    xof.squeeze(out);
}

pub fn shake256_32(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256_once(parts, &mut out);
    out
}

pub fn shake128_once(parts: &[&[u8]], out: &mut [u8]) {
    let mut xof = Shake128::new();
    for p in parts {
        xof.absorb(p);
    }
    xof.squeeze(out);
}

pub fn shake128_32(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake128_once(parts, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn to_hex(bytes: &[u8]) -> String {
        let mut s = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            use std::fmt::Write;
            let _ = write!(&mut s, "{:02x}", b);
        }
        s
    }

    #[test]
    fn test_nist_shake256_empty_vector() {
        let digest = shake256_32(&[b""]);
        assert_eq!(
            to_hex(&digest),
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
        );
    }

    #[test]
    fn test_nist_shake256_abc_and_multi_block_squeeze() {
        let digest = shake256_32(&[b"abc"]);
        assert_eq!(
            to_hex(&digest),
            "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
        );

        let msg = [0x5Au8; 300];
        let mut full = [0u8; 300];
        shake256_once(&[&msg], &mut full);

        let mut xof = Shake256::new();
        for chunk in msg.chunks(17) {
            xof.absorb(chunk);
        }
        let mut streamed = [0u8; 300];
        for chunk in streamed.chunks_mut(23) {
            xof.squeeze(chunk);
        }
        assert_eq!(full, streamed);
    }

    #[test]
    fn test_nist_shake128_empty_vector() {
        let digest = shake128_32(&[b""]);
        assert_eq!(
            to_hex(&digest),
            "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
        );
    }
}
