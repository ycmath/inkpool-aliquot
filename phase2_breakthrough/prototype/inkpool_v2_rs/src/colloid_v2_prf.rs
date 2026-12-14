//! Constant-time, zero-unsafe, zero-dependency Rust implementation of `Colloid-v2-PRF` (Axis 4A):
//! Standard-Model (Zero-ROM!) 2-Layer Cross-Modulus Pseudorandom Function (`Z_2 -> Z_3 -> Z_2`
//! and `Z_2 -> Z_3 -> Z_5`), bit-for-bit identical to `phase2_breakthrough/prototype/python/colloid_v2_prf.py`.
//!
//! Breakthrough 3A Bit-Sliced Evaluation:
//!   - Layer 1 (`F_2^n -> F_2^{m1}`): Full-column-rank `K_1` (`U_2 * L * U_1` top block -> exact rank `n`)
//!     evaluated via `u64` `AND + count_ones()` parity.
//!   - Layer 2 (`{0,1}^{m1} -> Z_3^{m2}`): Uses exact identity
//!     `sum_j (1 + k2_bit[i,j]) * u1[j] = popcnt(u1) + popcnt(u1 & k2_bits[i])`,
//!     collapsing 384 Z_3 products into 6 `u64` `AND + count_ones()` ops + branchless `mod 3`!
//!   - Layer 3a (`Mod232`): Packs `u2 & 1` into `u64` bitwords and computes `(K_3 * u2 + c_3) mod 2`
//!     in 4 `u64` `AND + count_ones()` ops per output bit!
//!   - Layer 3b (`Mod235`): Branchless dot product + exact multiplicative `mod 5` (`* 52429 >> 18`).

use std::hint::black_box;

use crate::ct::{
    ct_barrier_u64, ct_bit_to_mask_u64, ct_bitset_dot_parity, ct_eq_u64,
    ct_sample_fixed_weight_indices, ct_scatter_bits_u64, ct_xor_masked_u64,
};
use crate::shake256::{shake256_once, Shake256};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColloidOutMod {
    Mod2,
    Mod5,
}

#[derive(Clone, Copy, Debug)]
pub struct ColloidV2Params {
    pub name: &'static str,
    pub n: usize,
    pub m1: usize,
    pub m2: usize,
    pub r_out: usize,
    pub out_mod: ColloidOutMod,
    pub w3: usize,
}

impl ColloidV2Params {
    pub const fn input_bytes(&self) -> usize {
        self.n / 8
    }
    pub const fn output_bytes(&self) -> usize {
        match self.out_mod {
            ColloidOutMod::Mod2 => self.r_out / 8,
            ColloidOutMod::Mod5 => self.r_out,
        }
    }
}

pub const COLLOID_V2_MOD232_TOY: ColloidV2Params = ColloidV2Params {
    name: "Colloid-v2-PRF-Mod232-Toy",
    n: 64,
    m1: 128,
    m2: 192,
    r_out: 64,
    out_mod: ColloidOutMod::Mod2,
    w3: 97,
};

pub const COLLOID_V2_MOD232_128: ColloidV2Params = ColloidV2Params {
    name: "Colloid-v2-PRF-Mod232-128",
    n: 256,
    m1: 384,
    m2: 384,
    r_out: 256,
    out_mod: ColloidOutMod::Mod2,
    w3: 163,
};

pub const COLLOID_V2_MOD235_TOY: ColloidV2Params = ColloidV2Params {
    name: "Colloid-v2-PRF-Mod235-Toy",
    n: 64,
    m1: 128,
    m2: 192,
    r_out: 32,
    out_mod: ColloidOutMod::Mod5,
    w3: 192,
};

pub const COLLOID_V2_MOD235_128: ColloidV2Params = ColloidV2Params {
    name: "Colloid-v2-PRF-Mod235-128",
    n: 256,
    m1: 384,
    m2: 256,
    r_out: 112,
    out_mod: ColloidOutMod::Mod5,
    w3: 256,
};

#[derive(Clone)]
pub struct ColloidV2ExpandedKey {
    pub k1_words: Vec<u64>,     // m1 * (n / 64)
    pub c1_words: Vec<u64>,     // m1 / 64 (guaranteed non-zero)
    pub k2_bit_words: Vec<u64>, // m2 * (m1 / 64), where entry = 1 + bit
    pub c2_trits: Vec<u8>,      // m2 entries in {1, 2}
    pub k3_mod2_words: Vec<u64>,// r_out * (m2 / 64) when out_mod == Mod2
    pub c3_mod2_words: Vec<u64>,// r_out / 64 when out_mod == Mod2
    pub k3_mod5: Vec<u8>,       // r_out * m2 entries in {1..4} when out_mod == Mod5
    pub c3_mod5: Vec<u8>,       // r_out entries in {1..4} when out_mod == Mod5
}

fn bitmat_mul_f2_ct(a: &[u64], b: &[u64], n: usize, n_words: usize) -> Vec<u64> {
    let mut out = vec![0u64; n * n_words];
    for i in 0..n {
        let a_row = &a[i * n_words..(i + 1) * n_words];
        let dst = &mut out[i * n_words..(i + 1) * n_words];
        for k in 0..n {
            let bit = (a_row[k >> 6] >> (k & 63)) & 1;
            let mask = ct_bit_to_mask_u64(bit);
            ct_xor_masked_u64(dst, &b[k * n_words..(k + 1) * n_words], mask);
        }
    }
    out
}

fn expand_full_rank_k1_ct(key_seed: &[u8; 32], n: usize, m1: usize) -> Vec<u64> {
    let n_bytes = n / 8;
    let n_words = n / 64;
    let extra_rows = m1 - n;
    let total_rows = 3 * n + extra_rows;
    let mut raw = vec![0u8; total_rows * n_bytes];
    shake256_once(&[b"ColloidV2-K1|", key_seed], &mut raw);

    let load_rows = |start_row: usize, rows: usize| -> Vec<u64> {
        let mut w = vec![0u64; rows * n_words];
        let base = start_row * n_bytes;
        for idx in 0..(rows * n_words) {
            let off = base + 8 * idx;
            w[idx] = u64::from_le_bytes(raw[off..off + 8].try_into().unwrap());
        }
        w
    };

    let mut u2 = load_rows(0, n);
    let mut l_mat = load_rows(n, n);
    let mut u1 = load_rows(2 * n, n);
    let bot = load_rows(3 * n, extra_rows);

    // Mask unit upper-triangular on u2 and u1; unit lower-triangular on l_mat
    for i in 0..n {
        let diag_w = i >> 6;
        let diag_b = i & 63;
        let upper_keep = if diag_b == 63 {
            0u64
        } else {
            !((1u64 << (diag_b + 1)) - 1)
        };
        let lower_keep = (1u64 << diag_b) - 1;
        let diag_bit = 1u64 << diag_b;

        for w in 0..n_words {
            if w < diag_w {
                u2[i * n_words + w] = 0;
                u1[i * n_words + w] = 0;
            } else if w == diag_w {
                u2[i * n_words + w] = (u2[i * n_words + w] & upper_keep) | diag_bit;
                u1[i * n_words + w] = (u1[i * n_words + w] & upper_keep) | diag_bit;
            }

            if w > diag_w {
                l_mat[i * n_words + w] = 0;
            } else if w == diag_w {
                l_mat[i * n_words + w] = (l_mat[i * n_words + w] & lower_keep) | diag_bit;
            }
        }
    }

    let lu1 = bitmat_mul_f2_ct(&l_mat, &u1, n, n_words);
    let mut k1 = bitmat_mul_f2_ct(&u2, &lu1, n, n_words);
    k1.extend_from_slice(&bot);
    k1
}

pub struct ColloidV2Prf {
    pub params: ColloidV2Params,
}

impl ColloidV2Prf {
    pub const fn new(params: ColloidV2Params) -> Self {
        Self { params }
    }

    pub fn expand_key(&self, key_seed: &[u8; 32]) -> ColloidV2ExpandedKey {
        let p = &self.params;
        let k1_words = expand_full_rank_k1_ct(key_seed, p.n, p.m1);

        // c1 (guaranteed non-zero in CT)
        let m1_words = p.m1 / 64;
        let mut c1_raw = vec![0u8; p.m1 / 8];
        shake256_once(&[b"ColloidV2-c1|", key_seed], &mut c1_raw);
        let mut c1_words = vec![0u64; m1_words];
        let mut or_c1 = 0u64;
        for w in 0..m1_words {
            c1_words[w] = u64::from_le_bytes(c1_raw[8 * w..8 * w + 8].try_into().unwrap());
            or_c1 |= c1_words[w];
        }
        c1_words[0] |= ct_eq_u64(or_c1, 0) & 1;

        // K2 bit-words (m2 * m1_words)
        let k2_words_len = p.m2 * m1_words;
        let mut k2_raw = vec![0u8; k2_words_len * 8];
        shake256_once(&[b"ColloidV2-K2|", key_seed], &mut k2_raw);
        let mut k2_bit_words = vec![0u64; k2_words_len];
        for w in 0..k2_words_len {
            k2_bit_words[w] = u64::from_le_bytes(k2_raw[8 * w..8 * w + 8].try_into().unwrap());
        }

        // c2 in {1, 2}^{m2}
        let mut c2_raw = vec![0u8; p.m2 / 8];
        shake256_once(&[b"ColloidV2-c2|", key_seed], &mut c2_raw);
        let mut c2_trits = vec![0u8; p.m2];
        for i in 0..p.m2 {
            c2_trits[i] = (((c2_raw[i >> 3] >> (i & 7)) & 1) + 1) as u8;
        }

        match p.out_mod {
            ColloidOutMod::Mod2 => {
                let m2_words = p.m2 / 64;
                let mut k3_mod2_words = vec![0u64; p.r_out * m2_words];
                let mut pos = vec![0u32; p.w3];
                for row in 0..p.r_out {
                    let mut xof = Shake256::new();
                    xof.absorb(b"ColloidV2-K3-2|");
                    xof.absorb(key_seed);
                    xof.absorb(&(row as u16).to_le_bytes());
                    ct_sample_fixed_weight_indices(&mut xof, p.m2, p.w3, &mut pos);
                    ct_scatter_bits_u64(
                        &pos,
                        &mut k3_mod2_words[row * m2_words..(row + 1) * m2_words],
                    );
                }
                let r_words = p.r_out / 64;
                let mut c3_raw = vec![0u8; p.r_out / 8];
                shake256_once(&[b"ColloidV2-c3-2|", key_seed], &mut c3_raw);
                let mut c3_mod2_words = vec![0u64; r_words];
                let mut or_c3 = 0u64;
                for w in 0..r_words {
                    c3_mod2_words[w] =
                        u64::from_le_bytes(c3_raw[8 * w..8 * w + 8].try_into().unwrap());
                    or_c3 |= c3_mod2_words[w];
                }
                c3_mod2_words[0] |= ct_eq_u64(or_c3, 0) & 1;

                ColloidV2ExpandedKey {
                    k1_words,
                    c1_words,
                    k2_bit_words,
                    c2_trits,
                    k3_mod2_words,
                    c3_mod2_words,
                    k3_mod5: Vec::new(),
                    c3_mod5: Vec::new(),
                }
            }
            ColloidOutMod::Mod5 => {
                let total_k3 = p.r_out * p.m2;
                let mut k3_raw = vec![0u8; (total_k3 + 3) / 4];
                shake256_once(&[b"ColloidV2-K3-5|", key_seed], &mut k3_raw);
                let mut k3_mod5 = vec![0u8; total_k3];
                for i in 0..total_k3 {
                    let b = k3_raw[i >> 2];
                    let shift = (i & 3) * 2;
                    k3_mod5[i] = ((b >> shift) & 0x03) + 1;
                }

                let mut c3_raw = vec![0u8; (p.r_out + 3) / 4];
                shake256_once(&[b"ColloidV2-c3-5|", key_seed], &mut c3_raw);
                let mut c3_mod5 = vec![0u8; p.r_out];
                for i in 0..p.r_out {
                    let b = c3_raw[i >> 2];
                    let shift = (i & 3) * 2;
                    c3_mod5[i] = ((b >> shift) & 0x03) + 1;
                }

                ColloidV2ExpandedKey {
                    k1_words,
                    c1_words,
                    k2_bit_words,
                    c2_trits,
                    k3_mod2_words: Vec::new(),
                    c3_mod2_words: Vec::new(),
                    k3_mod5,
                    c3_mod5,
                }
            }
        }
    }

    /// 100% branchless, zero-ROM, constant-time evaluation directly on `x_bytes`.
    pub fn eval_bytes_ct(&self, ek: &ColloidV2ExpandedKey, x_bytes: &[u8]) -> Vec<u8> {
        let p = &self.params;
        assert_eq!(x_bytes.len(), p.input_bytes());
        let n_words = p.n / 64;
        let m1_words = p.m1 / 64;
        let m2_words = p.m2 / 64;

        let mut x_words = [0u64; 4]; // max n <= 256 -> 4 words
        for w in 0..n_words {
            x_words[w] = u64::from_le_bytes(x_bytes[8 * w..8 * w + 8].try_into().unwrap());
        }
        let x_sl = &x_words[..n_words];

        // Layer 1: u1_words = ((K1 * x) mod 2) ^ c1
        let mut u1_words = [0u64; 6]; // max m1 <= 384 -> 6 words
        for row in 0..p.m1 {
            let bit = ct_bitset_dot_parity(&ek.k1_words[row * n_words..(row + 1) * n_words], x_sl) as u64;
            u1_words[row >> 6] |= bit << (row & 63);
        }
        let mut pop_u1 = 0u32;
        for w in 0..m1_words {
            u1_words[w] = ct_barrier_u64(u1_words[w] ^ ek.c1_words[w]);
            pop_u1 += u1_words[w].count_ones();
        }

        // Layer 2: u2[i] = (popcnt(u1) + popcnt(u1 & k2_bits[i]) + c2[i]) mod 3
        let mut u2_trits = [0u8; 384]; // max m2 <= 384
        let mut u2_low_words = [0u64; 6];
        for i in 0..p.m2 {
            let k2_row = &ek.k2_bit_words[i * m1_words..(i + 1) * m1_words];
            let mut pop_and = 0u32;
            for w in 0..m1_words {
                pop_and += (u1_words[w] & k2_row[w]).count_ones();
            }
            let acc = pop_u1 + pop_and + (ek.c2_trits[i] as u32);
            // Exact floor(acc / 3) for acc < 32768
            let q = (acc * 43691) >> 17;
            let trit = (acc - 3 * q) as u8;
            u2_trits[i] = trit;
            u2_low_words[i >> 6] |= ((trit & 1) as u64) << (i & 63);
        }

        // Layer 3: Mod2 or Mod5
        match p.out_mod {
            ColloidOutMod::Mod2 => {
                let r_words = p.r_out / 64;
                let u2_sl = &u2_low_words[..m2_words];
                let mut out_words = [0u64; 4];
                for i in 0..p.r_out {
                    let k3_row = &ek.k3_mod2_words[i * m2_words..(i + 1) * m2_words];
                    let bit = ct_bitset_dot_parity(k3_row, u2_sl) as u64;
                    out_words[i >> 6] |= bit << (i & 63);
                }
                let mut out = vec![0u8; p.output_bytes()];
                for w in 0..r_words {
                    let yw = out_words[w] ^ ek.c3_mod2_words[w];
                    out[8 * w..8 * w + 8].copy_from_slice(&yw.to_le_bytes());
                }
                black_box(out)
            }
            ColloidOutMod::Mod5 => {
                let mut out = vec![0u8; p.r_out];
                for i in 0..p.r_out {
                    let k3_row = &ek.k3_mod5[i * p.m2..(i + 1) * p.m2];
                    let mut acc = ek.c3_mod5[i] as u32;
                    for j in 0..p.m2 {
                        acc += (k3_row[j] as u32) * (u2_trits[j] as u32);
                    }
                    // Exact floor(acc / 5) for acc < 65536 (max acc <= 2052)
                    let q = (acc * 52429) >> 18;
                    out[i] = (acc - 5 * q) as u8;
                }
                black_box(out)
            }
        }
    }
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
    fn test_colloid_v2_python_bit_exact_parity() {
        let seed = [0x42u8; 32];
        let zero_in = [0x00u8; 32];

        let p2 = ColloidV2Prf::new(COLLOID_V2_MOD232_128);
        let ek2 = p2.expand_key(&seed);
        let z2 = p2.eval_bytes_ct(&ek2, &zero_in);
        assert_eq!(&to_hex(&z2)[..32], "70185c29cefe768e1f5a70c5969a645d");

        let p5 = ColloidV2Prf::new(COLLOID_V2_MOD235_128);
        let ek5 = p5.expand_key(&seed);
        let z5 = p5.eval_bytes_ct(&ek5, &zero_in);
        assert_eq!(&z5[..12], &[0u8, 1, 3, 3, 1, 1, 3, 3, 1, 2, 4, 2]);
    }
}
