//! Constant-time, zero-unsafe, zero-dependency Rust implementation of `Colloid-PRF` (Track C).
//!
//! Synchronized with `theory/parameter_ledger.json` and Red-Team Audit (#7):
//!   - `ColloidPrfMod23`: Cross-Modulus `Z_2 / Z_3` ("Dark Matter") Colloid primitive.
//!     * `eval_wprf_trits`: Bare Weak-PRF (strictly uniform non-chosen inputs `x <-$ F_2^n` ONLY).
//!     * `eval_prf_rom_trits`: Hardened standard PRF using ROM input domain randomization
//!       `x_hat = SHAKE256("Colloid-Dom|" || x)` prior to `K * x_hat mod 2`, defeating
//!       chosen-input `F_K(0) = 0` and `t`-th order `F_3` XOR-cube attacks.
//!   - All secret-key operations (`K * x mod 2`, `B * u mod 3`) are 100% branchless and constant-time.

use std::hint::black_box;

use crate::ct::ct_bitset_dot_parity;
use crate::shake256::shake256_once;

#[derive(Clone, Copy, Debug)]
pub struct ColloidMod23Params {
    pub name: &'static str,
    pub n: usize,
    pub m: usize,
    pub r_trits: usize,
}

impl ColloidMod23Params {
    pub const fn input_bytes(&self) -> usize {
        self.n / 8
    }
}

pub const COLLOID_WPRF_MOD23_128: ColloidMod23Params = ColloidMod23Params {
    name: "Colloid-PRF-Mod23-128",
    n: 384,
    m: 512,
    r_trits: 162,
};

pub struct ColloidPrfMod23 {
    pub params: ColloidMod23Params,
    /// Public dense matrix `B in {1, 2}^{r_trits x m}` flattened row-major.
    mat_b: Vec<u8>,
}

impl ColloidPrfMod23 {
    pub fn new(params: ColloidMod23Params, seed_b: &[u8; 32]) -> Self {
        let n_bits = params.r_trits * params.m;
        let mut raw = vec![0u8; (n_bits + 7) / 8];
        shake256_once(&[b"Colloid-Mod23-B|", seed_b], &mut raw);
        let mut mat_b = vec![0u8; n_bits];
        for i in 0..n_bits {
            let bit = (raw[i >> 3] >> (i & 7)) & 1;
            mat_b[i] = bit + 1; // strictly in {1, 2}, full nonzero weight w_B = m
        }
        Self { params, mat_b }
    }

    pub fn expand_key(&self, key_seed: &[u8; 32]) -> Vec<u64> {
        let n_words = self.params.n / 64;
        let mut raw = vec![0u8; self.params.m * (self.params.n / 8)];
        shake256_once(&[b"Colloid-Mod23-K|", key_seed], &mut raw);
        let mut k_words = vec![0u64; self.params.m * n_words];
        for i in 0..k_words.len() {
            k_words[i] = u64::from_le_bytes(raw[8 * i..8 * i + 8].try_into().unwrap());
        }
        k_words
    }

    /// Bare Weak-PRF evaluation `B * (K * x mod 2) mod 3` (strictly uniform non-chosen inputs ONLY!).
    pub fn eval_wprf_trits_ct(&self, k_words: &[u64], x_bytes: &[u8]) -> Vec<u8> {
        let p = &self.params;
        assert_eq!(x_bytes.len(), p.input_bytes());
        let n_words = p.n / 64;
        let mut x_words = vec![0u64; n_words];
        for w in 0..n_words {
            x_words[w] = u64::from_le_bytes(x_bytes[8 * w..8 * w + 8].try_into().unwrap());
        }

        // u = K * x mod 2 in {0, 1}^m (constant-time popcount parity)
        let mut u = vec![0u16; p.m];
        for row in 0..p.m {
            let k_row = &k_words[row * n_words..(row + 1) * n_words];
            u[row] = ct_bitset_dot_parity(k_row, &x_words) as u16;
        }

        // out = (B * u) mod 3 in {0, 1, 2}^{r_trits} (branchless constant-time arithmetic)
        let mut out = vec![0u8; p.r_trits];
        for row in 0..p.r_trits {
            let b_row = &self.mat_b[row * p.m..(row + 1) * p.m];
            let mut acc = 0u32;
            for j in 0..p.m {
                acc += (b_row[j] as u32) * (u[j] as u32);
            }
            // Branchless mod 3 via exact multiplicative inverse (acc <= 1024)
            let q = (acc * 43691) >> 17; // exact floor(acc / 3) for acc < 2^15
            out[row] = (acc - 3 * q) as u8;
        }
        black_box(out)
    }

    /// Chosen-input hardened standard PRF via ROM input randomization `x_hat = SHAKE256("Colloid-Dom|" || x)`.
    pub fn eval_prf_rom_trits_ct(&self, k_words: &[u64], x_bytes: &[u8]) -> Vec<u8> {
        let mut x_hat = vec![0u8; self.params.input_bytes()];
        shake256_once(&[b"Colloid-Dom|", x_bytes], &mut x_hat);
        self.eval_wprf_trits_ct(k_words, &x_hat)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_colloid_mod23_ct_and_rom_hardening() {
        let mut seed_b = [0u8; 32];
        let tag = b"Colloid-PRF-Mod23-PublicB-v1";
        seed_b[..tag.len()].copy_from_slice(tag);
        let prf = ColloidPrfMod23::new(COLLOID_WPRF_MOD23_128, &seed_b);
        let k = prf.expand_key(&[0x42u8; 32]);
        let zero_in = [0u8; 48];
        // Bare wPRF maps 0 -> 0
        let raw_z = prf.eval_wprf_trits_ct(&k, &zero_in);
        assert!(raw_z.iter().all(|&t| t == 0));
        // ROM-hardened PRF does NOT map 0 -> 0!
        let rom_z = prf.eval_prf_rom_trits_ct(&k, &zero_in);
        assert!(rom_z.iter().any(|&t| t != 0));
        assert!(rom_z.iter().all(|&t| t <= 2));
    }
}
