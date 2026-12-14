//! Constant-time, table-free binary extension field & coding primitives:
//!   - `GF(2^8)` (`0x11D`): `gf256_mul_ct`, `gf256_inv_ct`, and `ReedSolomonCt`
//!     supporting BOTH pure error decoding (`decode_ct`) AND Breakthrough 1C
//!     Blahut/Forney Erasure-and-Error decoding (`decode_erasure_ct`, `s + 2*t_err <= 2t`).
//!   - AES-`GF(2^8)` (`0x11B`) & `GF(2^136) = GF(2^8)[Y] / (Y^17 + Y + 0x02)` (`gf2_136_mul_ct`)
//!     for Kales-Zaverucha-proof All-in-One VOLE-in-the-Head (`InkPool-Hypercube-Sign`).
//!   - `GF(2^64)` (`0x1B`) & `GF(2^128)` (`0x87`) constant-time carryless multiplication.

use crate::ct::{ct_barrier_u64, ct_barrier_u8, ct_eq_u8, ct_le_u8, ct_select_u8};

/// 100% branchless, table-free `GF(2^64)` multiplication modulo `x^64 + x^4 + x^3 + x + 1` (`0x1B`).
#[inline]
pub fn gf2_64_mul_ct(a: u64, b: u64) -> u64 {
    let mut x = a;
    let mut y = b;
    let mut res = 0u64;
    for _ in 0..64 {
        let bit_mask = ct_barrier_u64(0u64.wrapping_sub(y & 1));
        res ^= x & bit_mask;
        let hi_mask = ct_barrier_u64(0u64.wrapping_sub(x >> 63));
        x = (x << 1) ^ (0x1Bu64 & hi_mask);
        y >>= 1;
    }
    res
}

/// 100% branchless, table-free `GF(2^128)` multiplication modulo `x^128 + x^7 + x^2 + x + 1` (`0x87`).
#[inline]
pub fn gf2_128_mul_ct(a: u128, b: u128) -> u128 {
    let mut x = a;
    let mut y = b;
    let mut res = 0u128;
    for _ in 0..128 {
        let lo_mask = ct_barrier_u64(0u64.wrapping_sub((y as u64) & 1));
        let bit_mask = (lo_mask as u128) | ((lo_mask as u128) << 64);
        res ^= x & bit_mask;
        let hi_bit = ((x >> 127) as u64) & 1;
        let hi_mask = ct_barrier_u64(0u64.wrapping_sub(hi_bit)) as u128;
        x = (x << 1) ^ (0x87u128 & hi_mask);
        y >>= 1;
    }
    res
}

// ============================================================================
// 1. AES-GF(2^8) (0x11B) & Extension Field F_{2^136} = F_{2^8}[Y]/(Y^17 + Y + 2)
// ============================================================================

/// Branchless AES `xtime` (`a * 0x02` mod `x^8 + x^4 + x^3 + x + 1`, `0x11B`).
#[inline(always)]
pub fn aes_xtime_ct(a: u8) -> u8 {
    let hi_mask = ct_barrier_u8(0u8.wrapping_sub(a >> 7));
    (a << 1) ^ (0x1Bu8 & hi_mask)
}

/// Branchless, table-free AES-`GF(2^8)` (`0x11B`) multiplication.
#[inline(always)]
pub fn aes_gf256_mul_ct(a: u8, b: u8) -> u8 {
    let mut x = a;
    let mut y = b;
    let mut res = 0u8;
    for _ in 0..8 {
        let bit_mask = ct_barrier_u8(0u8.wrapping_sub(y & 1));
        res ^= x & bit_mask;
        x = aes_xtime_ct(x);
        y >>= 1;
    }
    res
}

/// Scale a 17-byte `F_{2^136}` element by `scalar in AES-F_{2^8}` in constant time.
#[inline]
pub fn gf2_136_scale_u8_ct(scalar: u8, elem: &[u8; 17]) -> [u8; 17] {
    let mut s_shifts = [0u8; 8];
    let mut c = scalar;
    for bit in 0..8 {
        s_shifts[bit] = c;
        c = aes_xtime_ct(c);
    }
    let mut out = [0u8; 17];
    for idx in 0..17 {
        let e = elem[idx];
        let mut acc = 0u8;
        for bit in 0..8 {
            let mask = ct_barrier_u8(0u8.wrapping_sub((e >> bit) & 1));
            acc ^= s_shifts[bit] & mask;
        }
        out[idx] = acc;
    }
    out
}

/// Fast, 100% constant-time multiplication in `F_{2^136} = F_{2^8}[Y] / (Y^17 + Y + 0x02)`
/// over AES-`F_{2^8}` (`0x11B`).
/// Precomputes the 8 `xtime` multiples of `b` (`8 * 17` bytes) and reduces high powers `k = 32..=17`
/// using `Y^17 == Y + 0x02` (`1` XOR + `1` `aes_xtime_ct` per byte, zero full multiplications in reduction!).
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
/// `beta_{8*r + gamma} = z^gamma * Y^r` into `sum_{t=0}^{135} tags[t] * beta_t`.
/// Notice multiplying `T(Y)` by `z^gamma * Y^r` is just `z^gamma * T` shifted by `Y^r` in `prod[0..33]`,
/// needing ONLY ONE final modular reduction from 33 bytes to 17 bytes!
pub fn tag_bits136_to_field_ct(tags: &[[u8; 17]]) -> [u8; 17] {
    assert_eq!(tags.len(), 136);
    let mut prod = [0u8; 33];
    for r in 0..17 {
        // Combine the 8 gamma terms at Y^r first: sum_{gamma=0}^7 z^gamma * tags[8*r + gamma]
        // Using Horner's rule: (((t7 * z ^ t6) * z ^ t5) ... ) * z ^ t0!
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

// ============================================================================
// 2. GF(256) (0x11D) & Constant-Time Error / Erasure-Error Reed-Solomon RS[N, K]
// ============================================================================

/// 100% branchless, table-free GF(256) multiplication mod `0x11D`.
#[inline(always)]
pub fn gf256_mul_ct(a: u8, b: u8) -> u8 {
    let mut x = a;
    let mut y = b;
    let mut res = 0u8;
    for _ in 0..8 {
        let bit_mask = ct_barrier_u8(0u8.wrapping_sub(y & 1));
        res ^= x & bit_mask;
        let hi_mask = ct_barrier_u8(0u8.wrapping_sub(x >> 7));
        x = (x << 1) ^ (0x1Du8 & hi_mask);
        y >>= 1;
    }
    res
}

/// 100% branchless, table-free GF(256) inversion via fixed addition chain `a^254` (`inv(0) = 0`).
#[inline(always)]
pub fn gf256_inv_ct(a: u8) -> u8 {
    let a2 = gf256_mul_ct(a, a);
    let a3 = gf256_mul_ct(a2, a);
    let a6 = gf256_mul_ct(a3, a3);
    let a12 = gf256_mul_ct(a6, a6);
    let a15 = gf256_mul_ct(a12, a3);
    let a30 = gf256_mul_ct(a15, a15);
    let a60 = gf256_mul_ct(a30, a30);
    let a120 = gf256_mul_ct(a60, a60);
    let a126 = gf256_mul_ct(a120, a6);
    let a252 = gf256_mul_ct(a126, a126);
    gf256_mul_ct(a252, a2)
}

fn gf256_pow_alpha(exp: usize) -> u8 {
    let e = exp % 255;
    let mut val = 1u8;
    for _ in 0..e {
        val = gf256_mul_ct(val, 2);
    }
    val
}

pub struct ReedSolomonCt {
    pub n: usize,
    pub k: usize,
    pub n_par: usize,
    pub t: usize,
    gen_tail: Vec<u8>,
    alpha_pows: Vec<u8>,
}

impl ReedSolomonCt {
    pub fn new(n_rs: usize, k_rs: usize) -> Self {
        assert!(n_rs <= 255 && k_rs < n_rs && (n_rs - k_rs) % 2 == 0);
        let n_par = n_rs - k_rs;
        let t = n_par / 2;

        let mut g = vec![1u8];
        for i in 0..n_par {
            let root = gf256_pow_alpha(i);
            let mut next = vec![0u8; g.len() + 1];
            for (idx, &coeff) in g.iter().enumerate() {
                next[idx] ^= coeff;
                next[idx + 1] ^= gf256_mul_ct(coeff, root);
            }
            g = next;
        }
        let mut alpha_pows = vec![1u8; 255];
        for i in 1..255 {
            alpha_pows[i] = gf256_mul_ct(alpha_pows[i - 1], 2);
        }
        Self {
            n: n_rs,
            k: k_rs,
            n_par,
            t,
            gen_tail: g[1..].to_vec(),
            alpha_pows,
        }
    }

    pub fn encode_ct(&self, msg: &[u8]) -> Vec<u8> {
        assert_eq!(msg.len(), self.k);
        let mut rem = vec![0u8; self.n_par];
        for &byte in msg {
            let fb = byte ^ rem[0];
            for j in 0..(self.n_par - 1) {
                rem[j] = rem[j + 1] ^ gf256_mul_ct(fb, self.gen_tail[j]);
            }
            rem[self.n_par - 1] = gf256_mul_ct(fb, self.gen_tail[self.n_par - 1]);
        }
        let mut out = Vec::with_capacity(self.n);
        out.extend_from_slice(msg);
        out.extend_from_slice(&rem);
        out
    }

    /// 100% constant-time pure-error decoder (`2 * t_err <= n_par`).
    pub fn decode_ct(&self, cw: &[u8]) -> Vec<u8> {
        let zero_erasures = vec![0u8; self.n];
        self.decode_erasure_ct(cw, &zero_erasures)
    }

    /// 100% constant-time Blahut/Forney Erasure-and-Error Reed-Solomon decoder (`s + 2 * t_err <= n_par`).
    /// `erased_masks[pos]` is `0xFF` if position `pos` is flagged as low-confidence erasure, `0x00` otherwise.
    /// Zero secret-dependent branches and zero secret-indexed memory lookups!
    pub fn decode_erasure_ct(&self, cw: &[u8], erased_masks: &[u8]) -> Vec<u8> {
        assert_eq!(cw.len(), self.n);
        assert_eq!(erased_masks.len(), self.n);
        let nsym = self.n_par;
        let mut r = cw.to_vec();

        // Cap active erasures at nsym in left-to-right order in constant time
        let mut active_erased = vec![0u8; self.n];
        let mut s_eras: u8 = 0;
        for pos in 0..self.n {
            let can_add = !ct_eq_u8(s_eras, nsym as u8);
            let take = erased_masks[pos] & can_add;
            active_erased[pos] = take;
            s_eras = s_eras.wrapping_add(take & 1);
        }

        // 1. Syndromes S_j = r(alpha^j) for j = 0 .. 2t - 1
        let mut synd = vec![0u8; nsym];
        let mut synd_or = 0u8;
        for j in 0..nsym {
            let aj = self.alpha_pows[j];
            let mut acc = 0u8;
            for &byte in &r {
                acc = gf256_mul_ct(acc, aj) ^ byte;
            }
            synd[j] = acc;
            synd_or |= acc;
        }
        let has_errors_mask = !ct_eq_u8(synd_or, 0);

        // 2. Initialize C(x) = Gamma(x) = prod_{pos in active_erased} (1 + X_pos * x) in CT
        let mut c = vec![0u8; nsym + 1];
        c[0] = 1;
        for pos in 0..self.n {
            let mask = active_erased[pos];
            let x_loc = self.alpha_pows[(self.n - 1 - pos) % 255];
            let mx = x_loc & mask;
            for k in (1..=nsym).rev() {
                c[k] ^= gf256_mul_ct(c[k - 1], mx);
            }
        }

        let mut b_shift = vec![0u8; nsym + 1];
        for i in 1..=nsym {
            b_shift[i] = c[i - 1];
        }
        let mut t_buf = vec![0u8; nsym + 1];
        let mut l_err: u8 = 0;
        let mut b_prev: u8 = 1;

        // 3. Constant-time Erasure-BM over steps 0..nsym (masked active for step >= s_eras)
        for step in 0..nsym {
            let active_step = ct_le_u8(s_eras, step as u8);
            let l_tot = s_eras.wrapping_add(l_err);
            let mut d = synd[step];
            for i in 1..=step {
                let mask_le = ct_le_u8(i as u8, l_tot);
                d ^= gf256_mul_ct(c[i], synd[step - i]) & mask_le;
            }
            d &= active_step;

            let d_nz = !ct_eq_u8(d, 0);
            let step_rel = (step as u8).wrapping_sub(s_eras);
            let cond_l = active_step & d_nz & ct_le_u8(l_err.wrapping_mul(2), step_rel);
            let coef = gf256_mul_ct(d, gf256_inv_ct(b_prev)) & d_nz;

            t_buf.copy_from_slice(&c);
            for i in 0..=nsym {
                c[i] ^= gf256_mul_ct(coef, b_shift[i]);
            }

            for i in (1..=nsym).rev() {
                let next_bs = ct_select_u8(cond_l, t_buf[i - 1], b_shift[i - 1]);
                b_shift[i] = ct_select_u8(active_step, next_bs, b_shift[i]);
            }
            b_shift[0] = ct_select_u8(active_step, 0, b_shift[0]);

            let new_l_err = step_rel.wrapping_add(1).wrapping_sub(l_err);
            l_err = ct_select_u8(cond_l, new_l_err, l_err);
            b_prev = ct_select_u8(cond_l, d, b_prev);
        }

        let l_tot = s_eras.wrapping_add(l_err);
        let budget_used = s_eras.wrapping_add(l_err.wrapping_mul(2));
        let valid_deg_mask = ct_le_u8(budget_used, nsym as u8) & has_errors_mask;

        // 4. Error-and-erasure evaluator Omega(x) = (S(x) * C(x)) mod x^{2t}
        let mut omega = vec![0u8; nsym];
        for i in 0..=nsym {
            let ci = c[i] & ct_le_u8(i as u8, l_tot);
            for j in 0..(nsym - i) {
                omega[i + j] ^= gf256_mul_ct(ci, synd[j]);
            }
        }

        // 5. Constant-time Chien search & Forney correction across all positions 0..N
        for pos in 0..self.n {
            let p_exp = self.n - 1 - pos;
            let x_inv = self.alpha_pows[(255 - (p_exp % 255)) % 255];
            let x_loc = self.alpha_pows[p_exp % 255];

            let mut c_val = c[0];
            let mut xk = 1u8;
            for i in 1..=nsym {
                xk = gf256_mul_ct(xk, x_inv);
                let ci = c[i] & ct_le_u8(i as u8, l_tot);
                c_val ^= gf256_mul_ct(ci, xk);
            }

            let mut om_val = 0u8;
            xk = 1u8;
            for i in 0..nsym {
                om_val ^= gf256_mul_ct(omega[i], xk);
                xk = gf256_mul_ct(xk, x_inv);
            }

            let x_inv2 = gf256_mul_ct(x_inv, x_inv);
            let mut cd_val = 0u8;
            let mut xk2 = 1u8;
            let mut idx = 1usize;
            while idx <= nsym {
                let ci = c[idx] & ct_le_u8(idx as u8, l_tot);
                cd_val ^= gf256_mul_ct(ci, xk2);
                xk2 = gf256_mul_ct(xk2, x_inv2);
                idx += 2;
            }

            let is_root = ct_eq_u8(c_val, 0) & (!ct_eq_u8(cd_val, 0)) & valid_deg_mask;
            let err_mag = gf256_mul_ct(gf256_mul_ct(x_loc, om_val), gf256_inv_ct(cd_val));
            r[pos] ^= is_root & err_mag;
        }

        r[..self.k].to_vec()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ct::ct_sample_fixed_weight_indices;
    use crate::shake256::Shake256;

    #[test]
    fn test_gf2_64_gf2_128_and_gf2_136_identities() {
        let a64 = 0x0123_4567_89AB_CDEFu64;
        let b64 = 0xFEDC_BA98_7654_3210u64;
        let c64 = 0xCAFE_BABE_DEAD_BEEFu64;
        assert_eq!(gf2_64_mul_ct(a64, 1), a64);
        assert_eq!(
            gf2_64_mul_ct(a64, b64 ^ c64),
            gf2_64_mul_ct(a64, b64) ^ gf2_64_mul_ct(a64, c64)
        );
        assert_eq!(gf2_64_mul_ct(1u64 << 63, 2), 0x1B);

        let a128 = 0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210u128;
        let b128 = 0xCAFE_BABE_DEAD_BEEF_1337_C0DE_4242_9999u128;
        assert_eq!(gf2_128_mul_ct(a128, b128), gf2_128_mul_ct(b128, a128));
        assert_eq!(gf2_128_mul_ct(1u128 << 127, 2), 0x87);

        // Verify Y^16 * Y == Y^17 == Y + 0x02 in F_{2^136} = F_{2^8}[Y]/(Y^17 + Y + 0x02)
        let mut y16 = [0u8; 17];
        y16[16] = 1;
        let mut y1 = [0u8; 17];
        y1[1] = 1;
        let mut expected = [0u8; 17];
        expected[0] = 0x02;
        expected[1] = 0x01;
        assert_eq!(gf2_136_mul_ct(&y16, &y1), expected);
    }

    #[test]
    fn test_rs68_32_ct_erasure_and_error_recovery() {
        let rs = ReedSolomonCt::new(68, 32); // n_par = 36
        let mut rng = Shake256::new();
        rng.absorb(b"rs-erasure-ct-test");
        for &(s_eras, t_err) in &[(0usize, 18usize), (10, 13), (24, 6), (36, 0)] {
            for _ in 0..25 {
                let mut msg = [0u8; 32];
                rng.squeeze(&mut msg);
                let mut cw = rs.encode_ct(&msg);
                let mut pos = vec![0u32; s_eras + t_err];
                ct_sample_fixed_weight_indices(&mut rng, 68, s_eras + t_err, &mut pos);
                let mut erased_masks = vec![0u8; 68];
                for (idx, &p) in pos.iter().enumerate() {
                    cw[p as usize] ^= (rng.next_u8() % 255) + 1;
                    if idx < s_eras {
                        erased_masks[p as usize] = 0xFF;
                    }
                }
                assert_eq!(rs.decode_erasure_ct(&cw, &erased_masks), msg);
            }
        }
    }
}
