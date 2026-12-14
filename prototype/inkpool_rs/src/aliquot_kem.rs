//! Constant-time, zero-unsafe, zero-dependency Rust implementation of `Aliquot-KEM` (Track A):
//!   - Subtrack A1 (`AliquotBinKem`): Pure unstructured F_2 Primal-Dual Matrix-LPN with
//!     constant-time 7-stage FWHT RM(1,7) + constant-time systematic Reed-Solomon RS[N, K] over GF(256).
//!     Immune to O_Abelian and O_SVP (Theorem 5.7).
//!   - Subtrack A2 (`AliquotLwrKem`): Unstructured Matrix-LWR with deterministic power-of-two rounding
//!     and exact DFR = 0.
//!   - Subtrack A3 (`AliquotDualKem`): Primary Surviving Dual-Hardness Structure-Free KEM combining
//!     `AliquotLwrKem` + `AliquotBinKem` under Split-PRF Cross-Bound Fujisaki-Okamoto IND-CCA2.
//!
//! Zero cyclic/cyclotomic rings; zero algebraic trapdoors; bit-for-bit parity with `aliquot_kem.py`.

use std::hint::black_box;

use crate::ct::{
    ct_barrier_u8, ct_bit_to_mask_u64, ct_eq_u8_slice, ct_ge_u32,
    ct_sample_fixed_weight_indices, ct_scatter_bits_u64, ct_scatter_ternary_i16,
    ct_select_bytes,
};
use crate::matrix_ct::{rm17_decode_ct, rm17_encode};
use crate::shake256::{shake256_32, shake256_once, Shake256};

// ============================================================================
// 1. Constant-Time GF(256) (0x11D, alpha=2) & Constant-Time Reed-Solomon RS[N, K]
// ============================================================================

#[inline(always)]
fn ct_eq_u8(a: u8, b: u8) -> u8 {
    let diff = (a ^ b) as u32;
    let nz = (diff | diff.wrapping_neg()) >> 31;
    ct_barrier_u8(0u8.wrapping_sub((1 ^ nz) as u8))
}

#[inline(always)]
fn ct_le_u8(a: u8, b: u8) -> u8 {
    // a <= b  <=>  !(b < a)
    let borrow = ((b as u32).wrapping_sub(a as u32) >> 31) as u8;
    ct_barrier_u8(0u8.wrapping_sub(1 ^ borrow))
}

#[inline(always)]
fn ct_select_u8(mask: u8, if_true: u8, if_false: u8) -> u8 {
    let m = ct_barrier_u8(mask);
    if_false ^ (m & (if_true ^ if_false))
}

/// 100% branchless, table-free GF(256) multiplication mod `x^8 + x^4 + x^3 + x^2 + 1` (0x11D).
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
#[inline]
pub fn gf256_inv_ct(a: u8) -> u8 {
    let a2 = gf256_mul_ct(a, a);          // a^2
    let a3 = gf256_mul_ct(a2, a);         // a^3
    let a6 = gf256_mul_ct(a3, a3);        // a^6
    let a12 = gf256_mul_ct(a6, a6);       // a^12
    let a15 = gf256_mul_ct(a12, a3);      // a^15
    let a30 = gf256_mul_ct(a15, a15);     // a^30
    let a60 = gf256_mul_ct(a30, a30);     // a^60
    let a120 = gf256_mul_ct(a60, a60);    // a^120
    let a126 = gf256_mul_ct(a120, a6);    // a^126
    let a252 = gf256_mul_ct(a126, a126);  // a^252
    gf256_mul_ct(a252, a2)                // a^254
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
    gen_tail: Vec<u8>, // g(x) = x^{2t} + gen_tail[0]*x^{2t-1} + ... + gen_tail[2t-1]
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

    /// Constant-time systematic RS[N, K] encoder (zero secret branches, zero lookup tables).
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

    /// 100% constant-time RS[N, K] decoder: Syndromes -> Shifted-B Berlekamp-Massey -> Chien -> Forney.
    /// Zero secret-dependent branches and zero secret-indexed memory accesses.
    pub fn decode_ct(&self, cw: &[u8]) -> Vec<u8> {
        assert_eq!(cw.len(), self.n);
        let nsym = self.n_par;
        let mut r = cw.to_vec();

        // 1. Syndromes S_j = r(alpha^j) for j = 0 .. 2t - 1 (public loop bounds, CT mul)
        let mut synd = vec![0u8; nsym];
        for j in 0..nsym {
            let aj = self.alpha_pows[j];
            let mut acc = 0u8;
            for &byte in &r {
                acc = gf256_mul_ct(acc, aj) ^ byte;
            }
            synd[j] = acc;
        }

        // 2. Constant-time Berlekamp-Massey with pre-shifted B(x) (no secret shift indexing!)
        let mut c = vec![0u8; nsym + 1];
        let mut b_shift = vec![0u8; nsym + 1];
        let mut t_buf = vec![0u8; nsym + 1];
        c[0] = 1;
        b_shift[1] = 1; // represents x * 1
        let mut l_deg: u8 = 0;
        let mut b_prev: u8 = 1;

        for step in 0..nsym {
            // Discrepancy d = S[step] + sum_{i=1..=step} C[i] * S[step - i]
            // (Since C[i] == 0 for i > L <= step, summing up to public `step` is exact & CT!)
            let mut d = synd[step];
            for i in 1..=step {
                let mask_le = ct_le_u8(i as u8, l_deg);
                let term = gf256_mul_ct(c[i], synd[step - i]) & mask_le;
                d ^= term;
            }

            let d_nz = !ct_eq_u8(d, 0);
            let cond_l = d_nz & ct_le_u8(l_deg.wrapping_mul(2), step as u8);
            let coef = gf256_mul_ct(d, gf256_inv_ct(b_prev)) & d_nz;

            t_buf.copy_from_slice(&c);
            for i in 0..=nsym {
                c[i] ^= gf256_mul_ct(coef, b_shift[i]);
            }

            // Update B_shift = x * (cond_l ? T : B_shift) in constant time
            for i in (1..=nsym).rev() {
                b_shift[i] = ct_select_u8(cond_l, t_buf[i - 1], b_shift[i - 1]);
            }
            b_shift[0] = 0;

            let new_l = (step as u8).wrapping_add(1).wrapping_sub(l_deg);
            l_deg = ct_select_u8(cond_l, new_l, l_deg);
            b_prev = ct_select_u8(cond_l, d, b_prev);
        }

        let valid_deg_mask = ct_le_u8(l_deg, self.t as u8);

        // 3. Error evaluator Omega(x) = (S(x) * C(x)) mod x^{2t}
        let mut omega = vec![0u8; nsym];
        for i in 0..=self.t {
            let ci = c[i] & ct_le_u8(i as u8, l_deg);
            for j in 0..(nsym - i) {
                omega[i + j] ^= gf256_mul_ct(ci, synd[j]);
            }
        }

        // 4. Constant-time Chien search & Forney correction across ALL positions 0..N
        for pos in 0..self.n {
            let p_exp = self.n - 1 - pos;
            let x_inv = self.alpha_pows[(255 - (p_exp % 255)) % 255];
            let x_loc = self.alpha_pows[p_exp % 255];

            // Evaluate C(x_inv) up to fixed bound self.t
            let mut c_val = c[0];
            let mut xk = 1u8;
            for i in 1..=self.t {
                xk = gf256_mul_ct(xk, x_inv);
                let ci = c[i] & ct_le_u8(i as u8, l_deg);
                c_val ^= gf256_mul_ct(ci, xk);
            }

            // Evaluate Omega(x_inv)
            let mut om_val = 0u8;
            xk = 1u8;
            for i in 0..nsym {
                om_val ^= gf256_mul_ct(omega[i], xk);
                xk = gf256_mul_ct(xk, x_inv);
            }

            // Evaluate formal derivative C'(x_inv) = sum_{k} C[2k+1] * (x_inv^2)^k
            let x_inv2 = gf256_mul_ct(x_inv, x_inv);
            let mut cd_val = 0u8;
            let mut xk2 = 1u8;
            let mut idx = 1usize;
            while idx <= self.t {
                let ci = c[idx] & ct_le_u8(idx as u8, l_deg);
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

// ============================================================================
// 2. Subtrack A1: Constant-Time Aliquot-Bin-KEM (Pure F_2, Zero Rings)
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub struct AliquotBinParams {
    pub name: &'static str,
    pub n: usize,
    pub m: usize,
    pub w_a: usize,
    pub w_b: usize,
    pub l_a: usize,
    pub l_b: usize,
    pub rs_n: usize,
    pub rs_k: usize,
}

impl AliquotBinParams {
    pub const fn msg_bytes(&self) -> usize {
        self.rs_k
    }
    pub const fn pk_bytes(&self) -> usize {
        32 + self.m * (self.l_a / 8)
    }
    pub const fn sk_bytes(&self) -> usize {
        96 + self.pk_bytes()
    }
    pub const fn ct_bytes(&self) -> usize {
        self.l_b * (self.n / 8) + self.l_b * (self.l_a / 8)
    }
}

pub const ALIQUOT_BIN_TOY: AliquotBinParams = AliquotBinParams {
    name: "Aliquot-Bin-Toy",
    n: 1024,
    m: 512,
    w_a: 14,
    w_b: 14,
    l_a: 128,
    l_b: 64,
    rs_n: 64,
    rs_k: 32,
};

pub const ALIQUOT_BIN_MED: AliquotBinParams = AliquotBinParams {
    name: "Aliquot-Bin-Med",
    n: 4096,
    m: 2048,
    w_a: 34,
    w_b: 34,
    l_a: 128,
    l_b: 64,
    rs_n: 64,
    rs_k: 32,
};

pub const ALIQUOT_BIN_128_L1: AliquotBinParams = AliquotBinParams {
    name: "Aliquot-Bin-128-L1",
    n: 57344,
    m: 28672,
    w_a: 138,
    w_b: 138,
    l_a: 128,
    l_b: 56,
    rs_n: 56,
    rs_k: 16,
};

pub const ALIQUOT_BIN_128: AliquotBinParams = AliquotBinParams {
    name: "Aliquot-Bin-128",
    n: 65536,
    m: 32768,
    w_a: 148,
    w_b: 148,
    l_a: 128,
    l_b: 80,
    rs_n: 80,
    rs_k: 32,
};

#[inline]
fn build_m4ri_table_256_pair(eight_rows: &[[u64; 2]; 8]) -> [[u64; 2]; 256] {
    let mut tab = [[0u64; 2]; 256];
    for bit in 0..8 {
        let step = 1usize << bit;
        let r0 = eight_rows[bit][0];
        let r1 = eight_rows[bit][1];
        for i in 0..step {
            tab[step + i][0] = tab[i][0] ^ r0;
            tab[step + i][1] = tab[i][1] ^ r1;
        }
    }
    tab
}

/// Data-oblivious constant-time sampling of secret `X in F_2^{n x 128}` as `n` rows of `[u64; 2]`.
fn sample_bin_x_rows_ct(seed_x: &[u8; 32], p: &AliquotBinParams) -> Vec<[u64; 2]> {
    let n_words = p.n / 64;
    let mut col_words = vec![vec![0u64; n_words]; 128];
    let mut pos = vec![0u32; p.w_a];
    for j in 0..128u16 {
        let mut xof = Shake256::new();
        xof.absorb(b"Aliquot-Bin-X|");
        xof.absorb(seed_x);
        xof.absorb(&j.to_le_bytes());
        ct_sample_fixed_weight_indices(&mut xof, p.n, p.w_a, &mut pos);
        ct_scatter_bits_u64(&pos, &mut col_words[j as usize]);
    }
    // Transpose 128 bitsets of length n -> x_rows[n][2] (0 secret branches, 0 secret indexing)
    let mut x_rows = vec![[0u64; 2]; p.n];
    for j in 0..128 {
        let w_dst = j >> 6;
        let bit_dst = j & 63;
        let cw = &col_words[j];
        for r in 0..p.n {
            let bit = (cw[r >> 6] >> (r & 63)) & 1;
            x_rows[r][w_dst] |= bit << bit_dst;
        }
    }
    x_rows
}

#[inline]
fn expand_bin_a_strip(seed_a: &[u8; 32], strip_idx: u32, out: &mut [u8]) {
    shake256_once(&[b"Aliquot-Bin-A|", seed_a, &strip_idx.to_le_bytes()], out);
}

pub struct AliquotBinKem {
    pub params: AliquotBinParams,
    rs: ReedSolomonCt,
}

impl AliquotBinKem {
    pub fn new(params: AliquotBinParams) -> Self {
        let rs = ReedSolomonCt::new(params.rs_n, params.rs_k);
        Self { params, rs }
    }

    pub fn pke_keygen(&self, seed_a: &[u8; 32], seed_x: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let x_rows = sample_bin_x_rows_ct(seed_x, p);
        let mut pk = vec![0u8; p.pk_bytes()];
        pk[..32].copy_from_slice(seed_a);

        let mut a_strip = vec![0u8; p.n];
        let n_strips = p.m / 8;
        for s in 0..n_strips {
            expand_bin_a_strip(seed_a, s as u32, &mut a_strip);
            let mut b8 = [[0u64; 2]; 8];
            for c in 0..p.n {
                let a = a_strip[c]; // PUBLIC!
                let x0 = x_rows[c][0];
                let x1 = x_rows[c][1];
                for rb in 0..8 {
                    let mask = 0u64.wrapping_sub(((a >> rb) & 1) as u64);
                    b8[rb][0] ^= mask & x0;
                    b8[rb][1] ^= mask & x1;
                }
            }
            for rb in 0..8 {
                let row_idx = 8 * s + rb;
                let off = 32 + row_idx * 16;
                pk[off..off + 8].copy_from_slice(&b8[rb][0].to_le_bytes());
                pk[off + 8..off + 16].copy_from_slice(&b8[rb][1].to_le_bytes());
            }
        }
        pk
    }

    pub fn pke_encrypt(&self, pk: &[u8], mu: &[u8], theta: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let mut seed_a = [0u8; 32];
        seed_a.copy_from_slice(&pk[..32]);

        // Expand dense uniform solvent R into column-major `r_cols: Vec<[u64; 2]>` of length m
        let r_bytes_per_col = (p.l_b + 7) / 8;
        let mut r_raw = vec![0u8; p.m * r_bytes_per_col];
        shake256_once(&[b"Aliquot-Bin-R|", theta], &mut r_raw);
        let tail_bits = p.l_b & 63;
        let hi_mask = if p.l_b <= 64 {
            0u64
        } else {
            (1u64 << tail_bits) - 1
        };
        let lo_mask = if p.l_b < 64 {
            (1u64 << p.l_b) - 1
        } else {
            u64::MAX
        };

        let mut r_cols = vec![[0u64; 2]; p.m];
        for r in 0..p.m {
            let sl = &r_raw[r * r_bytes_per_col..(r + 1) * r_bytes_per_col];
            let mut w0 = 0u64;
            let mut w1 = 0u64;
            for (bi, &b) in sl.iter().enumerate() {
                if bi < 8 {
                    w0 |= (b as u64) << (bi * 8);
                } else {
                    w1 |= (b as u64) << ((bi - 8) * 8);
                }
            }
            r_cols[r][0] = w0 & lo_mask;
            r_cols[r][1] = w1 & hi_mask;
        }

        // U_col = R * A via 8-row M4RI table indexed ONLY by PUBLIC `a_strip[c]` bytes!
        let mut u_cols = vec![[0u64; 2]; p.n];
        let mut a_strip = vec![0u8; p.n];
        let n_strips = p.m / 8;
        for s in 0..n_strips {
            expand_bin_a_strip(&seed_a, s as u32, &mut a_strip);
            let mut eight = [[0u64; 2]; 8];
            eight.copy_from_slice(&r_cols[8 * s..8 * s + 8]);
            let tab = build_m4ri_table_256_pair(&eight);
            for c in 0..p.n {
                let idx = a_strip[c] as usize; // PUBLIC!
                u_cols[c][0] ^= tab[idx][0];
                u_cols[c][1] ^= tab[idx][1];
            }
        }

        // Sample sparse ink E obliviously (L_B rows, exact weight w_b each) and XOR into u_cols
        let n_words = p.n / 64;
        let mut e_words = vec![0u64; n_words];
        let mut pos = vec![0u32; p.w_b];
        for i in 0..p.l_b {
            e_words.fill(0);
            let mut xof = Shake256::new();
            xof.absorb(b"Aliquot-Bin-E|");
            xof.absorb(theta);
            xof.absorb(&(i as u16).to_le_bytes());
            ct_sample_fixed_weight_indices(&mut xof, p.n, p.w_b, &mut pos);
            ct_scatter_bits_u64(&pos, &mut e_words);
            let w_dst = i >> 6;
            let bit_dst = i & 63;
            for c in 0..p.n {
                let bit = (e_words[c >> 6] >> (c & 63)) & 1;
                u_cols[c][w_dst] ^= bit << bit_dst;
            }
        }

        // Pack U row-major: L_B rows x (n/8) bytes
        let u_row_bytes = p.n / 8;
        let u_total = p.l_b * u_row_bytes;
        let mut ct = vec![0u8; p.ct_bytes()];
        for c in 0..p.n {
            let byte_c = c >> 3;
            let bit_c = (c & 7) as u8;
            let u0 = u_cols[c][0];
            let u1 = u_cols[c][1];
            for i in 0..p.l_b {
                let bit = if i < 64 {
                    ((u0 >> i) & 1) as u8
                } else {
                    ((u1 >> (i - 64)) & 1) as u8
                };
                ct[i * u_row_bytes + byte_c] |= bit << bit_c;
            }
        }

        // V = R * B xor Encode_{RS+RM(1,7)}(mu), constant-time masked accumulation in secret R
        let mut v_rows = vec![[0u64; 2]; p.l_b];
        for r in 0..p.m {
            let off = 32 + r * 16;
            let b0 = u64::from_le_bytes(pk[off..off + 8].try_into().unwrap());
            let b1 = u64::from_le_bytes(pk[off + 8..off + 16].try_into().unwrap());
            let r0 = r_cols[r][0];
            let r1 = r_cols[r][1];
            for i in 0..p.l_b {
                let bit = if i < 64 {
                    (r0 >> i) & 1
                } else {
                    (r1 >> (i - 64)) & 1
                };
                let mask = ct_bit_to_mask_u64(bit);
                v_rows[i][0] ^= mask & b0;
                v_rows[i][1] ^= mask & b1;
            }
        }

        let rs_cw = self.rs.encode_ct(mu);
        let rm_bits = rm17_encode(&rs_cw, 1);
        for i in 0..p.l_b {
            let mut e0 = 0u64;
            let mut e1 = 0u64;
            let base = i * 128;
            for b in 0..64 {
                e0 |= (rm_bits[base + b] as u64) << b;
                e1 |= (rm_bits[base + 64 + b] as u64) << b;
            }
            v_rows[i][0] ^= e0;
            v_rows[i][1] ^= e1;
            let off = u_total + i * 16;
            ct[off..off + 8].copy_from_slice(&v_rows[i][0].to_le_bytes());
            ct[off + 8..off + 16].copy_from_slice(&v_rows[i][1].to_le_bytes());
        }
        ct
    }

    pub fn pke_decrypt(&self, seed_x: &[u8; 32], ct: &[u8]) -> Vec<u8> {
        let p = &self.params;
        let x_rows = sample_bin_x_rows_ct(seed_x, p);
        let u_row_bytes = p.n / 8;
        let u_total = p.l_b * u_row_bytes;

        let mut d_rows = vec![[0u64; 2]; p.l_b];
        for i in 0..p.l_b {
            let off = u_total + i * 16;
            d_rows[i][0] = u64::from_le_bytes(ct[off..off + 8].try_into().unwrap());
            d_rows[i][1] = u64::from_le_bytes(ct[off + 8..off + 16].try_into().unwrap());
        }

        // D = V xor U * X via 8-row M4RI table on secret X indexed ONLY by PUBLIC ciphertext U!
        for g in 0..u_row_bytes {
            let mut eight = [[0u64; 2]; 8];
            eight.copy_from_slice(&x_rows[8 * g..8 * g + 8]);
            let tab = build_m4ri_table_256_pair(&eight);
            for i in 0..p.l_b {
                let u_byte = ct[i * u_row_bytes + g] as usize; // PUBLIC ciphertext!
                d_rows[i][0] ^= tab[u_byte][0];
                d_rows[i][1] ^= tab[u_byte][1];
            }
        }

        // Unpack D rows into bit slice for branchless 7-stage FWHT RM(1,7) ML decoder
        let mut flat_bits = vec![0u8; p.l_b * 128];
        for i in 0..p.l_b {
            let base = i * 128;
            let d0 = d_rows[i][0];
            let d1 = d_rows[i][1];
            for b in 0..64 {
                flat_bits[base + b] = ((d0 >> b) & 1) as u8;
                flat_bits[base + 64 + b] = ((d1 >> b) & 1) as u8;
            }
        }
        let noisy_rs = rm17_decode_ct(&flat_bits, p.l_b, 1);
        self.rs.decode_ct(&noisy_rs)
    }

    pub fn keygen_deterministic(&self, seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let raw = shake256_32(&[b"Aliquot-Bin-Seed|", seed]);
        let mut exp = [0u8; 96];
        shake256_once(&[b"Aliquot-Bin-KG|", &raw], &mut exp);
        let mut seed_a = [0u8; 32];
        let mut seed_x = [0u8; 32];
        let mut z_rej = [0u8; 32];
        seed_a.copy_from_slice(&exp[0..32]);
        seed_x.copy_from_slice(&exp[32..64]);
        z_rej.copy_from_slice(&exp[64..96]);

        let pk = self.pke_keygen(&seed_a, &seed_x);
        let pk_hash = shake256_32(&[b"Aliquot-Bin-PK|", &pk]);
        let mut sk = Vec::with_capacity(self.params.sk_bytes());
        sk.extend_from_slice(&seed_x);
        sk.extend_from_slice(&z_rej);
        sk.extend_from_slice(&pk_hash);
        sk.extend_from_slice(&pk);
        (pk, sk)
    }

    pub fn encaps_deterministic(&self, pk: &[u8], seed: &[u8; 32]) -> (Vec<u8>, [u8; 32]) {
        assert_eq!(pk.len(), self.params.pk_bytes());
        let mut mu = vec![0u8; self.params.msg_bytes()];
        shake256_once(&[b"Aliquot-Bin-Mu|", seed], &mut mu);
        let pk_hash = shake256_32(&[b"Aliquot-Bin-PK|", pk]);
        let theta = shake256_32(&[b"Aliquot-Bin-FO|", &pk_hash, &mu]);
        let ct = self.pke_encrypt(pk, &mu, &theta);
        let ss = shake256_32(&[b"Aliquot-Bin-K|", &pk_hash, &mu, &ct]);
        (ct, ss)
    }

    pub fn decaps(&self, sk: &[u8], ct: &[u8]) -> [u8; 32] {
        assert_eq!(sk.len(), self.params.sk_bytes());
        assert_eq!(ct.len(), self.params.ct_bytes());
        let mut seed_x = [0u8; 32];
        let mut z_rej = [0u8; 32];
        let mut pk_hash = [0u8; 32];
        seed_x.copy_from_slice(&sk[0..32]);
        z_rej.copy_from_slice(&sk[32..64]);
        pk_hash.copy_from_slice(&sk[64..96]);
        let pk = &sk[96..];

        let mu_hat = self.pke_decrypt(&seed_x, ct);
        let theta_hat = shake256_32(&[b"Aliquot-Bin-FO|", &pk_hash, &mu_hat]);
        let ct_hat = self.pke_encrypt(pk, &mu_hat, &theta_hat);

        let k_valid = shake256_32(&[b"Aliquot-Bin-K|", &pk_hash, &mu_hat, ct]);
        let k_rej = shake256_32(&[b"Aliquot-Bin-Rej|", &z_rej, ct]);
        let ok_mask = ct_eq_u8_slice(&ct_hat, ct);
        let mut out = [0u8; 32];
        ct_select_bytes(ok_mask, &k_valid, &k_rej, &mut out);
        black_box(out)
    }
}

// ============================================================================
// 3. Subtrack A2: Constant-Time Aliquot-LWR-KEM (Unstructured Matrix-LWR, DFR=0)
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub struct AliquotLwrParams {
    pub name: &'static str,
    pub n: usize,
    pub q: u16,
    pub p: u16,
    pub p_v: u16,
    pub h_s: usize,
    pub h_r: usize,
    pub nbar: usize,
}

impl AliquotLwrParams {
    pub const fn bits_p(&self) -> usize {
        if self.p == 512 { 9 } else { 10 }
    }
    pub const fn bits_pv(&self) -> usize {
        if self.p_v == 16 { 4 } else { 5 }
    }
    pub const fn pk_bytes(&self) -> usize {
        32 + (self.n * self.nbar * self.bits_p()) / 8
    }
    pub const fn sk_bytes(&self) -> usize {
        96 + self.pk_bytes()
    }
    pub const fn ct_bytes(&self) -> usize {
        (self.nbar * self.n * self.bits_p()) / 8 + (self.nbar * self.nbar * self.bits_pv()) / 8
    }
}

pub const ALIQUOT_LWR_TOY: AliquotLwrParams = AliquotLwrParams {
    name: "Aliquot-LWR-Toy",
    n: 128,
    q: 4096,
    p: 512,
    p_v: 16,
    h_s: 32,
    h_r: 32,
    nbar: 16,
};

pub const ALIQUOT_LWR_MED: AliquotLwrParams = AliquotLwrParams {
    name: "Aliquot-LWR-Med",
    n: 384,
    q: 4096,
    p: 512,
    p_v: 16,
    h_s: 96,
    h_r: 96,
    nbar: 16,
};

pub const ALIQUOT_LWR_128: AliquotLwrParams = AliquotLwrParams {
    name: "Aliquot-LWR-128",
    n: 896,
    q: 16384,
    p: 1024,
    p_v: 32,
    h_s: 224,
    h_r: 224,
    nbar: 16,
};

fn expand_lwr_matrix_a(seed_a: &[u8; 32], p: &AliquotLwrParams) -> Vec<u16> {
    let n = p.n;
    let total = n * n;
    let mut mat = vec![0u16; total];
    if p.q == 4096 {
        let mut raw = vec![0u8; (total * 3) / 2];
        shake256_once(&[b"Aliquot-LWR-A|", seed_a], &mut raw);
        let mut idx = 0;
        for chunk in raw.chunks_exact(3) {
            let b0 = chunk[0] as u16;
            let b1 = chunk[1] as u16;
            let b2 = chunk[2] as u16;
            mat[idx] = b0 | ((b1 & 0x0F) << 8);
            mat[idx + 1] = (b1 >> 4) | (b2 << 4);
            idx += 2;
        }
    } else {
        let mut raw = vec![0u8; (total * 7) / 4];
        shake256_once(&[b"Aliquot-LWR-A|", seed_a], &mut raw);
        let mut idx = 0;
        for r in raw.chunks_exact(7) {
            let r0 = r[0] as u16;
            let r1 = r[1] as u16;
            let r2 = r[2] as u16;
            let r3 = r[3] as u16;
            let r4 = r[4] as u16;
            let r5 = r[5] as u16;
            let r6 = r[6] as u16;
            mat[idx] = r0 | ((r1 & 0x3F) << 8);
            mat[idx + 1] = (r1 >> 6) | (r2 << 2) | ((r3 & 0x0F) << 10);
            mat[idx + 2] = (r3 >> 4) | (r4 << 4) | ((r5 & 0x03) << 12);
            mat[idx + 3] = (r5 >> 2) | (r6 << 6);
            idx += 4;
        }
    }
    mat
}

fn sample_lwr_ternary_vec_ct(domain: &[u8], seed: &[u8; 32], idx: u16, n: usize, weight: usize) -> Vec<i16> {
    let mut xof = Shake256::new();
    xof.absorb(domain);
    xof.absorb(seed);
    xof.absorb(&idx.to_le_bytes());
    let mut pos = vec![0u32; weight];
    ct_sample_fixed_weight_indices(&mut xof, n, weight, &mut pos);
    let sign_words_n = (weight + 63) / 64;
    let mut sign_words = vec![0u64; sign_words_n];
    for sw in &mut sign_words {
        *sw = xof.next_u64();
    }
    let mut out = vec![0i16; n];
    ct_scatter_ternary_i16(&pos, &sign_words, &mut out);
    out
}

/// Sample `S in {-1, 0, 1}^{n x nbar}` stored row-major (`S[row * nbar + col]`) in constant time.
fn sample_lwr_s_ct(seed_s: &[u8; 32], p: &AliquotLwrParams) -> Vec<i16> {
    let mut s_mat = vec![0i16; p.n * p.nbar];
    for j in 0..p.nbar {
        let col = sample_lwr_ternary_vec_ct(b"Aliquot-LWR-S|", seed_s, j as u16, p.n, p.h_s);
        for r in 0..p.n {
            s_mat[r * p.nbar + j] = col[r];
        }
    }
    s_mat
}

/// Sample `R in {-1, 0, 1}^{nbar x n}` stored row-major (`R[row * n + col]`) in constant time.
fn sample_lwr_r_ct(theta: &[u8; 32], p: &AliquotLwrParams) -> Vec<i16> {
    let mut r_mat = vec![0i16; p.nbar * p.n];
    for i in 0..p.nbar {
        let row = sample_lwr_ternary_vec_ct(b"Aliquot-LWR-R|", theta, i as u16, p.n, p.h_r);
        r_mat[i * p.n..(i + 1) * p.n].copy_from_slice(&row);
    }
    r_mat
}

fn pack_p_vals(vals: &[u16], p_mod: u16, out: &mut [u8]) {
    if p_mod == 512 {
        for (grp, g) in vals.chunks_exact(8).enumerate() {
            let o = &mut out[9 * grp..9 * grp + 9];
            o[0] = (g[0] & 0xFF) as u8;
            o[1] = (((g[0] >> 8) & 0x01) | ((g[1] & 0x7F) << 1)) as u8;
            o[2] = (((g[1] >> 7) & 0x03) | ((g[2] & 0x3F) << 2)) as u8;
            o[3] = (((g[2] >> 6) & 0x07) | ((g[3] & 0x1F) << 3)) as u8;
            o[4] = (((g[3] >> 5) & 0x0F) | ((g[4] & 0x0F) << 4)) as u8;
            o[5] = (((g[4] >> 4) & 0x1F) | ((g[5] & 0x07) << 5)) as u8;
            o[6] = (((g[5] >> 3) & 0x3F) | ((g[6] & 0x03) << 6)) as u8;
            o[7] = (((g[6] >> 2) & 0x7F) | ((g[7] & 0x01) << 7)) as u8;
            o[8] = ((g[7] >> 1) & 0xFF) as u8;
        }
    } else {
        for (grp, g) in vals.chunks_exact(4).enumerate() {
            let o = &mut out[5 * grp..5 * grp + 5];
            o[0] = (g[0] & 0xFF) as u8;
            o[1] = (((g[0] >> 8) & 0x03) | ((g[1] & 0x3F) << 2)) as u8;
            o[2] = (((g[1] >> 6) & 0x0F) | ((g[2] & 0x0F) << 4)) as u8;
            o[3] = (((g[2] >> 4) & 0x3F) | ((g[3] & 0x03) << 6)) as u8;
            o[4] = ((g[3] >> 2) & 0xFF) as u8;
        }
    }
}

fn unpack_p_vals(buf: &[u8], p_mod: u16, count: usize) -> Vec<u16> {
    let mut vals = vec![0u16; count];
    if p_mod == 512 {
        for (grp, r) in buf.chunks_exact(9).enumerate() {
            let g = &mut vals[8 * grp..8 * grp + 8];
            g[0] = (r[0] as u16) | (((r[1] & 0x01) as u16) << 8);
            g[1] = ((r[1] >> 1) as u16) | (((r[2] & 0x03) as u16) << 7);
            g[2] = ((r[2] >> 2) as u16) | (((r[3] & 0x07) as u16) << 6);
            g[3] = ((r[3] >> 3) as u16) | (((r[4] & 0x0F) as u16) << 5);
            g[4] = ((r[4] >> 4) as u16) | (((r[5] & 0x1F) as u16) << 4);
            g[5] = ((r[5] >> 5) as u16) | (((r[6] & 0x3F) as u16) << 3);
            g[6] = ((r[6] >> 6) as u16) | (((r[7] & 0x7F) as u16) << 2);
            g[7] = ((r[7] >> 7) as u16) | ((r[8] as u16) << 1);
        }
    } else {
        for (grp, r) in buf.chunks_exact(5).enumerate() {
            let g = &mut vals[4 * grp..4 * grp + 4];
            g[0] = (r[0] as u16) | (((r[1] & 0x03) as u16) << 8);
            g[1] = ((r[1] >> 2) as u16) | (((r[2] & 0x0F) as u16) << 6);
            g[2] = ((r[2] >> 4) as u16) | (((r[3] & 0x3F) as u16) << 4);
            g[3] = ((r[3] >> 6) as u16) | ((r[4] as u16) << 2);
        }
    }
    vals
}

fn pack_pv_vals(vals: &[u16], p_v: u16, out: &mut [u8]) {
    if p_v == 16 {
        for i in 0..(vals.len() / 2) {
            out[i] = ((vals[2 * i] & 0x0F) | ((vals[2 * i + 1] & 0x0F) << 4)) as u8;
        }
    } else {
        for (grp, g) in vals.chunks_exact(8).enumerate() {
            let o = &mut out[5 * grp..5 * grp + 5];
            o[0] = ((g[0] & 0x1F) | ((g[1] & 0x07) << 5)) as u8;
            o[1] = (((g[1] >> 3) & 0x03) | ((g[2] & 0x1F) << 2) | ((g[3] & 0x01) << 7)) as u8;
            o[2] = (((g[3] >> 1) & 0x0F) | ((g[4] & 0x0F) << 4)) as u8;
            o[3] = (((g[4] >> 4) & 0x01) | ((g[5] & 0x1F) << 1) | ((g[6] & 0x03) << 6)) as u8;
            o[4] = (((g[6] >> 2) & 0x07) | ((g[7] & 0x1F) << 3)) as u8;
        }
    }
}

fn unpack_pv_vals(buf: &[u8], p_v: u16, count: usize) -> Vec<u16> {
    let mut vals = vec![0u16; count];
    if p_v == 16 {
        for (i, &b) in buf.iter().enumerate() {
            vals[2 * i] = (b & 0x0F) as u16;
            vals[2 * i + 1] = ((b >> 4) & 0x0F) as u16;
        }
    } else {
        for (grp, b) in buf.chunks_exact(5).enumerate() {
            let g = &mut vals[8 * grp..8 * grp + 8];
            g[0] = (b[0] & 0x1F) as u16;
            g[1] = (((b[0] >> 5) & 0x07) | ((b[1] & 0x03) << 3)) as u16;
            g[2] = ((b[1] >> 2) & 0x1F) as u16;
            g[3] = (((b[1] >> 7) & 0x01) | ((b[2] & 0x0F) << 1)) as u16;
            g[4] = (((b[2] >> 4) & 0x0F) | ((b[3] & 0x01) << 4)) as u16;
            g[5] = ((b[3] >> 1) & 0x1F) as u16;
            g[6] = (((b[3] >> 6) & 0x03) | ((b[4] & 0x07) << 2)) as u16;
            g[7] = ((b[4] >> 3) & 0x1F) as u16;
        }
    }
    vals
}

pub struct AliquotLwrKem {
    pub params: AliquotLwrParams,
}

impl AliquotLwrKem {
    pub const fn new(params: AliquotLwrParams) -> Self {
        Self { params }
    }

    pub fn pke_keygen(&self, seed_a: &[u8; 32], seed_s: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let mat_a = expand_lwr_matrix_a(seed_a, p);
        let s_mat = sample_lwr_s_ct(seed_s, p);
        let q_mask = (p.q - 1) as u32;
        let p_mask = p.p - 1;
        let shift_qp = (p.q / p.p) as u32;
        let half_qp = shift_qp >> 1;

        let mut b_mat = vec![0u16; p.n * p.nbar];
        for i in 0..p.n {
            let a_row = &mat_a[i * p.n..(i + 1) * p.n];
            let mut acc = [0i32; 16];
            for k in 0..p.n {
                let aik = a_row[k] as i32;
                let s_row = &s_mat[k * p.nbar..(k + 1) * p.nbar];
                for j in 0..p.nbar {
                    acc[j] = acc[j].wrapping_add(aik * (s_row[j] as i32));
                }
            }
            for j in 0..p.nbar {
                let mod_q = (acc[j] as u32) & q_mask;
                b_mat[i * p.nbar + j] = (((mod_q + half_qp) / shift_qp) as u16) & p_mask;
            }
        }
        let mut pk = vec![0u8; p.pk_bytes()];
        pk[..32].copy_from_slice(seed_a);
        pack_p_vals(&b_mat, p.p, &mut pk[32..]);
        pk
    }

    pub fn pke_encrypt(&self, pk: &[u8], m32: &[u8; 32], theta: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let mut seed_a = [0u8; 32];
        seed_a.copy_from_slice(&pk[..32]);
        let b_mat = unpack_p_vals(&pk[32..], p.p, p.n * p.nbar);
        let mat_a = expand_lwr_matrix_a(&seed_a, p);
        let r_mat = sample_lwr_r_ct(theta, p);

        let q_mask = (p.q - 1) as u32;
        let p_mask = p.p - 1;
        let pv_mask = p.p_v - 1;
        let shift_qp = (p.q / p.p) as u32;
        let half_qp = shift_qp >> 1;
        let shift_ppv = p.p / p.p_v;
        let half_ppv = shift_ppv >> 1;
        let half_p = p.p >> 1;

        // U = Round_{q->p}(R * A)
        let mut u_mat = vec![0u16; p.nbar * p.n];
        for i in 0..p.nbar {
            let r_row = &r_mat[i * p.n..(i + 1) * p.n];
            let mut acc = vec![0i32; p.n];
            for k in 0..p.n {
                let rik = r_row[k] as i32;
                let a_row = &mat_a[k * p.n..(k + 1) * p.n];
                for j in 0..p.n {
                    acc[j] = acc[j].wrapping_add(rik * (a_row[j] as i32));
                }
            }
            for j in 0..p.n {
                let mod_q = (acc[j] as u32) & q_mask;
                u_mat[i * p.n + j] = (((mod_q + half_qp) / shift_qp) as u16) & p_mask;
            }
        }

        // V = Round_{p->p_v}(R * B + (p/2) * M)
        let mut v_mat = vec![0u16; p.nbar * p.nbar];
        for i in 0..p.nbar {
            let r_row = &r_mat[i * p.n..(i + 1) * p.n];
            let mut acc = [0i32; 16];
            for k in 0..p.n {
                let rik = r_row[k] as i32;
                let b_row = &b_mat[k * p.nbar..(k + 1) * p.nbar];
                for j in 0..p.nbar {
                    acc[j] = acc[j].wrapping_add(rik * (b_row[j] as i32));
                }
            }
            for j in 0..p.nbar {
                let bit_idx = i * p.nbar + j;
                let m_bit = ((m32[bit_idx >> 3] >> (bit_idx & 7)) & 1) as u16;
                let rb_mod_p = (acc[j] as u16) & p_mask;
                let w_enc = rb_mod_p.wrapping_add(m_bit.wrapping_mul(half_p)) & p_mask;
                v_mat[bit_idx] = (w_enc.wrapping_add(half_ppv) / shift_ppv) & pv_mask;
            }
        }

        let u_len = (p.nbar * p.n * p.bits_p()) / 8;
        let mut ct = vec![0u8; p.ct_bytes()];
        pack_p_vals(&u_mat, p.p, &mut ct[..u_len]);
        pack_pv_vals(&v_mat, p.p_v, &mut ct[u_len..]);
        ct
    }

    pub fn pke_decrypt(&self, seed_s: &[u8; 32], ct: &[u8]) -> [u8; 32] {
        let p = &self.params;
        let u_len = (p.nbar * p.n * p.bits_p()) / 8;
        let u_mat = unpack_p_vals(&ct[..u_len], p.p, p.nbar * p.n);
        let v_mat = unpack_pv_vals(&ct[u_len..], p.p_v, p.nbar * p.nbar);
        let s_mat = sample_lwr_s_ct(seed_s, p);

        let p_mask = p.p - 1;
        let scale = p.p / p.p_v;
        let half_p = (p.p >> 1) as i32;
        let qtr_p = (p.p >> 2) as u32;
        let mut m_hat = [0u8; 32];

        for i in 0..p.nbar {
            let u_row = &u_mat[i * p.n..(i + 1) * p.n];
            let mut acc = [0i32; 16];
            for k in 0..p.n {
                let uik = u_row[k] as i32;
                let s_row = &s_mat[k * p.nbar..(k + 1) * p.nbar];
                for j in 0..p.nbar {
                    acc[j] = acc[j].wrapping_add(uik * (s_row[j] as i32));
                }
            }
            for j in 0..p.nbar {
                let idx = i * p.nbar + j;
                let us = (acc[j] as u16) & p_mask;
                let v_lift = v_mat[idx].wrapping_mul(scale) & p_mask;
                let diff = v_lift.wrapping_sub(us) & p_mask;
                let centered = (((diff as i32) + half_p) & (p_mask as i32)) - half_p;
                let smask = centered >> 31;
                let abs_c = ((centered ^ smask).wrapping_sub(smask)) as u32;
                let bit = (ct_ge_u32(abs_c, qtr_p) & 1) as u8;
                m_hat[idx >> 3] |= bit << (idx & 7);
            }
        }
        m_hat
    }

    pub fn keygen_deterministic(&self, seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let raw = shake256_32(&[b"Aliquot-LWR-Seed|", seed]);
        let mut exp = [0u8; 96];
        shake256_once(&[b"Aliquot-LWR-KG|", &raw], &mut exp);
        let mut seed_a = [0u8; 32];
        let mut seed_s = [0u8; 32];
        let mut z_rej = [0u8; 32];
        seed_a.copy_from_slice(&exp[0..32]);
        seed_s.copy_from_slice(&exp[32..64]);
        z_rej.copy_from_slice(&exp[64..96]);

        let pk = self.pke_keygen(&seed_a, &seed_s);
        let pk_hash = shake256_32(&[b"Aliquot-LWR-PK|", &pk]);
        let mut sk = Vec::with_capacity(self.params.sk_bytes());
        sk.extend_from_slice(&seed_s);
        sk.extend_from_slice(&z_rej);
        sk.extend_from_slice(&pk_hash);
        sk.extend_from_slice(&pk);
        (pk, sk)
    }

    pub fn encaps_deterministic(&self, pk: &[u8], seed: &[u8; 32]) -> (Vec<u8>, [u8; 32]) {
        assert_eq!(pk.len(), self.params.pk_bytes());
        let mu = shake256_32(&[b"Aliquot-LWR-Mu|", seed]);
        let pk_hash = shake256_32(&[b"Aliquot-LWR-PK|", pk]);
        let theta = shake256_32(&[b"Aliquot-LWR-FO|", &pk_hash, &mu]);
        let ct = self.pke_encrypt(pk, &mu, &theta);
        let ss = shake256_32(&[b"Aliquot-LWR-K|", &pk_hash, &mu, &ct]);
        (ct, ss)
    }

    pub fn decaps(&self, sk: &[u8], ct: &[u8]) -> [u8; 32] {
        assert_eq!(sk.len(), self.params.sk_bytes());
        assert_eq!(ct.len(), self.params.ct_bytes());
        let mut seed_s = [0u8; 32];
        let mut z_rej = [0u8; 32];
        let mut pk_hash = [0u8; 32];
        seed_s.copy_from_slice(&sk[0..32]);
        z_rej.copy_from_slice(&sk[32..64]);
        pk_hash.copy_from_slice(&sk[64..96]);
        let pk = &sk[96..];

        let mu_hat = self.pke_decrypt(&seed_s, ct);
        let theta_hat = shake256_32(&[b"Aliquot-LWR-FO|", &pk_hash, &mu_hat]);
        let ct_hat = self.pke_encrypt(pk, &mu_hat, &theta_hat);

        let k_valid = shake256_32(&[b"Aliquot-LWR-K|", &pk_hash, &mu_hat, ct]);
        let k_rej = shake256_32(&[b"Aliquot-LWR-Rej|", &z_rej, ct]);
        let ok_mask = ct_eq_u8_slice(&ct_hat, ct);
        let mut out = [0u8; 32];
        ct_select_bytes(ok_mask, &k_valid, &k_rej, &mut out);
        black_box(out)
    }
}

// ============================================================================
// 4. Subtrack A3: Aliquot-Dual-KEM (Primary Surviving Structure-Free KEM)
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub struct AliquotDualParams {
    pub name: &'static str,
    pub lwr: AliquotLwrParams,
    pub binary: AliquotBinParams,
}

impl AliquotDualParams {
    pub const fn pk_bytes(&self) -> usize {
        self.lwr.pk_bytes() + self.binary.pk_bytes()
    }
    pub const fn sk_bytes(&self) -> usize {
        128 + self.pk_bytes()
    }
    pub const fn ct_bytes(&self) -> usize {
        self.lwr.ct_bytes() + self.binary.ct_bytes()
    }
}

pub const ALIQUOT_DUAL_TOY: AliquotDualParams = AliquotDualParams {
    name: "Aliquot-Dual-KEM-Toy",
    lwr: ALIQUOT_LWR_TOY,
    binary: ALIQUOT_BIN_TOY,
};

pub const ALIQUOT_DUAL_MED: AliquotDualParams = AliquotDualParams {
    name: "Aliquot-Dual-KEM-Med",
    lwr: ALIQUOT_LWR_MED,
    binary: ALIQUOT_BIN_MED,
};

pub const ALIQUOT_DUAL_128: AliquotDualParams = AliquotDualParams {
    name: "Aliquot-Dual-KEM-128",
    lwr: ALIQUOT_LWR_128,
    binary: ALIQUOT_BIN_128,
};

pub struct AliquotDualKem {
    pub params: AliquotDualParams,
    pub leg1: AliquotLwrKem,
    pub leg2: AliquotBinKem,
}

impl AliquotDualKem {
    pub fn new(params: AliquotDualParams) -> Self {
        Self {
            params,
            leg1: AliquotLwrKem::new(params.lwr),
            leg2: AliquotBinKem::new(params.binary),
        }
    }

    pub fn keygen_deterministic(&self, seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let raw = shake256_32(&[b"Aliquot-Dual-Seed|", seed]);
        let mut exp = [0u8; 160];
        shake256_once(&[b"Aliquot-Dual-KG|", &raw], &mut exp);
        let mut seed_a1 = [0u8; 32];
        let mut seed_s = [0u8; 32];
        let mut seed_a2 = [0u8; 32];
        let mut seed_x = [0u8; 32];
        let mut z_rej = [0u8; 32];
        seed_a1.copy_from_slice(&exp[0..32]);
        seed_s.copy_from_slice(&exp[32..64]);
        seed_a2.copy_from_slice(&exp[64..96]);
        seed_x.copy_from_slice(&exp[96..128]);
        z_rej.copy_from_slice(&exp[128..160]);

        let pk1 = self.leg1.pke_keygen(&seed_a1, &seed_s);
        let pk2 = self.leg2.pke_keygen(&seed_a2, &seed_x);
        let mut pk = Vec::with_capacity(self.params.pk_bytes());
        pk.extend_from_slice(&pk1);
        pk.extend_from_slice(&pk2);
        let pk_hash = shake256_32(&[b"Aliquot-PK|", &pk]);

        let mut sk = Vec::with_capacity(self.params.sk_bytes());
        sk.extend_from_slice(&seed_s);
        sk.extend_from_slice(&seed_x);
        sk.extend_from_slice(&z_rej);
        sk.extend_from_slice(&pk_hash);
        sk.extend_from_slice(&pk);
        (pk, sk)
    }

    pub fn encaps_deterministic(&self, pk: &[u8], seed: &[u8; 32]) -> (Vec<u8>, [u8; 32]) {
        assert_eq!(pk.len(), self.params.pk_bytes());
        let m = shake256_32(&[b"Aliquot-Dual-M|", seed]);
        let pk_hash = shake256_32(&[b"Aliquot-PK|", pk]);

        let m2_len = self.params.binary.msg_bytes();
        let mut split = vec![0u8; 32 + m2_len];
        shake256_once(&[b"Aliquot-Split|", &pk_hash, &m], &mut split);
        let mut m1 = [0u8; 32];
        m1.copy_from_slice(&split[..32]);
        let m2 = &split[32..];

        let mut coins = [0u8; 64];
        shake256_once(&[b"Aliquot-Coins|", &pk_hash, &m1, m2], &mut coins);
        let mut theta1 = [0u8; 32];
        let mut theta2 = [0u8; 32];
        theta1.copy_from_slice(&coins[..32]);
        theta2.copy_from_slice(&coins[32..64]);

        let pk1 = &pk[..self.params.lwr.pk_bytes()];
        let pk2 = &pk[self.params.lwr.pk_bytes()..];
        let ct1 = self.leg1.pke_encrypt(pk1, &m1, &theta1);
        let ct2 = self.leg2.pke_encrypt(pk2, m2, &theta2);

        let mut ct = Vec::with_capacity(self.params.ct_bytes());
        ct.extend_from_slice(&ct1);
        ct.extend_from_slice(&ct2);
        let ss = shake256_32(&[b"Aliquot-K|", &pk_hash, &m1, m2, &ct]);
        (ct, ss)
    }

    pub fn decaps(&self, sk: &[u8], ct: &[u8]) -> [u8; 32] {
        assert_eq!(sk.len(), self.params.sk_bytes());
        assert_eq!(ct.len(), self.params.ct_bytes());
        let mut seed_s = [0u8; 32];
        let mut seed_x = [0u8; 32];
        let mut z_rej = [0u8; 32];
        let mut pk_hash = [0u8; 32];
        seed_s.copy_from_slice(&sk[0..32]);
        seed_x.copy_from_slice(&sk[32..64]);
        z_rej.copy_from_slice(&sk[64..96]);
        pk_hash.copy_from_slice(&sk[96..128]);
        let pk = &sk[128..];
        let pk1 = &pk[..self.params.lwr.pk_bytes()];
        let pk2 = &pk[self.params.lwr.pk_bytes()..];
        let ct1 = &ct[..self.params.lwr.ct_bytes()];
        let ct2 = &ct[self.params.lwr.ct_bytes()..];

        let m1_hat = self.leg1.pke_decrypt(&seed_s, ct1);
        let m2_hat = self.leg2.pke_decrypt(&seed_x, ct2);

        let mut coins_hat = [0u8; 64];
        shake256_once(&[b"Aliquot-Coins|", &pk_hash, &m1_hat, &m2_hat], &mut coins_hat);
        let mut theta1_hat = [0u8; 32];
        let mut theta2_hat = [0u8; 32];
        theta1_hat.copy_from_slice(&coins_hat[..32]);
        theta2_hat.copy_from_slice(&coins_hat[32..64]);

        let ct1_hat = self.leg1.pke_encrypt(pk1, &m1_hat, &theta1_hat);
        let ct2_hat = self.leg2.pke_encrypt(pk2, &m2_hat, &theta2_hat);

        let ok1 = ct_eq_u8_slice(&ct1_hat, ct1);
        let ok2 = ct_eq_u8_slice(&ct2_hat, ct2);
        let ok_mask = ct_barrier_u8(ok1 & ok2);

        let k_valid = shake256_32(&[b"Aliquot-K|", &pk_hash, &m1_hat, &m2_hat, ct]);
        let k_rej = shake256_32(&[b"Aliquot-Rej|", &z_rej, ct]);
        let mut out = [0u8; 32];
        ct_select_bytes(ok_mask, &k_valid, &k_rej, &mut out);
        black_box(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ct_reed_solomon_all_sets() {
        let mut rng = Shake256::new();
        rng.absorb(b"rs-ct-test");
        for &(n_rs, k_rs) in &[(64usize, 32usize), (56, 16), (80, 32)] {
            let rs = ReedSolomonCt::new(n_rs, k_rs);
            for _ in 0..40 {
                let mut msg = vec![0u8; k_rs];
                rng.squeeze(&mut msg);
                let mut cw = rs.encode_ct(&msg);
                // Zero-error roundtrip
                assert_eq!(rs.decode_ct(&cw), msg);
                // Exact t-byte error recovery
                let mut err_pos = vec![0u32; rs.t];
                ct_sample_fixed_weight_indices(&mut rng, n_rs, rs.t, &mut err_pos);
                for &p in &err_pos {
                    let delta = (rng.next_u8() % 255) + 1;
                    cw[p as usize] ^= delta;
                }
                assert_eq!(rs.decode_ct(&cw), msg, "RS[{},{}] failed max-t recovery!", n_rs, k_rs);
            }
        }
    }

    #[test]
    fn test_aliquot_kem_roundtrips_and_cca2() {
        // Test Bin-Toy, LWR-Toy, Dual-Toy
        let bin_kem = AliquotBinKem::new(ALIQUOT_BIN_TOY);
        let (pk_b, sk_b) = bin_kem.keygen_deterministic(&[0x11u8; 32]);
        let (mut ct_b, ss_b) = bin_kem.encaps_deterministic(&pk_b, &[0x22u8; 32]);
        assert_eq!(bin_kem.decaps(&sk_b, &ct_b), ss_b);
        ct_b[17] ^= 0x01;
        assert_ne!(bin_kem.decaps(&sk_b, &ct_b), ss_b);

        let lwr_kem = AliquotLwrKem::new(ALIQUOT_LWR_TOY);
        let (pk_l, sk_l) = lwr_kem.keygen_deterministic(&[0x33u8; 32]);
        let (mut ct_l, ss_l) = lwr_kem.encaps_deterministic(&pk_l, &[0x44u8; 32]);
        assert_eq!(lwr_kem.decaps(&sk_l, &ct_l), ss_l);
        ct_l[5] ^= 0x80;
        assert_ne!(lwr_kem.decaps(&sk_l, &ct_l), ss_l);

        let dual_kem = AliquotDualKem::new(ALIQUOT_DUAL_TOY);
        let (pk_d, sk_d) = dual_kem.keygen_deterministic(&[0x55u8; 32]);
        let (ct_d, ss_d) = dual_kem.encaps_deterministic(&pk_d, &[0x66u8; 32]);
        assert_eq!(dual_kem.decaps(&sk_d, &ct_d), ss_d);
    }
}
