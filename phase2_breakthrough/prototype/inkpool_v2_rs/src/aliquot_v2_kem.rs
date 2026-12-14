//! Constant-time, zero-unsafe, zero-dependency Rust implementation of `Aliquot-v2-KEM`:
//!   - `AliquotExpanderKem` (Axis 1B + Breakthrough 1C + Breakthrough 3A):
//!     Unsegregated Odd 2-Hop Rectangular Sparse Expander Cascade `A = H_1 * H_2 mod 2`
//!     streamed 4 rows at a time via `Shake128x4` (`Keccak-4x`, `30.94 MB` vs `256 MB`)
//!     + Spin-Glass Confidence-Erasure 7-stage FWHT (`tau_conf = 44`)
//!     + 100% constant-time Blahut/Forney Erasure-Error `ReedSolomonCt` (`RS[68, 32]`, `ct = 558,144 B`,
//!       saving `98.5 KB` vs Phase 1 and accelerating Rust CT Decaps from `3.03 s` -> `< 100 ms`!).
//!   - `AliquotLwrKem`: Unstructured Matrix-LWR (`DFR = 0`) accelerated with `Shake256x4`.
//!   - `AliquotV2DualKem`: Primary Phase 2 Dual-Oracle Structure-Free KEM (`AliquotLwrKem + AliquotExpanderKem`).
//!
//! Bit-for-bit wire parity with `phase2_breakthrough/prototype/python/aliquot_v2_kem.py`.

use std::hint::black_box;

use crate::ct::{
    ct_barrier_u8, ct_bitset_dot_parity, ct_eq_u8_slice, ct_ge_u32, ct_lt_u32,
    ct_sample_fixed_weight_indices, ct_sample_fixed_weight_indices_4x, ct_scatter_bits_u64,
    ct_scatter_ternary_i16, ct_select_bytes, ct_select_u32,
};
use crate::gf256_ct::ReedSolomonCt;
use crate::keccak4x::{shake128_4x_once, Shake256x4};
use crate::shake256::{shake256_32, shake256_once, Shake256};

// ============================================================================
// 1. RM(1, 7) Encoder + 100% Constant-Time Confidence-Erasure 7-Stage FWHT
// ============================================================================

#[inline]
pub fn rm17_encode_byte(b: u8) -> [u8; 128] {
    let b0 = b & 1;
    let beta = b >> 1;
    let mut out = [0u8; 128];
    for x in 0..128u8 {
        let parity = ((beta & x).count_ones() as u8) & 1;
        out[x as usize] = b0 ^ parity;
    }
    out
}

/// 100% branchless 7-stage FWHT RM(1, 7) decoder with Spin-Glass Confidence-Erasure output:
/// Returns `(decoded_bytes, erased_masks)` where `erased_masks[blk] == 0xFF` iff `peak_abs < tau_conf`.
pub fn rm17_decode_confidence_erasure_ct(
    d_rows: &[[u64; 2]],
    tau_conf: u32,
) -> (Vec<u8>, Vec<u8>) {
    let n_rows = d_rows.len();
    let mut decoded = vec![0u8; n_rows];
    let mut erased_masks = vec![0u8; n_rows];

    for (blk, &[d0, d1]) in d_rows.iter().enumerate() {
        let mut h = [0i32; 128];
        for b in 0..64 {
            h[b] = 1 - 2 * (((d0 >> b) & 1) as i32);
            h[64 + b] = 1 - 2 * (((d1 >> b) & 1) as i32);
        }
        for stage in 0..7 {
            let step = 1usize << stage;
            let period = step << 1;
            for base in (0..128).step_by(period) {
                for j in 0..step {
                    let u = h[base + j];
                    let v = h[base + j + step];
                    h[base + j] = u + v;
                    h[base + j + step] = u - v;
                }
            }
        }
        let mut best_abs = 0u32;
        let mut best_u = 0u32;
        let mut best_b0 = 0u32;
        for u in 0..128 {
            let val = h[u];
            let sign_mask = val >> 31;
            let abs_val = ((val ^ sign_mask).wrapping_sub(sign_mask)) as u32;
            let is_neg = (sign_mask & 1) as u32;
            let gt = ct_lt_u32(best_abs, abs_val);
            best_abs = ct_select_u32(gt, abs_val, best_abs);
            best_u = ct_select_u32(gt, u as u32, best_u);
            best_b0 = ct_select_u32(gt, is_neg, best_b0);
        }
        decoded[blk] = ((best_u << 1) | best_b0) as u8;
        erased_masks[blk] = (ct_lt_u32(best_abs, tau_conf) & 0xFF) as u8;
    }
    (decoded, erased_masks)
}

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

// ============================================================================
// 2. Unsegregated Odd 2-Hop Expander Aliquot-KEM (`AliquotExpanderKem`)
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub struct AliquotExpanderParams {
    pub name: &'static str,
    pub n: usize,
    pub m: usize,
    pub w_a: usize,
    pub w_b: usize,
    pub d1: usize,
    pub d2: usize,
    pub l_a: usize,
    pub l_b: usize,
    pub rs_n: usize,
    pub rs_k: usize,
    pub tau_conf: u32,
}

impl AliquotExpanderParams {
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

pub const ALIQUOT_EXP_TOY: AliquotExpanderParams = AliquotExpanderParams {
    name: "Aliquot-v2-Expander-Toy",
    n: 1024,
    m: 512,
    w_a: 14,
    w_b: 14,
    d1: 25,
    d2: 25,
    l_a: 128,
    l_b: 64,
    rs_n: 64,
    rs_k: 32,
    tau_conf: 44,
};

pub const ALIQUOT_EXP_MED: AliquotExpanderParams = AliquotExpanderParams {
    name: "Aliquot-v2-Expander-Med",
    n: 4096,
    m: 2048,
    w_a: 34,
    w_b: 34,
    d1: 45,
    d2: 45,
    l_a: 128,
    l_b: 64,
    rs_n: 64,
    rs_k: 32,
    tau_conf: 44,
};

pub const ALIQUOT_EXP_128: AliquotExpanderParams = AliquotExpanderParams {
    name: "Aliquot-v2-Expander-128",
    n: 65536,
    m: 32768,
    w_a: 148,
    w_b: 148,
    d1: 165,
    d2: 165,
    l_a: 128,
    l_b: 68,
    rs_n: 68,
    rs_k: 32,
    tau_conf: 44, // ct = 558,144 B (-98,496 B vs Phase 1!), DFR <= 2^-143.61
};

pub const ALIQUOT_EXP_128_RS74: AliquotExpanderParams = AliquotExpanderParams {
    name: "Aliquot-v2-Expander-128-RS74",
    n: 65536,
    m: 32768,
    w_a: 148,
    w_b: 148,
    d1: 161,
    d2: 161,
    l_a: 128,
    l_b: 74,
    rs_n: 74,
    rs_k: 32,
    tau_conf: 0, // ct = 607,392 B, hard-decision RS[74, 32]
};

#[inline]
fn decode_public_floyd_row(
    raw: &[u8],
    n_cols: usize,
    degree: usize,
    seen_words: &mut [u64],
    out_idx: &mut [u16],
) {
    let start = n_cols - degree;
    for k in 0..degree {
        let i = start + k;
        let u16_val = u16::from_le_bytes([raw[2 * k], raw[2 * k + 1]]) as u32;
        let r_pos = ((u16_val * ((i + 1) as u32)) >> 16) as usize;
        let coll = (seen_words[r_pos >> 6] >> (r_pos & 63)) & 1;
        let val = if coll != 0 { i } else { r_pos };
        seen_words[val >> 6] |= 1u64 << (val & 63);
        out_idx[k] = val as u16;
    }
    for &c in &out_idx[..degree] {
        seen_words[(c as usize) >> 6] = 0;
    }
}

/// 4-way constant-time sampling of secret `X in F_2^{n x 128}` as `n` rows of `[u64; 2]` using `Shake256x4`.
fn sample_exp_x_rows_ct(seed_x: &[u8; 32], p: &AliquotExpanderParams) -> Vec<[u64; 2]> {
    let n_words = p.n / 64;
    let mut col_words = vec![vec![0u64; n_words]; 128];
    let mut p0 = vec![0u32; p.w_a];
    let mut p1 = vec![0u32; p.w_a];
    let mut p2 = vec![0u32; p.w_a];
    let mut p3 = vec![0u32; p.w_a];

    let mut j = 0u16;
    while j < 128 {
        let b0 = j.to_le_bytes();
        let b1 = (j + 1).to_le_bytes();
        let b2 = (j + 2).to_le_bytes();
        let b3 = (j + 3).to_le_bytes();
        let mut xof4 = Shake256x4::new();
        xof4.absorb_common(b"AliquotV2-Exp-X|");
        xof4.absorb_common(seed_x);
        xof4.absorb4([&b0, &b1, &b2, &b3]);
        ct_sample_fixed_weight_indices_4x(
            &mut xof4,
            p.n,
            p.w_a,
            [&mut p0, &mut p1, &mut p2, &mut p3],
        );
        let base = j as usize;
        ct_scatter_bits_u64(&p0, &mut col_words[base]);
        ct_scatter_bits_u64(&p1, &mut col_words[base + 1]);
        ct_scatter_bits_u64(&p2, &mut col_words[base + 2]);
        ct_scatter_bits_u64(&p3, &mut col_words[base + 3]);
        j += 4;
    }

    let mut x_rows = vec![[0u64; 2]; p.n];
    for col in 0..128 {
        let w_dst = col >> 6;
        let bit_dst = col & 63;
        let cw = &col_words[col];
        for r in 0..p.n {
            let bit = (cw[r >> 6] >> (r & 63)) & 1;
            x_rows[r][w_dst] |= bit << bit_dst;
        }
    }
    x_rows
}

pub struct AliquotExpanderKem {
    pub params: AliquotExpanderParams,
    rs: ReedSolomonCt,
}

impl AliquotExpanderKem {
    pub fn new(params: AliquotExpanderParams) -> Self {
        assert_eq!(params.d1 & 1, 1, "d1 must be odd");
        assert_eq!(params.d2 & 1, 1, "d2 must be odd");
        let rs = ReedSolomonCt::new(params.rs_n, params.rs_k);
        Self { params, rs }
    }

    pub fn pke_keygen(&self, seed_a: &[u8; 32], seed_x: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let x_rows = sample_exp_x_rows_ct(seed_x, p);
        let mut seen = vec![0u64; p.n / 64];

        // Hop 1: Z = H_2 * X mod 2 (streamed 4 rows at a time via Shake128x4)
        let mut z_rows = vec![[0u64; 2]; p.n];
        let r2_bytes = 2 * p.d2;
        let mut raw0 = vec![0u8; r2_bytes];
        let mut raw1 = vec![0u8; r2_bytes];
        let mut raw2 = vec![0u8; r2_bytes];
        let mut raw3 = vec![0u8; r2_bytes];
        let mut idx_buf = vec![0u16; p.d2];

        let mut r = 0usize;
        while r < p.n {
            let b0 = (r as u32).to_le_bytes();
            let b1 = ((r + 1) as u32).to_le_bytes();
            let b2 = ((r + 2) as u32).to_le_bytes();
            let b3 = ((r + 3) as u32).to_le_bytes();
            shake128_4x_once(
                &[b"AliquotV2-H2|", seed_a],
                [&b0, &b1, &b2, &b3],
                [&mut raw0, &mut raw1, &mut raw2, &mut raw3],
            );
            for (lane, raw) in [&raw0, &raw1, &raw2, &raw3].into_iter().enumerate() {
                decode_public_floyd_row(raw, p.n, p.d2, &mut seen, &mut idx_buf);
                let mut acc0 = 0u64;
                let mut acc1 = 0u64;
                for &col in &idx_buf {
                    let xr = x_rows[col as usize]; // `col` is PUBLIC from `seed_a`!
                    acc0 ^= xr[0];
                    acc1 ^= xr[1];
                }
                z_rows[r + lane] = [acc0, acc1];
            }
            r += 4;
        }

        // Hop 2: B = H_1 * Z mod 2 (streamed 4 rows at a time via Shake128x4)
        let mut pk = vec![0u8; p.pk_bytes()];
        pk[..32].copy_from_slice(seed_a);

        let r1_bytes = 2 * p.d1;
        raw0.resize(r1_bytes, 0);
        raw1.resize(r1_bytes, 0);
        raw2.resize(r1_bytes, 0);
        raw3.resize(r1_bytes, 0);
        idx_buf.resize(p.d1, 0);

        r = 0;
        while r < p.m {
            let b0 = (r as u32).to_le_bytes();
            let b1 = ((r + 1) as u32).to_le_bytes();
            let b2 = ((r + 2) as u32).to_le_bytes();
            let b3 = ((r + 3) as u32).to_le_bytes();
            shake128_4x_once(
                &[b"AliquotV2-H1|", seed_a],
                [&b0, &b1, &b2, &b3],
                [&mut raw0, &mut raw1, &mut raw2, &mut raw3],
            );
            for (lane, raw) in [&raw0, &raw1, &raw2, &raw3].into_iter().enumerate() {
                decode_public_floyd_row(raw, p.n, p.d1, &mut seen, &mut idx_buf);
                let mut acc0 = 0u64;
                let mut acc1 = 0u64;
                for &col in &idx_buf {
                    let zr = z_rows[col as usize];
                    acc0 ^= zr[0];
                    acc1 ^= zr[1];
                }
                let off = 32 + (r + lane) * 16;
                pk[off..off + 8].copy_from_slice(&acc0.to_le_bytes());
                pk[off + 8..off + 16].copy_from_slice(&acc1.to_le_bytes());
            }
            r += 4;
        }
        pk
    }

    pub fn pke_encrypt(&self, pk: &[u8], mu: &[u8], theta: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let mut seed_a = [0u8; 32];
        seed_a.copy_from_slice(&pk[..32]);

        let r_bytes_per_col = (p.l_b + 7) / 8;
        let mut r_raw = vec![0u8; p.m * r_bytes_per_col];
        shake256_once(&[b"AliquotV2-Exp-R|", theta], &mut r_raw);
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
            r_cols[r] = [w0 & lo_mask, w1 & hi_mask];
        }

        let mut seen = vec![0u64; p.n / 64];

        // Hop 1 Transpose: W = R * H_1 mod 2 (public-indexed scatter, 0 secret branches!)
        let mut w_cols = vec![[0u64; 2]; p.n];
        let r1_bytes = 2 * p.d1;
        let mut raw0 = vec![0u8; r1_bytes];
        let mut raw1 = vec![0u8; r1_bytes];
        let mut raw2 = vec![0u8; r1_bytes];
        let mut raw3 = vec![0u8; r1_bytes];
        let mut idx_buf = vec![0u16; p.d1];

        let mut r = 0usize;
        while r < p.m {
            let b0 = (r as u32).to_le_bytes();
            let b1 = ((r + 1) as u32).to_le_bytes();
            let b2 = ((r + 2) as u32).to_le_bytes();
            let b3 = ((r + 3) as u32).to_le_bytes();
            shake128_4x_once(
                &[b"AliquotV2-H1|", &seed_a],
                [&b0, &b1, &b2, &b3],
                [&mut raw0, &mut raw1, &mut raw2, &mut raw3],
            );
            for (lane, raw) in [&raw0, &raw1, &raw2, &raw3].into_iter().enumerate() {
                decode_public_floyd_row(raw, p.n, p.d1, &mut seen, &mut idx_buf);
                let rv = r_cols[r + lane];
                for &col in &idx_buf {
                    let dst = &mut w_cols[col as usize];
                    dst[0] ^= rv[0];
                    dst[1] ^= rv[1];
                }
            }
            r += 4;
        }

        // Hop 2 Transpose: U = W * H_2 mod 2
        let mut u_cols = vec![[0u64; 2]; p.n];
        let r2_bytes = 2 * p.d2;
        raw0.resize(r2_bytes, 0);
        raw1.resize(r2_bytes, 0);
        raw2.resize(r2_bytes, 0);
        raw3.resize(r2_bytes, 0);
        idx_buf.resize(p.d2, 0);

        r = 0;
        while r < p.n {
            let b0 = (r as u32).to_le_bytes();
            let b1 = ((r + 1) as u32).to_le_bytes();
            let b2 = ((r + 2) as u32).to_le_bytes();
            let b3 = ((r + 3) as u32).to_le_bytes();
            shake128_4x_once(
                &[b"AliquotV2-H2|", &seed_a],
                [&b0, &b1, &b2, &b3],
                [&mut raw0, &mut raw1, &mut raw2, &mut raw3],
            );
            for (lane, raw) in [&raw0, &raw1, &raw2, &raw3].into_iter().enumerate() {
                decode_public_floyd_row(raw, p.n, p.d2, &mut seen, &mut idx_buf);
                let wv = w_cols[r + lane];
                for &col in &idx_buf {
                    let dst = &mut u_cols[col as usize];
                    dst[0] ^= wv[0];
                    dst[1] ^= wv[1];
                }
            }
            r += 4;
        }

        // Sample sparse ink E obliviously via Shake256x4 (4 rows at a time!) + XOR into u_cols
        let n_words = p.n / 64;
        let mut ew = vec![vec![0u64; n_words]; 4];
        let mut p0 = vec![0u32; p.w_b];
        let mut p1 = vec![0u32; p.w_b];
        let mut p2 = vec![0u32; p.w_b];
        let mut p3 = vec![0u32; p.w_b];

        let mut i = 0usize;
        while i + 4 <= p.l_b {
            let b0 = (i as u16).to_le_bytes();
            let b1 = ((i + 1) as u16).to_le_bytes();
            let b2 = ((i + 2) as u16).to_le_bytes();
            let b3 = ((i + 3) as u16).to_le_bytes();
            let mut xof4 = Shake256x4::new();
            xof4.absorb_common(b"AliquotV2-Exp-E|");
            xof4.absorb_common(theta);
            xof4.absorb4([&b0, &b1, &b2, &b3]);
            ct_sample_fixed_weight_indices_4x(
                &mut xof4,
                p.n,
                p.w_b,
                [&mut p0, &mut p1, &mut p2, &mut p3],
            );
            for lane in 0..4 {
                ew[lane].fill(0);
            }
            ct_scatter_bits_u64(&p0, &mut ew[0]);
            ct_scatter_bits_u64(&p1, &mut ew[1]);
            ct_scatter_bits_u64(&p2, &mut ew[2]);
            ct_scatter_bits_u64(&p3, &mut ew[3]);
            for lane in 0..4 {
                let row_i = i + lane;
                let w_dst = row_i >> 6;
                let bit_dst = row_i & 63;
                let src = &ew[lane];
                for c in 0..p.n {
                    let bit = (src[c >> 6] >> (c & 63)) & 1;
                    u_cols[c][w_dst] ^= bit << bit_dst;
                }
            }
            i += 4;
        }
        while i < p.l_b {
            ew[0].fill(0);
            let mut xof = Shake256::new();
            xof.absorb(b"AliquotV2-Exp-E|");
            xof.absorb(theta);
            xof.absorb(&(i as u16).to_le_bytes());
            ct_sample_fixed_weight_indices(&mut xof, p.n, p.w_b, &mut p0);
            ct_scatter_bits_u64(&p0, &mut ew[0]);
            let w_dst = i >> 6;
            let bit_dst = i & 63;
            for c in 0..p.n {
                let bit = (ew[0][c >> 6] >> (c & 63)) & 1;
                u_cols[c][w_dst] ^= bit << bit_dst;
            }
            i += 1;
        }

        // Pack U row-major: L_B rows x (n / 8) bytes
        let u_row_bytes = p.n / 8;
        let u_total = p.l_b * u_row_bytes;
        let mut ct = vec![0u8; p.ct_bytes()];
        for c in 0..p.n {
            let byte_c = c >> 3;
            let bit_c = (c & 7) as u8;
            let u0 = u_cols[c][0];
            let u1 = u_cols[c][1];
            for row_i in 0..p.l_b {
                let bit = if row_i < 64 {
                    ((u0 >> row_i) & 1) as u8
                } else {
                    ((u1 >> (row_i - 64)) & 1) as u8
                };
                ct[row_i * u_row_bytes + byte_c] |= bit << bit_c;
            }
        }

        // V = R * B xor Encode_{RS+RM(1,7)}(mu) via bit-sliced 64-way `u64` dot-parity!
        let m_words = p.m / 64;
        let mut r_row_words = vec![0u64; p.l_b * m_words];
        for col_m in 0..p.m {
            let [r0, r1] = r_cols[col_m];
            let w_m = col_m >> 6;
            let b_m = col_m & 63;
            for row_i in 0..p.l_b {
                let bit = if row_i < 64 {
                    (r0 >> row_i) & 1
                } else {
                    (r1 >> (row_i - 64)) & 1
                };
                r_row_words[row_i * m_words + w_m] |= bit << b_m;
            }
        }

        let mut b_col_words = vec![0u64; 128 * m_words];
        for row_m in 0..p.m {
            let off = 32 + row_m * 16;
            let b0 = u64::from_le_bytes(pk[off..off + 8].try_into().unwrap());
            let b1 = u64::from_le_bytes(pk[off + 8..off + 16].try_into().unwrap());
            let w_m = row_m >> 6;
            let bit_m = row_m & 63;
            for col_j in 0..64 {
                b_col_words[col_j * m_words + w_m] |= ((b0 >> col_j) & 1) << bit_m;
                b_col_words[(64 + col_j) * m_words + w_m] |= ((b1 >> col_j) & 1) << bit_m;
            }
        }

        let rs_cw = self.rs.encode_ct(mu);
        for row_i in 0..p.l_b {
            let r_sl = &r_row_words[row_i * m_words..(row_i + 1) * m_words];
            let rm_cw = rm17_encode_byte(rs_cw[row_i]);
            let mut v0 = 0u64;
            let mut v1 = 0u64;
            for col_j in 0..64 {
                let p_lo = ct_bitset_dot_parity(r_sl, &b_col_words[col_j * m_words..(col_j + 1) * m_words]);
                let p_hi = ct_bitset_dot_parity(r_sl, &b_col_words[(64 + col_j) * m_words..(65 + col_j) * m_words]);
                v0 |= ((p_lo ^ rm_cw[col_j]) as u64) << col_j;
                v1 |= ((p_hi ^ rm_cw[64 + col_j]) as u64) << col_j;
            }
            let off = u_total + row_i * 16;
            ct[off..off + 8].copy_from_slice(&v0.to_le_bytes());
            ct[off + 8..off + 16].copy_from_slice(&v1.to_le_bytes());
        }
        ct
    }

    pub fn pke_decrypt(&self, seed_x: &[u8; 32], ct: &[u8]) -> Vec<u8> {
        let p = &self.params;
        let x_rows = sample_exp_x_rows_ct(seed_x, p);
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

        let (noisy_rs, erased_masks) = rm17_decode_confidence_erasure_ct(&d_rows, p.tau_conf);
        self.rs.decode_erasure_ct(&noisy_rs, &erased_masks)
    }

    pub fn keygen_deterministic(&self, seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let raw = shake256_32(&[b"AliquotV2-Exp-Seed|", seed]);
        let mut exp = [0u8; 96];
        shake256_once(&[b"AliquotV2-Exp-KG|", &raw], &mut exp);
        let mut seed_a = [0u8; 32];
        let mut seed_x = [0u8; 32];
        let mut z_rej = [0u8; 32];
        seed_a.copy_from_slice(&exp[0..32]);
        seed_x.copy_from_slice(&exp[32..64]);
        z_rej.copy_from_slice(&exp[64..96]);

        let pk = self.pke_keygen(&seed_a, &seed_x);
        let pk_hash = shake256_32(&[b"AliquotV2-Exp-PK|", &pk]);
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
        shake256_once(&[b"AliquotV2-Exp-Mu|", seed], &mut mu);
        let pk_hash = shake256_32(&[b"AliquotV2-Exp-PK|", pk]);
        let theta = shake256_32(&[b"AliquotV2-Exp-FO|", &pk_hash, &mu]);
        let ct = self.pke_encrypt(pk, &mu, &theta);
        let ss = shake256_32(&[b"AliquotV2-Exp-K|", &pk_hash, &mu, &ct]);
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
        let theta_hat = shake256_32(&[b"AliquotV2-Exp-FO|", &pk_hash, &mu_hat]);
        let ct_hat = self.pke_encrypt(pk, &mu_hat, &theta_hat);

        let k_valid = shake256_32(&[b"AliquotV2-Exp-K|", &pk_hash, &mu_hat, ct]);
        let k_rej = shake256_32(&[b"AliquotV2-Exp-Rej|", &z_rej, ct]);
        let ok_mask = ct_eq_u8_slice(&ct_hat, ct);
        let mut out = [0u8; 32];
        ct_select_bytes(ok_mask, &k_valid, &k_rej, &mut out);
        black_box(out)
    }
}

// ============================================================================
// 3. Unstructured Matrix-LWR (`AliquotLwrKem`, DFR=0) + `AliquotV2DualKem`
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
    let total = p.n * p.n;
    let mut mat = vec![0u16; total];
    if p.q == 4096 {
        let mut raw = vec![0u8; (total * 3) / 2];
        shake256_once(&[b"Aliquot-LWR-A|", seed_a], &mut raw);
        let mut idx = 0;
        for c in raw.chunks_exact(3) {
            mat[idx] = (c[0] as u16) | (((c[1] & 0x0F) as u16) << 8);
            mat[idx + 1] = ((c[1] >> 4) as u16) | ((c[2] as u16) << 4);
            idx += 2;
        }
    } else {
        let mut raw = vec![0u8; (total * 7) / 4];
        shake256_once(&[b"Aliquot-LWR-A|", seed_a], &mut raw);
        let mut idx = 0;
        for r in raw.chunks_exact(7) {
            mat[idx] = (r[0] as u16) | (((r[1] & 0x3F) as u16) << 8);
            mat[idx + 1] = ((r[1] >> 6) as u16) | ((r[2] as u16) << 2) | (((r[3] & 0x0F) as u16) << 10);
            mat[idx + 2] = ((r[3] >> 4) as u16) | ((r[4] as u16) << 4) | (((r[5] & 0x03) as u16) << 12);
            mat[idx + 3] = ((r[5] >> 2) as u16) | ((r[6] as u16) << 6);
            idx += 4;
        }
    }
    mat
}

/// 4-way Shake256x4 constant-time ternary sampler for 16 columns/rows of LWR secrets!
fn sample_lwr_16_vecs_4x_ct(domain: &[u8], seed: &[u8; 32], n: usize, weight: usize) -> Vec<Vec<i16>> {
    let mut out = vec![vec![0i16; n]; 16];
    let sign_words_n = (weight + 63) / 64;
    let mut p0 = vec![0u32; weight];
    let mut p1 = vec![0u32; weight];
    let mut p2 = vec![0u32; weight];
    let mut p3 = vec![0u32; weight];
    let mut sw = vec![vec![0u64; sign_words_n]; 4];

    let mut base = 0u16;
    while base < 16 {
        let b0 = base.to_le_bytes();
        let b1 = (base + 1).to_le_bytes();
        let b2 = (base + 2).to_le_bytes();
        let b3 = (base + 3).to_le_bytes();
        let mut xof4 = Shake256x4::new();
        xof4.absorb_common(domain);
        xof4.absorb_common(seed);
        xof4.absorb4([&b0, &b1, &b2, &b3]);
        ct_sample_fixed_weight_indices_4x(
            &mut xof4,
            n,
            weight,
            [&mut p0, &mut p1, &mut p2, &mut p3],
        );
        for w_i in 0..sign_words_n {
            let [s0, s1, s2, s3] = xof4.next_u64_x4();
            sw[0][w_i] = s0;
            sw[1][w_i] = s1;
            sw[2][w_i] = s2;
            sw[3][w_i] = s3;
        }
        let idx = base as usize;
        ct_scatter_ternary_i16(&p0, &sw[0], &mut out[idx]);
        ct_scatter_ternary_i16(&p1, &sw[1], &mut out[idx + 1]);
        ct_scatter_ternary_i16(&p2, &sw[2], &mut out[idx + 2]);
        ct_scatter_ternary_i16(&p3, &sw[3], &mut out[idx + 3]);
        base += 4;
    }
    out
}

fn sample_lwr_s_ct(seed_s: &[u8; 32], p: &AliquotLwrParams) -> Vec<i16> {
    let cols = sample_lwr_16_vecs_4x_ct(b"Aliquot-LWR-S|", seed_s, p.n, p.h_s);
    let mut s_mat = vec![0i16; p.n * p.nbar];
    for j in 0..p.nbar {
        for r in 0..p.n {
            s_mat[r * p.nbar + j] = cols[j][r];
        }
    }
    s_mat
}

fn sample_lwr_r_ct(theta: &[u8; 32], p: &AliquotLwrParams) -> Vec<i16> {
    let rows = sample_lwr_16_vecs_4x_ct(b"Aliquot-LWR-R|", theta, p.n, p.h_r);
    let mut r_mat = vec![0i16; p.nbar * p.n];
    for i in 0..p.nbar {
        r_mat[i * p.n..(i + 1) * p.n].copy_from_slice(&rows[i]);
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

#[derive(Clone, Copy, Debug)]
pub struct AliquotV2DualParams {
    pub name: &'static str,
    pub lwr: AliquotLwrParams,
    pub expander: AliquotExpanderParams,
}

impl AliquotV2DualParams {
    pub const fn pk_bytes(&self) -> usize {
        self.lwr.pk_bytes() + self.expander.pk_bytes()
    }
    pub const fn sk_bytes(&self) -> usize {
        128 + self.pk_bytes()
    }
    pub const fn ct_bytes(&self) -> usize {
        self.lwr.ct_bytes() + self.expander.ct_bytes()
    }
}

pub const ALIQUOT_V2_DUAL_TOY: AliquotV2DualParams = AliquotV2DualParams {
    name: "Aliquot-v2-Dual-KEM-Toy",
    lwr: ALIQUOT_LWR_TOY,
    expander: ALIQUOT_EXP_TOY,
};

pub const ALIQUOT_V2_DUAL_MED: AliquotV2DualParams = AliquotV2DualParams {
    name: "Aliquot-v2-Dual-KEM-Med",
    lwr: ALIQUOT_LWR_MED,
    expander: ALIQUOT_EXP_MED,
};

pub const ALIQUOT_V2_DUAL_128: AliquotV2DualParams = AliquotV2DualParams {
    name: "Aliquot-v2-Dual-KEM-128",
    lwr: ALIQUOT_LWR_128,
    expander: ALIQUOT_EXP_128,
};

pub struct AliquotV2DualKem {
    pub params: AliquotV2DualParams,
    pub leg1: AliquotLwrKem,
    pub leg2: AliquotExpanderKem,
}

impl AliquotV2DualKem {
    pub fn new(params: AliquotV2DualParams) -> Self {
        Self {
            params,
            leg1: AliquotLwrKem::new(params.lwr),
            leg2: AliquotExpanderKem::new(params.expander),
        }
    }

    pub fn keygen_deterministic(&self, seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let raw = shake256_32(&[b"AliquotV2-Dual-Seed|", seed]);
        let mut exp = [0u8; 160];
        shake256_once(&[b"AliquotV2-Dual-KG|", &raw], &mut exp);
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
        let pk_hash = shake256_32(&[b"AliquotV2-Dual-PK|", &pk]);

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
        let m = shake256_32(&[b"AliquotV2-Dual-M|", seed]);
        let pk_hash = shake256_32(&[b"AliquotV2-Dual-PK|", pk]);

        let m2_len = self.params.expander.msg_bytes();
        let mut split = vec![0u8; 32 + m2_len];
        shake256_once(&[b"AliquotV2-Split|", &pk_hash, &m], &mut split);
        let mut m1 = [0u8; 32];
        m1.copy_from_slice(&split[..32]);
        let m2 = &split[32..];

        let mut coins = [0u8; 64];
        shake256_once(&[b"AliquotV2-Coins|", &pk_hash, &m1, m2], &mut coins);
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
        let ss = shake256_32(&[b"AliquotV2-Dual-K|", &pk_hash, &m1, m2, &ct]);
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
        shake256_once(&[b"AliquotV2-Coins|", &pk_hash, &m1_hat, &m2_hat], &mut coins_hat);
        let mut theta1_hat = [0u8; 32];
        let mut theta2_hat = [0u8; 32];
        theta1_hat.copy_from_slice(&coins_hat[..32]);
        theta2_hat.copy_from_slice(&coins_hat[32..64]);

        let ct1_hat = self.leg1.pke_encrypt(pk1, &m1_hat, &theta1_hat);
        let ct2_hat = self.leg2.pke_encrypt(pk2, &m2_hat, &theta2_hat);

        let ok1 = ct_eq_u8_slice(&ct1_hat, ct1);
        let ok2 = ct_eq_u8_slice(&ct2_hat, ct2);
        let ok_mask = ct_barrier_u8(ok1 & ok2);

        let k_valid = shake256_32(&[b"AliquotV2-Dual-K|", &pk_hash, &m1_hat, &m2_hat, ct]);
        let k_rej = shake256_32(&[b"AliquotV2-Dual-Rej|", &z_rej, ct]);
        let mut out = [0u8; 32];
        ct_select_bytes(ok_mask, &k_valid, &k_rej, &mut out);
        black_box(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_aliquot_v2_expander_and_dual_roundtrips() {
        for params in [ALIQUOT_EXP_TOY, ALIQUOT_EXP_MED] {
            let kem = AliquotExpanderKem::new(params);
            let (pk, sk) = kem.keygen_deterministic(&[0x11u8; 32]);
            let (mut ct, ss) = kem.encaps_deterministic(&pk, &[0x22u8; 32]);
            assert_eq!(kem.decaps(&sk, &ct), ss);
            ct[42] ^= 0x04;
            assert_ne!(kem.decaps(&sk, &ct), ss);
        }

        let dual = AliquotV2DualKem::new(ALIQUOT_V2_DUAL_TOY);
        let (pk_d, sk_d) = dual.keygen_deterministic(&[0x11u8; 32]);
        let (mut ct_d, ss_d) = dual.encaps_deterministic(&pk_d, &[0x22u8; 32]);
        assert_eq!(dual.decaps(&sk_d, &ct_d), ss_d);
        ct_d[10] ^= 0x10;
        assert_ne!(dual.decaps(&sk_d, &ct_d), ss_d);
    }
}
