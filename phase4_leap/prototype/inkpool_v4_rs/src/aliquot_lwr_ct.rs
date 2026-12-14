//! Constant-Time Unstructured Matrix-LWR KEM (`Aliquot-LWR`, Exact `DFR = 0`, 0 Cyclic Rings)
//! serving as Leg 1 of `Aliquot-v4-Dual-ZeroDFR-KEM`.
//!
//! 100% bit-exact parity with Phase 1 `prototype/python/aliquot_kem.py::AliquotLWRKEM` and
//! `inkpool_rs::aliquot_kem::AliquotLwrKem`, with cache-friendly unrolled matrix-vector loops.

use std::hint::black_box;

use crate::ct::{
    ct_eq_u8_slice, ct_ge_u32, ct_sample_fixed_weight_indices, ct_scatter_ternary_i16,
    ct_select_bytes,
};
use crate::shake256::{shake256_32, shake256_once, Shake256};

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
        if self.p == 512 {
            9
        } else {
            10
        }
    }
    pub const fn bits_pv(&self) -> usize {
        if self.p_v == 16 {
            4
        } else {
            5
        }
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
    let mut a = vec![0u16; total];
    if p.q == 4096 {
        let mut raw = vec![0u8; (total * 3) / 2];
        shake256_once(&[b"Aliquot-LWR-A|", seed_a], &mut raw);
        for (i, c) in raw.chunks_exact(3).enumerate() {
            a[2 * i] = (c[0] as u16) | (((c[1] & 0x0F) as u16) << 8);
            a[2 * i + 1] = ((c[1] >> 4) as u16) | ((c[2] as u16) << 4);
        }
    } else {
        let mut raw = vec![0u8; (total * 7) / 4];
        shake256_once(&[b"Aliquot-LWR-A|", seed_a], &mut raw);
        for (i, r) in raw.chunks_exact(7).enumerate() {
            let base = 4 * i;
            a[base] = (r[0] as u16) | (((r[1] & 0x3F) as u16) << 8);
            a[base + 1] = ((r[1] >> 6) as u16)
                | ((r[2] as u16) << 2)
                | (((r[3] & 0x0F) as u16) << 10);
            a[base + 2] = ((r[3] >> 4) as u16)
                | ((r[4] as u16) << 4)
                | (((r[5] & 0x03) as u16) << 12);
            a[base + 3] = ((r[5] >> 2) as u16) | ((r[6] as u16) << 6);
        }
    }
    a
}

fn sample_lwr_s_ct(seed_s: &[u8; 32], p: &AliquotLwrParams) -> Vec<i16> {
    let mut s_mat = vec![0i16; p.n * p.nbar];
    let sign_words_n = p.h_s.div_ceil(64);
    let mut indices = vec![0u32; p.h_s];
    let mut sign_words = vec![0u64; sign_words_n];
    let mut col = vec![0i16; p.n];

    for j in 0..p.nbar {
        let mut xof = Shake256::new();
        xof.absorb(b"Aliquot-LWR-S|");
        xof.absorb(seed_s);
        xof.absorb(&(j as u16).to_le_bytes());
        ct_sample_fixed_weight_indices(&mut xof, p.n, p.h_s, &mut indices);
        for sw in &mut sign_words {
            *sw = xof.next_u64();
        }
        col.fill(0);
        ct_scatter_ternary_i16(&indices, &sign_words, &mut col);
        for k in 0..p.n {
            s_mat[k * p.nbar + j] = col[k];
        }
    }
    s_mat
}

fn sample_lwr_r_ct(theta: &[u8; 32], p: &AliquotLwrParams) -> Vec<i16> {
    let mut r_mat = vec![0i16; p.nbar * p.n];
    let sign_words_n = p.h_r.div_ceil(64);
    let mut indices = vec![0u32; p.h_r];
    let mut sign_words = vec![0u64; sign_words_n];

    for i in 0..p.nbar {
        let mut xof = Shake256::new();
        xof.absorb(b"Aliquot-LWR-R|");
        xof.absorb(theta);
        xof.absorb(&(i as u16).to_le_bytes());
        ct_sample_fixed_weight_indices(&mut xof, p.n, p.h_r, &mut indices);
        for sw in &mut sign_words {
            *sw = xof.next_u64();
        }
        let row = &mut r_mat[i * p.n..(i + 1) * p.n];
        ct_scatter_ternary_i16(&indices, &sign_words, row);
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

pub struct AliquotLwrKemCt {
    pub params: AliquotLwrParams,
}

impl AliquotLwrKemCt {
    pub const fn new(params: AliquotLwrParams) -> Self {
        Self { params }
    }

    pub fn pke_keygen_ct(&self, seed_a: &[u8; 32], seed_s: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        debug_assert!(p.q.is_power_of_two() && p.p.is_power_of_two() && p.q >= p.p);
        let mat_a = expand_lwr_matrix_a(seed_a, p);
        let s_mat = sample_lwr_s_ct(seed_s, p);
        let q_mask = (p.q - 1) as u32;
        let p_mask = p.p - 1;
        let shift_qp_bits = p.q.trailing_zeros() - p.p.trailing_zeros();
        let half_qp = 1u32 << (shift_qp_bits - 1);

        let mut b_mat = vec![0u16; p.n * p.nbar];
        for i in 0..p.n {
            let a_row = &mat_a[i * p.n..(i + 1) * p.n];
            let mut acc = [0i32; 16];
            for k in 0..p.n {
                let aik = a_row[k] as i32;
                let s_row = &s_mat[k * p.nbar..(k + 1) * p.nbar];
                for j in 0..16 {
                    acc[j] = acc[j].wrapping_add(aik * (s_row[j] as i32));
                }
            }
            for j in 0..16 {
                let mod_q = (acc[j] as u32) & q_mask;
                b_mat[i * p.nbar + j] = (((mod_q.wrapping_add(half_qp)) >> shift_qp_bits) as u16) & p_mask;
            }
        }
        let mut pk = vec![0u8; p.pk_bytes()];
        pk[..32].copy_from_slice(seed_a);
        pack_p_vals(&b_mat, p.p, &mut pk[32..]);
        pk
    }

    pub fn pke_encrypt_ct(&self, pk: &[u8], m32: &[u8; 32], theta: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        debug_assert!(
            p.q.is_power_of_two() && p.p.is_power_of_two() && p.p_v.is_power_of_two()
                && p.q > p.p && p.p > p.p_v
        );
        let mut seed_a = [0u8; 32];
        seed_a.copy_from_slice(&pk[..32]);
        let b_mat = unpack_p_vals(&pk[32..], p.p, p.n * p.nbar);
        let mat_a = expand_lwr_matrix_a(&seed_a, p);
        let r_mat = sample_lwr_r_ct(theta, p);

        let q_mask = (p.q - 1) as u32;
        let p_mask = p.p - 1;
        let pv_mask = p.p_v - 1;
        let shift_qp_bits = p.q.trailing_zeros() - p.p.trailing_zeros();
        let half_qp = 1u32 << (shift_qp_bits - 1);
        let shift_ppv_bits = p.p.trailing_zeros() - p.p_v.trailing_zeros();
        let half_ppv = 1u16 << (shift_ppv_bits - 1);
        let half_p = p.p >> 1;

        // Cache-friendly R * A: process 4 rows of R per k-row of A to stream A from RAM only 4x instead of 16x!
        let mut u_mat = vec![0u16; p.nbar * p.n];
        let mut acc4 = vec![0i32; 4 * p.n];
        for i_grp in 0..(p.nbar / 4) {
            let i0 = 4 * i_grp;
            acc4.fill(0);
            for k in 0..p.n {
                let r0 = r_mat[i0 * p.n + k] as i32;
                let r1 = r_mat[(i0 + 1) * p.n + k] as i32;
                let r2 = r_mat[(i0 + 2) * p.n + k] as i32;
                let r3 = r_mat[(i0 + 3) * p.n + k] as i32;
                let a_row = &mat_a[k * p.n..(k + 1) * p.n];
                let (c0, rest) = acc4.split_at_mut(p.n);
                let (c1, rest) = rest.split_at_mut(p.n);
                let (c2, c3) = rest.split_at_mut(p.n);
                for j in 0..p.n {
                    let av = a_row[j] as i32;
                    c0[j] = c0[j].wrapping_add(r0 * av);
                    c1[j] = c1[j].wrapping_add(r1 * av);
                    c2[j] = c2[j].wrapping_add(r2 * av);
                    c3[j] = c3[j].wrapping_add(r3 * av);
                }
            }
            for off in 0..4 {
                let src = &acc4[off * p.n..(off + 1) * p.n];
                let dst = &mut u_mat[(i0 + off) * p.n..(i0 + off + 1) * p.n];
                for j in 0..p.n {
                    let mod_q = (src[j] as u32) & q_mask;
                    dst[j] = (((mod_q.wrapping_add(half_qp)) >> shift_qp_bits) as u16) & p_mask;
                }
            }
        }

        let mut v_mat = vec![0u16; p.nbar * p.nbar];
        for i in 0..p.nbar {
            let r_row = &r_mat[i * p.n..(i + 1) * p.n];
            let mut acc = [0i32; 16];
            for k in 0..p.n {
                let rik = r_row[k] as i32;
                let b_row = &b_mat[k * p.nbar..(k + 1) * p.nbar];
                for j in 0..16 {
                    acc[j] = acc[j].wrapping_add(rik * (b_row[j] as i32));
                }
            }
            for (j, &acc_j) in acc.iter().enumerate() {
                let bit_idx = i * p.nbar + j;
                let m_bit = ((m32[bit_idx >> 3] >> (bit_idx & 7)) & 1) as u16;
                let rb_mod_p = (acc_j as u16) & p_mask;
                let w_enc = rb_mod_p.wrapping_add(m_bit.wrapping_mul(half_p)) & p_mask;
                v_mat[bit_idx] = (w_enc.wrapping_add(half_ppv) >> shift_ppv_bits) & pv_mask;
            }
        }

        let u_len = (p.nbar * p.n * p.bits_p()) / 8;
        let mut ct = vec![0u8; p.ct_bytes()];
        pack_p_vals(&u_mat, p.p, &mut ct[..u_len]);
        pack_pv_vals(&v_mat, p.p_v, &mut ct[u_len..]);
        ct
    }

    pub fn pke_decrypt_ct(&self, seed_s: &[u8; 32], ct: &[u8]) -> [u8; 32] {
        let p = &self.params;
        debug_assert!(p.p.is_power_of_two() && p.p_v.is_power_of_two() && p.p >= p.p_v);
        let u_len = (p.nbar * p.n * p.bits_p()) / 8;
        let u_mat = unpack_p_vals(&ct[..u_len], p.p, p.nbar * p.n);
        let v_mat = unpack_pv_vals(&ct[u_len..], p.p_v, p.nbar * p.nbar);
        let s_mat = sample_lwr_s_ct(seed_s, p);

        let p_mask = p.p - 1;
        let scale_bits = p.p.trailing_zeros() - p.p_v.trailing_zeros();
        let half_p = (p.p >> 1) as i32;
        let qtr_p = (p.p >> 2) as u32;
        let mut m_hat = [0u8; 32];

        for i in 0..p.nbar {
            let u_row = &u_mat[i * p.n..(i + 1) * p.n];
            let mut acc = [0i32; 16];
            for k in 0..p.n {
                let uik = u_row[k] as i32;
                let s_row = &s_mat[k * p.nbar..(k + 1) * p.nbar];
                for j in 0..16 {
                    acc[j] = acc[j].wrapping_add(uik * (s_row[j] as i32));
                }
            }
            for (j, &acc_j) in acc.iter().enumerate() {
                let idx = i * p.nbar + j;
                let us = (acc_j as u16) & p_mask;
                let v_lift = (v_mat[idx] << scale_bits) & p_mask;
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

    pub fn decaps_ct(&self, sk: &[u8], ct: &[u8]) -> [u8; 32] {
        assert_eq!(sk.len(), self.params.sk_bytes());
        let mut seed_s = [0u8; 32];
        let mut z_rej = [0u8; 32];
        let mut pk_hash = [0u8; 32];
        seed_s.copy_from_slice(&sk[0..32]);
        z_rej.copy_from_slice(&sk[32..64]);
        pk_hash.copy_from_slice(&sk[64..96]);
        let pk = &sk[96..];

        let k_rej = shake256_32(&[b"Aliquot-LWR-Rej|", &z_rej, ct]);
        if ct.len() != self.params.ct_bytes() {
            return black_box(k_rej);
        }

        let mu_hat = self.pke_decrypt_ct(&seed_s, ct);
        let theta_hat = shake256_32(&[b"Aliquot-LWR-FO|", &pk_hash, &mu_hat]);
        let ct_hat = self.pke_encrypt_ct(pk, &mu_hat, &theta_hat);

        let k_valid = shake256_32(&[b"Aliquot-LWR-K|", &pk_hash, &mu_hat, ct]);
        let ok_mask = ct_eq_u8_slice(&ct_hat, ct);
        let mut out = [0u8; 32];
        ct_select_bytes(ok_mask, &k_valid, &k_rej, &mut out);
        black_box(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_aliquot_lwr_ct_roundtrip_and_malformed_ct_no_panic() {
        let kem = AliquotLwrKemCt::new(ALIQUOT_LWR_TOY);
        let seed_a = [0x11u8; 32];
        let seed_s = [0x22u8; 32];
        let z_rej = [0x33u8; 32];
        let pk = kem.pke_keygen_ct(&seed_a, &seed_s);
        let pk_hash = shake256_32(&[b"Aliquot-LWR-PK|", &pk]);
        let mut sk = Vec::with_capacity(kem.params.sk_bytes());
        sk.extend_from_slice(&seed_s);
        sk.extend_from_slice(&z_rej);
        sk.extend_from_slice(&pk_hash);
        sk.extend_from_slice(&pk);

        let mu = [0xA5u8; 32];
        let theta = shake256_32(&[b"Aliquot-LWR-FO|", &pk_hash, &mu]);
        let ct = kem.pke_encrypt_ct(&pk, &mu, &theta);
        let expected_ss = shake256_32(&[b"Aliquot-LWR-K|", &pk_hash, &mu, &ct]);
        assert_eq!(kem.decaps_ct(&sk, &ct), expected_ss);

        // Malformed lengths must implicitly reject without panicking
        let short_rej = kem.decaps_ct(&sk, &ct[..ct.len() - 1]);
        assert_eq!(short_rej, shake256_32(&[b"Aliquot-LWR-Rej|", &z_rej, &ct[..ct.len() - 1]]));
        let empty_rej = kem.decaps_ct(&sk, &[]);
        assert_eq!(empty_rej, shake256_32(&[b"Aliquot-LWR-Rej|", &z_rej, &[]]));
        let mut over = ct.clone();
        over.push(0);
        let over_rej = kem.decaps_ct(&sk, &over);
        assert_eq!(over_rej, shake256_32(&[b"Aliquot-LWR-Rej|", &z_rej, &over]));
    }
}
