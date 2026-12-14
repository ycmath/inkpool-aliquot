//! Phase 5 Axis 5B Leg 1 (`Aliquot-LWR-v5`): Compressed Unstructured Matrix-LWR KEM
//! with Exact `Z_{4q}` Unbiased Midpoint Rounding (`DFR = 0`, 0 Rings, 0 Hardware `div`),
//! 4-Bit Nibble Constellation Packing, and Oblivious Constant-Time Bitonic-Sorted 3-Tier L1-Shell.
//!
//! 100% bit-exact parity with `phase5_horizon/analysis/axis5b_kem_design.py::AliquotLWRv5KEM`.

use crate::ct::{
    ct_eq_u8_slice, ct_select_bytes, ct_sort_key192_oblivious, ct_sort_u64_oblivious, CtSortKey192,
};
use crate::keccak_simd::ShortPrefix4x;
use crate::shake256::{shake256_32, shake256_once};

#[derive(Clone, Copy, Debug)]
pub struct AliquotLwrV5Params {
    pub name: &'static str,
    pub n: usize,
    pub log_q: usize,
    pub log_p: usize,
    pub log_pv: usize,
    pub b_bits: usize,
    pub nbar_a: usize,
    pub nbar_b: usize,
    pub h1: usize,
    pub h2: usize,
    pub h3: usize,
}

impl AliquotLwrV5Params {
    #[inline]
    pub const fn q(&self) -> u32 {
        1u32 << self.log_q
    }
    #[inline]
    pub const fn scale_s(&self) -> u32 {
        1u32 << (self.log_q - self.log_p)
    }
    #[inline]
    pub const fn b_bytes(&self) -> usize {
        (self.n * self.nbar_a * self.log_p).div_ceil(8)
    }
    #[inline]
    pub const fn u_bytes(&self) -> usize {
        (self.nbar_b * self.n * self.log_p).div_ceil(8)
    }
    #[inline]
    pub const fn v_bytes(&self) -> usize {
        (self.nbar_b * self.nbar_a * self.log_pv).div_ceil(8)
    }
    #[inline]
    pub const fn pk_bytes(&self) -> usize {
        32 + self.b_bytes()
    }
    #[inline]
    pub const fn sk_bytes(&self) -> usize {
        96 + self.pk_bytes()
    }
    #[inline]
    pub const fn ct_bytes(&self) -> usize {
        self.u_bytes() + self.v_bytes()
    }
}

pub const ALIQUOT_LWR_V5_TOY: AliquotLwrV5Params = AliquotLwrV5Params {
    name: "Aliquot-LWR-v5-Toy",
    n: 128,
    log_q: 15,
    log_p: 12,
    log_pv: 8,
    b_bits: 4,
    nbar_a: 8,
    nbar_b: 8,
    h1: 70,
    h2: 24,
    h3: 6,
};

pub const ALIQUOT_LWR_V5_BAL_128: AliquotLwrV5Params = AliquotLwrV5Params {
    name: "Aliquot-LWR-v5-Bal-128",
    n: 944,
    log_q: 17,
    log_p: 14,
    log_pv: 8,
    b_bits: 4,
    nbar_a: 8,
    nbar_b: 8,
    h1: 299,
    h2: 87,
    h3: 25,
};

pub const ALIQUOT_LWR_V5_MID_128: AliquotLwrV5Params = AliquotLwrV5Params {
    name: "Aliquot-LWR-v5-Mid-128",
    n: 944,
    log_q: 17,
    log_p: 14,
    log_pv: 8,
    b_bits: 4,
    nbar_a: 6,
    nbar_b: 11,
    h1: 299,
    h2: 87,
    h3: 25,
};

pub const ALIQUOT_LWR_V5_LOWPK_128: AliquotLwrV5Params = AliquotLwrV5Params {
    name: "Aliquot-LWR-v5-LowPK-128",
    n: 944,
    log_q: 17,
    log_p: 14,
    log_pv: 8,
    b_bits: 4,
    nbar_a: 4,
    nbar_b: 16,
    h1: 299,
    h2: 87,
    h3: 25,
};

pub const ALIQUOT_LWR_V5_S4_LOWPK_128: AliquotLwrV5Params = AliquotLwrV5Params {
    name: "Aliquot-LWR-v5-s4-LowPK-128",
    n: 928,
    log_q: 16,
    log_p: 14,
    log_pv: 8,
    b_bits: 4,
    nbar_a: 4,
    nbar_b: 16,
    h1: 316,
    h2: 107,
    h3: 36,
};

pub fn pack_fixed_bits_u32(vals: &[u32], bits: usize, out: &mut [u8]) {
    if bits == 8 {
        for (dst, &v) in out.iter_mut().zip(vals.iter()) {
            *dst = (v & 0xFF) as u8;
        }
        return;
    }
    if bits == 14 && (vals.len() & 3) == 0 {
        for (grp, g) in vals.chunks_exact(4).enumerate() {
            let o = &mut out[7 * grp..7 * grp + 7];
            o[0] = (g[0] & 0xFF) as u8;
            o[1] = (((g[0] >> 8) & 0x3F) | ((g[1] & 0x03) << 6)) as u8;
            o[2] = ((g[1] >> 2) & 0xFF) as u8;
            o[3] = (((g[1] >> 10) & 0x0F) | ((g[2] & 0x0F) << 4)) as u8;
            o[4] = ((g[2] >> 4) & 0xFF) as u8;
            o[5] = (((g[2] >> 12) & 0x03) | ((g[3] & 0x3F) << 2)) as u8;
            o[6] = ((g[3] >> 6) & 0xFF) as u8;
        }
        return;
    }
    if bits == 12 && (vals.len() & 1) == 0 {
        for (grp, g) in vals.chunks_exact(2).enumerate() {
            let o = &mut out[3 * grp..3 * grp + 3];
            o[0] = (g[0] & 0xFF) as u8;
            o[1] = (((g[0] >> 8) & 0x0F) | ((g[1] & 0x0F) << 4)) as u8;
            o[2] = ((g[1] >> 4) & 0xFF) as u8;
        }
        return;
    }
    out.fill(0);
    let mask = (1u64 << bits) - 1;
    let mut bit_pos = 0usize;
    for &v in vals {
        let mut rem = bits;
        let mut cur = (v as u64) & mask;
        while rem > 0 {
            let byte_off = bit_pos >> 3;
            let bit_off = bit_pos & 7;
            let take = rem.min(8 - bit_off);
            let m = ((1u64 << take) - 1) as u8;
            out[byte_off] |= ((cur as u8) & m) << bit_off;
            cur >>= take;
            bit_pos += take;
            rem -= take;
        }
    }
}

pub fn unpack_fixed_bits_u32(buf: &[u8], bits: usize, count: usize) -> Vec<u32> {
    let mut out = vec![0u32; count];
    if bits == 8 {
        for (dst, &b) in out.iter_mut().zip(buf.iter()) {
            *dst = b as u32;
        }
        return out;
    }
    if bits == 14 && (count & 3) == 0 {
        for (grp, r) in buf.chunks_exact(7).enumerate() {
            let q = &mut out[4 * grp..4 * grp + 4];
            q[0] = (r[0] as u32) | (((r[1] & 0x3F) as u32) << 8);
            q[1] = ((r[1] >> 6) as u32) | ((r[2] as u32) << 2) | (((r[3] & 0x0F) as u32) << 10);
            q[2] = ((r[3] >> 4) as u32) | ((r[4] as u32) << 4) | (((r[5] & 0x03) as u32) << 12);
            q[3] = ((r[5] >> 2) as u32) | ((r[6] as u32) << 6);
        }
        return out;
    }
    if bits == 12 && (count & 1) == 0 {
        for (grp, r) in buf.chunks_exact(3).enumerate() {
            let p = &mut out[2 * grp..2 * grp + 2];
            p[0] = (r[0] as u32) | (((r[1] & 0x0F) as u32) << 8);
            p[1] = ((r[1] >> 4) as u32) | ((r[2] as u32) << 4);
        }
        return out;
    }
    let mask = (1u64 << bits) - 1;
    let mut bit_pos = 0usize;
    for dst in &mut out {
        let byte_off = bit_pos >> 3;
        let bit_off = bit_pos & 7;
        let n_rd = ((bit_off + bits + 7) >> 3).min(buf.len() - byte_off);
        let mut tmp = [0u8; 8];
        tmp[..n_rd].copy_from_slice(&buf[byte_off..byte_off + n_rd]);
        let val = (u64::from_le_bytes(tmp) >> bit_off) & mask;
        *dst = val as u32;
        bit_pos += bits;
    }
    out
}

pub fn unpack_fixed_bits_checked(buf: &[u8], bits: usize, count: usize) -> Option<Vec<u32>> {
    let total_bits = count * bits;
    let expected_bytes = total_bits.div_ceil(8);
    if buf.len() != expected_bytes {
        return None;
    }
    let rem = total_bits & 7;
    if rem != 0 && (buf[expected_bytes - 1] & !((1u8 << rem) - 1)) != 0 {
        return None;
    }
    Some(unpack_fixed_bits_u32(buf, bits, count))
}

#[inline(always)]
fn l1_shell_entry_val(raw: &[u8], k: usize, h1: usize, h2: usize, n_nz: usize) -> i16 {
    let mag = if k < h1 {
        1i16
    } else if k < h1 + h2 {
        2i16
    } else if k < n_nz {
        3i16
    } else {
        0i16
    };
    if k < n_nz {
        let sbit = ((raw[k >> 3] >> (k & 7)) & 1) as i16;
        mag * (1 - 2 * sbit)
    } else {
        0i16
    }
}

fn unpack_l1_shell_from_raw(raw: &[u8], n: usize, h1: usize, h2: usize, h3: usize, out: &mut [i16]) {
    let n_nz = h1 + h2 + h3;
    let sign_bytes = n_nz.div_ceil(8);
    let mut packed = vec![0u64; n];
    for (k, pk_slot) in packed.iter_mut().enumerate() {
        let val = l1_shell_entry_val(raw, k, h1, h2, n_nz);
        let r_off = sign_bytes + 8 * k;
        let rk = u64::from_le_bytes(raw[r_off..r_off + 8].try_into().unwrap());
        *pk_slot = (rk & 0xFFFF_FFFF_FFFF_FF00) | ((val + 4) as u64);
    }

    ct_sort_u64_oblivious(&mut packed);

    for (dst, &pk_v) in out.iter_mut().zip(packed.iter()) {
        *dst = ((pk_v & 0xFF) as i16) - 4;
    }
}

/// Constant-time 3-tier fixed-histogram L1-shell sampler using our data-oblivious sorting network!
#[allow(clippy::too_many_arguments)]
pub fn sample_fixed_histogram_l1_shell_ct(
    domain: &[u8],
    seed: &[u8],
    idx_le: &[u8; 2],
    n: usize,
    h1: usize,
    h2: usize,
    h3: usize,
    out: &mut [i16],
) {
    debug_assert_eq!(out.len(), n);
    let n_nz = h1 + h2 + h3;
    let sign_bytes = n_nz.div_ceil(8);
    let key_bytes = 8 * n;
    let mut raw = vec![0u8; sign_bytes + key_bytes];
    shake256_once(&[domain, seed, idx_le], &mut raw);
    unpack_l1_shell_from_raw(&raw, n, h1, h2, h3, out);
}

/// Phase 8 (`S3-A6`) 192-bit oblivious sort-key L1-shell sampler (`[u64; 3]` key + `i16` value tag,
/// `p_tie = C(944, 2) * 2^{-192} = 2^{-173.236}`, `+0 B` wire cost, zero breakage to v5 KATs).
#[allow(clippy::too_many_arguments)]
pub fn sample_fixed_histogram_l1_shell_ct_192bit(
    domain: &[u8],
    seed: &[u8],
    idx_le: &[u8; 2],
    n: usize,
    h1: usize,
    h2: usize,
    h3: usize,
    out: &mut [i16],
) {
    assert_eq!(out.len(), n);
    let n_nz = h1 + h2 + h3;
    assert!(n_nz <= n);
    let sign_bytes = n_nz.div_ceil(8);
    let key_bytes = 24 * n;
    let mut raw = vec![0u8; sign_bytes + key_bytes];
    shake256_once(&[domain, seed, idx_le], &mut raw);

    let mut keyed = Vec::with_capacity(n);
    for k in 0..n {
        let val = l1_shell_entry_val(&raw, k, h1, h2, n_nz);
        let r_off = sign_bytes + 24 * k;
        let k0 = u64::from_le_bytes(raw[r_off..r_off + 8].try_into().unwrap());
        let k1 = u64::from_le_bytes(raw[r_off + 8..r_off + 16].try_into().unwrap());
        let k2 = u64::from_le_bytes(raw[r_off + 16..r_off + 24].try_into().unwrap());
        keyed.push(CtSortKey192 {
            key: [k0, k1, k2],
            tag: val,
        });
    }

    ct_sort_key192_oblivious(&mut keyed);

    for (dst, entry) in out.iter_mut().zip(keyed.iter()) {
        *dst = entry.tag;
    }
}

fn unpack_a_row(raw: &[u8], log_q: usize, n: usize, dst: &mut [u32]) {
    if log_q == 16 {
        for (i, c) in raw.chunks_exact(2).enumerate() {
            dst[i] = u16::from_le_bytes([c[0], c[1]]) as u32;
        }
    } else if log_q == 17 && (n & 7) == 0 {
        for (grp, b) in raw.chunks_exact(17).enumerate() {
            let o = &mut dst[8 * grp..8 * grp + 8];
            o[0] = (b[0] as u32) | ((b[1] as u32) << 8) | (((b[2] & 0x01) as u32) << 16);
            o[1] = ((b[2] >> 1) as u32) | ((b[3] as u32) << 7) | (((b[4] & 0x03) as u32) << 15);
            o[2] = ((b[4] >> 2) as u32) | ((b[5] as u32) << 6) | (((b[6] & 0x07) as u32) << 14);
            o[3] = ((b[6] >> 3) as u32) | ((b[7] as u32) << 5) | (((b[8] & 0x0F) as u32) << 13);
            o[4] = ((b[8] >> 4) as u32) | ((b[9] as u32) << 4) | (((b[10] & 0x1F) as u32) << 12);
            o[5] = ((b[10] >> 5) as u32) | ((b[11] as u32) << 3) | (((b[12] & 0x3F) as u32) << 11);
            o[6] = ((b[12] >> 6) as u32) | ((b[13] as u32) << 2) | (((b[14] & 0x7F) as u32) << 10);
            o[7] = ((b[14] >> 7) as u32) | ((b[15] as u32) << 1) | ((b[16] as u32) << 9);
        }
    } else {
        let unpacked = unpack_fixed_bits_u32(raw, log_q, n);
        dst.copy_from_slice(&unpacked);
    }
}

pub struct AliquotLwrV5Kem {
    pub params: AliquotLwrV5Params,
}

impl AliquotLwrV5Kem {
    pub const fn new(params: AliquotLwrV5Params) -> Self {
        Self { params }
    }

    fn sample_s_ct(&self, seed_s: &[u8; 32]) -> Vec<i16> {
        let p = &self.params;
        let mut s_mat = vec![0i16; p.n * p.nbar_a];
        let raw_len = (p.h1 + p.h2 + p.h3).div_ceil(8) + 8 * p.n;
        let pref = ShortPrefix4x::<136>::new(&[b"AliquotLWRv5-S|", seed_s]);
        let mut r0 = vec![0u8; raw_len];
        let mut r1 = vec![0u8; raw_len];
        let mut r2 = vec![0u8; raw_len];
        let mut r3 = vec![0u8; raw_len];
        let mut col = vec![0i16; p.n];
        let mut j = 0usize;
        while j + 4 <= p.nbar_a {
            let j0 = (j as u16).to_le_bytes();
            let j1 = ((j + 1) as u16).to_le_bytes();
            let j2 = ((j + 2) as u16).to_le_bytes();
            let j3 = ((j + 3) as u16).to_le_bytes();
            pref.eval_4x([&j0, &j1, &j2, &j3], [&mut r0, &mut r1, &mut r2, &mut r3]);
            for (off, raw_buf) in [&r0, &r1, &r2, &r3].into_iter().enumerate() {
                unpack_l1_shell_from_raw(raw_buf, p.n, p.h1, p.h2, p.h3, &mut col);
                let col_idx = j + off;
                for k in 0..p.n {
                    s_mat[k * p.nbar_a + col_idx] = col[k];
                }
            }
            j += 4;
        }
        while j < p.nbar_a {
            sample_fixed_histogram_l1_shell_ct(
                b"AliquotLWRv5-S|",
                seed_s,
                &(j as u16).to_le_bytes(),
                p.n,
                p.h1,
                p.h2,
                p.h3,
                &mut col,
            );
            for k in 0..p.n {
                s_mat[k * p.nbar_a + j] = col[k];
            }
            j += 1;
        }
        s_mat
    }

    fn sample_r_ct(&self, theta: &[u8; 32]) -> Vec<i16> {
        let p = &self.params;
        let mut r_mat = vec![0i16; p.nbar_b * p.n];
        let raw_len = (p.h1 + p.h2 + p.h3).div_ceil(8) + 8 * p.n;
        let pref = ShortPrefix4x::<136>::new(&[b"AliquotLWRv5-R|", theta]);
        let mut r0 = vec![0u8; raw_len];
        let mut r1 = vec![0u8; raw_len];
        let mut r2 = vec![0u8; raw_len];
        let mut r3 = vec![0u8; raw_len];
        let mut i = 0usize;
        while i + 4 <= p.nbar_b {
            let i0 = (i as u16).to_le_bytes();
            let i1 = ((i + 1) as u16).to_le_bytes();
            let i2 = ((i + 2) as u16).to_le_bytes();
            let i3 = ((i + 3) as u16).to_le_bytes();
            pref.eval_4x([&i0, &i1, &i2, &i3], [&mut r0, &mut r1, &mut r2, &mut r3]);
            for (off, raw_buf) in [&r0, &r1, &r2, &r3].into_iter().enumerate() {
                let row_idx = i + off;
                unpack_l1_shell_from_raw(
                    raw_buf,
                    p.n,
                    p.h1,
                    p.h2,
                    p.h3,
                    &mut r_mat[row_idx * p.n..(row_idx + 1) * p.n],
                );
            }
            i += 4;
        }
        while i < p.nbar_b {
            sample_fixed_histogram_l1_shell_ct(
                b"AliquotLWRv5-R|",
                theta,
                &(i as u16).to_le_bytes(),
                p.n,
                p.h1,
                p.h2,
                p.h3,
                &mut r_mat[i * p.n..(i + 1) * p.n],
            );
            i += 1;
        }
        r_mat
    }

    /// Streaming AVX2 `Keccak-4x` row-parallel `A * S` (ZERO full `n x n` `A` matrix allocation in RAM!).
    pub fn pke_keygen_ct(&self, seed_a: &[u8; 32], seed_s: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let s_mat = self.sample_s_ct(seed_s);
        let row_bytes = (p.n * p.log_q).div_ceil(8);
        let q_mask = p.q() - 1;
        let shift_s = p.log_q - p.log_p;
        let mut b_mat = vec![0u32; p.n * p.nbar_a];

        let pref = ShortPrefix4x::<136>::new(&[b"AliquotLWRv5-A|", seed_a]);
        let mut r0 = vec![0u8; row_bytes];
        let mut r1 = vec![0u8; row_bytes];
        let mut r2 = vec![0u8; row_bytes];
        let mut r3 = vec![0u8; row_bytes];
        let mut a_rows = vec![0u32; 4 * p.n];

        let mut i = 0usize;
        while i + 4 <= p.n {
            let i0 = (i as u16).to_le_bytes();
            let i1 = ((i + 1) as u16).to_le_bytes();
            let i2 = ((i + 2) as u16).to_le_bytes();
            let i3 = ((i + 3) as u16).to_le_bytes();
            pref.eval_4x([&i0, &i1, &i2, &i3], [&mut r0, &mut r1, &mut r2, &mut r3]);
            for (off, raw_r) in [&r0, &r1, &r2, &r3].into_iter().enumerate() {
                let a_row = &mut a_rows[off * p.n..(off + 1) * p.n];
                unpack_a_row(raw_r, p.log_q, p.n, a_row);
                let dst = &mut b_mat[(i + off) * p.nbar_a..(i + off + 1) * p.nbar_a];
                if p.nbar_a == 8 {
                    let mut acc = [0i32; 8];
                    for (k, &aik_u) in a_row.iter().enumerate() {
                        let aik = aik_u as i32;
                        let s_row = &s_mat[k * 8..k * 8 + 8];
                        for j in 0..8 {
                            acc[j] = acc[j].wrapping_add(aik * (s_row[j] as i32));
                        }
                    }
                    for j in 0..8 {
                        dst[j] = ((acc[j] as u32) & q_mask) >> shift_s;
                    }
                } else if p.nbar_a == 4 {
                    let mut acc = [0i32; 4];
                    for (k, &aik_u) in a_row.iter().enumerate() {
                        let aik = aik_u as i32;
                        let s_row = &s_mat[k * 4..k * 4 + 4];
                        for j in 0..4 {
                            acc[j] = acc[j].wrapping_add(aik * (s_row[j] as i32));
                        }
                    }
                    for j in 0..4 {
                        dst[j] = ((acc[j] as u32) & q_mask) >> shift_s;
                    }
                } else {
                    let mut acc = [0i32; 16];
                    for (k, &aik_u) in a_row.iter().enumerate() {
                        let aik = aik_u as i32;
                        let s_row = &s_mat[k * p.nbar_a..(k + 1) * p.nbar_a];
                        for j in 0..p.nbar_a {
                            acc[j] = acc[j].wrapping_add(aik * (s_row[j] as i32));
                        }
                    }
                    for j in 0..p.nbar_a {
                        dst[j] = ((acc[j] as u32) & q_mask) >> shift_s;
                    }
                }
            }
            i += 4;
        }
        while i < p.n {
            let ib = (i as u16).to_le_bytes();
            shake256_once(&[b"AliquotLWRv5-A|", seed_a, &ib], &mut r0);
            let a_row = &mut a_rows[0..p.n];
            unpack_a_row(&r0, p.log_q, p.n, a_row);
            let mut acc = [0i32; 16];
            for k in 0..p.n {
                let aik = a_row[k] as i32;
                let s_row = &s_mat[k * p.nbar_a..(k + 1) * p.nbar_a];
                for j in 0..p.nbar_a {
                    acc[j] = acc[j].wrapping_add(aik * (s_row[j] as i32));
                }
            }
            let dst = &mut b_mat[i * p.nbar_a..(i + 1) * p.nbar_a];
            for j in 0..p.nbar_a {
                dst[j] = ((acc[j] as u32) & q_mask) >> shift_s;
            }
            i += 1;
        }

        let mut pk = vec![0u8; p.pk_bytes()];
        pk[..32].copy_from_slice(seed_a);
        pack_fixed_bits_u32(&b_mat, p.log_p, &mut pk[32..]);
        pk
    }

    /// Streaming AVX2 `Keccak-4x` row-parallel `R * A` (L1-resident accumulator, ZERO `A` matrix RAM!).
    pub fn pke_encrypt_ct(&self, pk: &[u8], m32: &[u8; 32], theta: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let mut seed_a = [0u8; 32];
        seed_a.copy_from_slice(&pk[..32]);
        let b_mat = unpack_fixed_bits_u32(&pk[32..], p.log_p, p.n * p.nbar_a);
        let r_mat = self.sample_r_ct(theta);

        let row_bytes = (p.n * p.log_q).div_ceil(8);
        let q_mask = p.q() - 1;
        let shift_s = p.log_q - p.log_p;
        let mut ra_acc = vec![0i32; p.nbar_b * p.n];

        let pref = ShortPrefix4x::<136>::new(&[b"AliquotLWRv5-A|", &seed_a]);
        let mut r0 = vec![0u8; row_bytes];
        let mut r1 = vec![0u8; row_bytes];
        let mut r2 = vec![0u8; row_bytes];
        let mut r3 = vec![0u8; row_bytes];
        let mut a_row = vec![0u32; p.n];

        let mut k = 0usize;
        while k + 4 <= p.n {
            let k0 = (k as u16).to_le_bytes();
            let k1 = ((k + 1) as u16).to_le_bytes();
            let k2 = ((k + 2) as u16).to_le_bytes();
            let k3 = ((k + 3) as u16).to_le_bytes();
            pref.eval_4x([&k0, &k1, &k2, &k3], [&mut r0, &mut r1, &mut r2, &mut r3]);
            for (off, raw_r) in [&r0, &r1, &r2, &r3].into_iter().enumerate() {
                unpack_a_row(raw_r, p.log_q, p.n, &mut a_row);
                let kk = k + off;
                for i in 0..p.nbar_b {
                    let r_ik = r_mat[i * p.n + kk] as i32;
                    let dst = &mut ra_acc[i * p.n..(i + 1) * p.n];
                    for j in 0..p.n {
                        dst[j] = dst[j].wrapping_add(r_ik * (a_row[j] as i32));
                    }
                }
            }
            k += 4;
        }
        while k < p.n {
            let kb = (k as u16).to_le_bytes();
            shake256_once(&[b"AliquotLWRv5-A|", &seed_a, &kb], &mut r0);
            unpack_a_row(&r0, p.log_q, p.n, &mut a_row);
            for i in 0..p.nbar_b {
                let r_ik = r_mat[i * p.n + k] as i32;
                let dst = &mut ra_acc[i * p.n..(i + 1) * p.n];
                for j in 0..p.n {
                    dst[j] = dst[j].wrapping_add(r_ik * (a_row[j] as i32));
                }
            }
            k += 1;
        }

        let u_mat: Vec<u32> = ra_acc.iter().map(|&v| ((v as u32) & q_mask) >> shift_s).collect();

        // Exact unbiased Z_{2q} lift + 4-bit nibble message encoding -> V
        let mask_2q = (2 * p.q()) - 1;
        let two_s = (2 * p.scale_s()) as i32;
        let s_m1 = (p.scale_s() - 1) as i32;
        let msg_step_2q = (2 * p.q()) >> p.b_bits;
        let shift_sv = (p.log_q + 1) - p.log_pv;

        let mut v_mat = vec![0u32; p.nbar_b * p.nbar_a];
        for i in 0..p.nbar_b {
            let r_row = &r_mat[i * p.n..(i + 1) * p.n];
            let mut c_r = 0i32;
            let mut rb_acc = [0i32; 16];
            for kk in 0..p.n {
                let rik = r_row[kk] as i32;
                c_r = c_r.wrapping_add(rik);
                let b_row = &b_mat[kk * p.nbar_a..(kk + 1) * p.nbar_a];
                for j in 0..p.nbar_a {
                    rb_acc[j] = rb_acc[j].wrapping_add(rik * (b_row[j] as i32));
                }
            }
            let bias = s_m1.wrapping_mul(c_r);
            for (j, &rb_j) in rb_acc.iter().enumerate().take(p.nbar_a) {
                let idx = i * p.nbar_a + j;
                let m_sym = if idx < 64 {
                    let b = m32[idx >> 1];
                    if (idx & 1) == 0 { (b & 0x0F) as u32 } else { ((b >> 4) & 0x0F) as u32 }
                } else {
                    0u32
                };
                let w_2q = (two_s.wrapping_mul(rb_j).wrapping_add(bias) as u32) & mask_2q;
                let w_enc = w_2q.wrapping_add(m_sym * msg_step_2q) & mask_2q;
                v_mat[idx] = w_enc >> shift_sv;
            }
        }

        let mut ct = vec![0u8; p.ct_bytes()];
        pack_fixed_bits_u32(&u_mat, p.log_p, &mut ct[..p.u_bytes()]);
        pack_fixed_bits_u32(&v_mat, p.log_pv, &mut ct[p.u_bytes()..]);
        ct
    }

    pub fn pke_decrypt_ct(&self, seed_s: &[u8; 32], ct: &[u8]) -> [u8; 32] {
        let p = &self.params;
        let u_mat = unpack_fixed_bits_u32(&ct[..p.u_bytes()], p.log_p, p.nbar_b * p.n);
        let v_mat = unpack_fixed_bits_u32(&ct[p.u_bytes()..], p.log_pv, p.nbar_b * p.nbar_a);
        let s_mat = self.sample_s_ct(seed_s);

        let mut c_s = [0i32; 16];
        for k in 0..p.n {
            let s_row = &s_mat[k * p.nbar_a..(k + 1) * p.nbar_a];
            for j in 0..p.nbar_a {
                c_s[j] = c_s[j].wrapping_add(s_row[j] as i32);
            }
        }

        let mask_2q = (2 * p.q()) - 1;
        let mask_4q = (4 * p.q()) - 1;
        let two_s = (2 * p.scale_s()) as i32;
        let s_m1 = (p.scale_s() - 1) as i32;
        let s_v = (2 * p.q()) >> p.log_pv;
        let half_step_4q = (2 * p.q()) >> p.b_bits;
        let dec_shift = (p.log_q + 2) - p.b_bits;

        let mut m_hat = [0u8; 32];
        for i in 0..p.nbar_b {
            let u_row = &u_mat[i * p.n..(i + 1) * p.n];
            let mut us_acc = [0i32; 16];
            for k in 0..p.n {
                let uik = u_row[k] as i32;
                let s_row = &s_mat[k * p.nbar_a..(k + 1) * p.nbar_a];
                for j in 0..p.nbar_a {
                    us_acc[j] = us_acc[j].wrapping_add(uik * (s_row[j] as i32));
                }
            }
            for j in 0..p.nbar_a {
                let idx = i * p.nbar_a + j;
                if idx < 64 {
                    let u_2q = (two_s.wrapping_mul(us_acc[j]).wrapping_add(s_m1.wrapping_mul(c_s[j])) as u32)
                        & mask_2q;
                    let d_4q = (2 * s_v * v_mat[idx])
                        .wrapping_add(s_v - 1)
                        .wrapping_sub(2 * u_2q)
                        & mask_4q;
                    let nib = ((d_4q.wrapping_add(half_step_4q) & mask_4q) >> dec_shift) as u8;
                    if (idx & 1) == 0 {
                        m_hat[idx >> 1] |= nib & 0x0F;
                    } else {
                        m_hat[idx >> 1] |= (nib & 0x0F) << 4;
                    }
                }
            }
        }
        m_hat
    }

    /// Standalone Fujisaki-Okamoto IND-CCA2 `KeyGen` (matches `phase5_python_ref.py::AliquotLWRv5FOAKEM`).
    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let raw = shake256_32(&[b"AliquotLWRv5-Seed|", seed]);
        let mut exp = [0u8; 96];
        shake256_once(&[b"AliquotLWRv5-KG|", &raw], &mut exp);
        let mut seed_a = [0u8; 32];
        let mut seed_s = [0u8; 32];
        seed_a.copy_from_slice(&exp[0..32]);
        seed_s.copy_from_slice(&exp[32..64]);
        let z_rej = &exp[64..96];

        let pk = self.pke_keygen_ct(&seed_a, &seed_s);
        let h_pk = shake256_32(&[b"AliquotLWRv5-PK|", &pk]);
        let mut sk = Vec::with_capacity(p.sk_bytes());
        sk.extend_from_slice(&seed_s);
        sk.extend_from_slice(z_rej);
        sk.extend_from_slice(&h_pk);
        sk.extend_from_slice(&pk);
        debug_assert_eq!(pk.len(), p.pk_bytes());
        debug_assert_eq!(sk.len(), p.sk_bytes());
        (pk, sk)
    }

    /// Standalone Fujisaki-Okamoto IND-CCA2 `Encaps`.
    pub fn encaps_with_seed(&self, pk: &[u8], seed: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
        let p = &self.params;
        if pk.len() != p.pk_bytes() {
            return None;
        }
        unpack_fixed_bits_checked(&pk[32..], p.log_p, p.n * p.nbar_a)?;
        let m32 = shake256_32(&[b"AliquotLWRv5-M|", seed]);
        let h_pk = shake256_32(&[b"AliquotLWRv5-PK|", pk]);
        let theta = shake256_32(&[b"AliquotLWRv5-Coins|", &h_pk, &m32]);
        let ct = self.pke_encrypt_ct(pk, &m32, &theta);
        let h_ct = shake256_32(&[b"AliquotLWRv5-CT|", &ct]);
        let ss = shake256_32(&[b"AliquotLWRv5-SS|", &h_pk, &m32, &h_ct]);
        Some((ct, ss))
    }

    /// Standalone Fujisaki-Okamoto IND-CCA2 constant-time `Decaps` with implicit rejection.
    pub fn decaps_ct(&self, sk: &[u8], ct: &[u8]) -> [u8; 32] {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes(), "Invalid Aliquot-LWR-v5 SK length");
        let mut seed_s = [0u8; 32];
        seed_s.copy_from_slice(&sk[0..32]);
        let z_rej = &sk[32..64];
        let h_pk = &sk[64..96];
        let pk = &sk[96..];

        let h_ct = shake256_32(&[b"AliquotLWRv5-CT|", ct]);
        let k_rej = shake256_32(&[b"AliquotLWRv5-Rej|", z_rej, &h_ct]);
        if ct.len() != p.ct_bytes() {
            return k_rej;
        }
        let m32_hat = self.pke_decrypt_ct(&seed_s, ct);
        let theta_hat = shake256_32(&[b"AliquotLWRv5-Coins|", h_pk, &m32_hat]);
        let ct_hat = self.pke_encrypt_ct(pk, &m32_hat, &theta_hat);
        let ok_mask = ct_eq_u8_slice(&ct_hat, ct);
        let k_valid = shake256_32(&[b"AliquotLWRv5-SS|", h_pk, &m32_hat, &h_ct]);
        let mut out = [0u8; 32];
        ct_select_bytes(ok_mask, &k_valid, &k_rej, &mut out);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lwr_v5_all_profiles_roundtrip() {
        for lp in [
            ALIQUOT_LWR_V5_TOY,
            ALIQUOT_LWR_V5_BAL_128,
            ALIQUOT_LWR_V5_LOWPK_128,
            ALIQUOT_LWR_V5_S4_LOWPK_128,
        ] {
            let kem = AliquotLwrV5Kem::new(lp);
            let seed_a = [0x11u8; 32];
            let seed_s = [0x22u8; 32];
            let m32 = [0xA5u8; 32];
            let theta = [0x33u8; 32];
            let pk = kem.pke_keygen_ct(&seed_a, &seed_s);
            assert_eq!(pk.len(), lp.pk_bytes());
            let ct = kem.pke_encrypt_ct(&pk, &m32, &theta);
            assert_eq!(ct.len(), lp.ct_bytes());
            let m_hat = kem.pke_decrypt_ct(&seed_s, &ct);
            assert_eq!(m_hat, m32, "LWR-v5 roundtrip failed on {}", lp.name);
        }
    }

    #[test]
    fn test_s3_a6_192bit_l1_shell_histogram_ct_swap_and_perf() {
        use std::hint::black_box;
        use std::time::Instant;

        let mut v64 = vec![0i16; 944];
        let mut v192 = vec![0i16; 944];
        for idx in 0..8u16 {
            let seed = format!("s3-a6-192bit-seed-{}", idx);
            let idx_le = idx.to_le_bytes();
            sample_fixed_histogram_l1_shell_ct(
                b"AliquotLWRv5-S|",
                seed.as_bytes(),
                &idx_le,
                944,
                299,
                87,
                25,
                &mut v64,
            );
            sample_fixed_histogram_l1_shell_ct_192bit(
                b"AliquotLWRv8-S|",
                seed.as_bytes(),
                &idx_le,
                944,
                299,
                87,
                25,
                &mut v192,
            );
            for vec_ref in [&v64, &v192] {
                let mut c1 = 0usize;
                let mut c2 = 0usize;
                let mut c3 = 0usize;
                let mut c0 = 0usize;
                let mut l1 = 0i32;
                for &x in vec_ref {
                    match x.abs() {
                        1 => c1 += 1,
                        2 => c2 += 1,
                        3 => c3 += 1,
                        0 => c0 += 1,
                        other => panic!("unexpected shell magnitude {}", other),
                    }
                    l1 += x.abs() as i32;
                }
                assert_eq!((c1, c2, c3, c0), (299, 87, 25, 533));
                assert_eq!(l1, 548);
            }
            // Different domains + 192-bit keys produce distinct shuffled vectors with identical histogram
            assert_ne!(v64, v192);
        }

        // Measure standalone performance delta (64-bit vs 192-bit)
        let iters = 20usize;
        let t0 = Instant::now();
        for i in 0..iters {
            sample_fixed_histogram_l1_shell_ct(
                b"AliquotLWRv5-S|",
                b"perf-seed",
                &(i as u16).to_le_bytes(),
                944,
                299,
                87,
                25,
                &mut v64,
            );
            black_box(&v64);
        }
        let us_64 = t0.elapsed().as_nanos() as f64 / (iters as f64) / 1e3;
        let t1 = Instant::now();
        for i in 0..iters {
            sample_fixed_histogram_l1_shell_ct_192bit(
                b"AliquotLWRv8-S|",
                b"perf-seed",
                &(i as u16).to_le_bytes(),
                944,
                299,
                87,
                25,
                &mut v192,
            );
            black_box(&v192);
        }
        let us_192 = t1.elapsed().as_nanos() as f64 / (iters as f64) / 1e3;
        assert!(us_64 > 0.0 && us_192 > 0.0);
        // Tie probability check: C(944, 2) * 2^{-192} = 445096 * 2^{-192} -> 192 - log2(445096) = 173.236 bits
        let p_tie_neg_log2 = 192.0 - ((944.0_f64 * 943.0) / 2.0).log2();
        assert!((p_tie_neg_log2 - 173.236).abs() < 0.001);
    }
}
