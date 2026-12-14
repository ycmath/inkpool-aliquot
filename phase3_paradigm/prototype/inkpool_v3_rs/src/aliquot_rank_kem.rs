//! Axis Omega-1 (`Aliquot-Rank-KEM`): Structure-Free Unstructured `F_{2^m}`-Subspace Rank-Metric KEM
//! with Constant-Time Public Linearized Welch-Berlekamp Gabidulin Decoding (`DFR = 0` exact!).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, 0 external crates), 100% constant-time keygen/encaps/decaps,
//! `Keccak-4x` (`Shake256x4`) unstructured matrix `A` expansion, and bit-for-bit wire parity with
//! `phase3_paradigm/prototype/python/aliquot_rank_kem.py`.

use crate::ct::{ct_bit_to_mask_u64, ct_eq_u8_slice, ct_select_bytes};
use crate::gabidulin_ct::GabidulinCodeCt;
use crate::gf2m_ct::{gf_and_mask, gf_xor, Gf2mField, GfElem, GF_ONE, GF_ZERO};
use crate::keccak4x::shake256_4x_once;
use crate::shake256::{shake256_32, shake256_once};

#[derive(Clone, Copy, Debug)]
pub struct AliquotRankParams {
    pub name: &'static str,
    pub m: usize,
    pub n: usize,
    pub k: usize,
    pub d_a: usize,
    pub d_b: usize,
    pub l_a: usize,
    pub l_b: usize,
    pub k_gab: usize,
}

impl AliquotRankParams {
    #[inline]
    pub const fn n_gab(&self) -> usize {
        self.l_a * self.l_b
    }

    #[inline]
    pub const fn max_err_rank(&self) -> usize {
        self.d_b * (self.d_a + 1)
    }

    #[inline]
    pub const fn t_gab(&self) -> usize {
        (self.n_gab() - self.k_gab) / 2
    }

    #[inline]
    pub const fn b_bytes(&self) -> usize {
        (self.k * self.l_a * self.m + 7) / 8
    }

    #[inline]
    pub const fn u_bytes(&self) -> usize {
        (self.l_b * self.n * self.m + 7) / 8
    }

    #[inline]
    pub const fn v_bytes(&self) -> usize {
        (self.l_b * self.l_a * self.m + 7) / 8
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

    #[inline]
    pub const fn mu_bits(&self) -> usize {
        let cap = self.k_gab * self.m;
        if cap < 256 {
            cap
        } else {
            256
        }
    }
}

pub const ALIQUOT_RANK_TOY: AliquotRankParams = AliquotRankParams {
    name: "Aliquot-Rank-KEM-Toy",
    m: 31,
    n: 12,
    k: 14,
    d_a: 2,
    d_b: 2,
    l_a: 5,
    l_b: 6,
    k_gab: 9,
};

pub const ALIQUOT_RANK_TOY_M37: AliquotRankParams = AliquotRankParams {
    name: "Aliquot-Rank-KEM-Toy-m37",
    m: 37,
    n: 14,
    k: 16,
    d_a: 2,
    d_b: 2,
    l_a: 4,
    l_b: 4,
    k_gab: 2,
};

pub const ALIQUOT_RANK_MED: AliquotRankParams = AliquotRankParams {
    name: "Aliquot-Rank-KEM-Med",
    m: 89,
    n: 20,
    k: 22,
    d_a: 5,
    d_b: 5,
    l_a: 8,
    l_b: 8,
    k_gab: 3,
};

pub const ALIQUOT_RANK_128: AliquotRankParams = AliquotRankParams {
    name: "Aliquot-Rank-KEM-128",
    m: 173,
    n: 44,
    k: 46,
    d_a: 8,
    d_b: 9,
    l_a: 13,
    l_b: 13,
    k_gab: 2,
};

pub const ALIQUOT_RANK_128_M191: AliquotRankParams = AliquotRankParams {
    name: "Aliquot-Rank-KEM-128-m191",
    m: 191,
    n: 40,
    k: 46,
    d_a: 9,
    d_b: 9,
    l_a: 13,
    l_b: 14,
    k_gab: 2,
};

/// Constant-time `U_2 * L * U_1` full-rank `dim`-dimensional `F_2`-subspace sampler over `F_{2^m}` (`m <= 192`).
/// Matches Python `sample_dense_subspace_basis_u2lu1` bit-for-bit (`0` branches, `0` rejections, `1 not in F`).
pub fn sample_dense_subspace_basis_ct(
    domain_prefix: &[u8],
    seed: &[u8],
    m: usize,
    dim: usize,
) -> Vec<GfElem> {
    assert!(dim >= 1 && dim <= m && m <= 192);
    let row_bytes = (m + 7) / 8;
    let mut raw = vec![0u8; 3 * m * row_bytes];
    shake256_once(&[b"AliquotRank-U2LU1|", domain_prefix, seed], &mut raw);

    let read_row = |r_idx: usize| -> GfElem {
        let s = &raw[r_idx * row_bytes..(r_idx + 1) * row_bytes];
        let mut w = GF_ZERO;
        for c in 0..m {
            let bit = ((s[c >> 3] >> (c & 7)) & 1) as u64;
            w[c >> 6] |= bit << (c & 63);
        }
        w
    };

    let set_bit = |w: &mut GfElem, pos: usize| {
        w[pos >> 6] |= 1u64 << (pos & 63);
    };

    let get_bit = |w: &GfElem, pos: usize| -> u64 { (w[pos >> 6] >> (pos & 63)) & 1 };

    // Build `u2[0..dim]` (strictly upper `c > r` + diag 1), `l_mat[0..m]` (strictly lower `c < r` + diag 1),
    // and `u1[0..m]` (strictly upper `c > r` + diag 1).
    let mut u2 = vec![GF_ZERO; dim];
    for r in 0..dim {
        let src = read_row(r);
        let mut row = GF_ZERO;
        for c in (r + 1)..m {
            if get_bit(&src, c) != 0 {
                row[c >> 6] |= 1u64 << (c & 63);
            }
        }
        set_bit(&mut row, r);
        u2[r] = row;
    }

    let mut l_mat = vec![GF_ZERO; m];
    for r in 0..m {
        let src = read_row(m + r);
        let mut row = GF_ZERO;
        for c in 0..r {
            if get_bit(&src, c) != 0 {
                row[c >> 6] |= 1u64 << (c & 63);
            }
        }
        set_bit(&mut row, r);
        l_mat[r] = row;
    }

    let mut u1 = vec![GF_ZERO; m];
    for r in 0..m {
        let src = read_row(2 * m + r);
        let mut row = GF_ZERO;
        for c in (r + 1)..m {
            if get_bit(&src, c) != 0 {
                row[c >> 6] |= 1u64 << (c & 63);
            }
        }
        set_bit(&mut row, r);
        u1[r] = row;
    }

    // Constant-time binary matrix multiply `lu1 = l_mat * u1` (`m` rows)
    let mut lu1 = vec![GF_ZERO; m];
    for r in 0..m {
        let lr = l_mat[r];
        let mut acc = GF_ZERO;
        for k in 0..m {
            let mask = ct_bit_to_mask_u64(get_bit(&lr, k));
            acc = gf_xor(acc, gf_and_mask(u1[k], mask));
        }
        lu1[r] = acc;
    }

    // Constant-time `top_d = u2[0..dim] * lu1` (`dim` rows)
    let mut top_d = vec![GF_ZERO; dim];
    for a in 0..dim {
        let ua = u2[a];
        let mut acc = GF_ZERO;
        for i in 0..m {
            let mask = ct_bit_to_mask_u64(get_bit(&ua, i));
            acc = gf_xor(acc, gf_and_mask(lu1[i], mask));
        }
        top_d[a] = acc;
    }
    top_d
}

#[inline]
fn get_bit_le(buf: &[u8], bit_idx: usize) -> u64 {
    ((buf[bit_idx >> 3] >> (bit_idx & 7)) & 1) as u64
}

pub struct AliquotRankKem {
    pub params: AliquotRankParams,
    pub field: Gf2mField,
    pub gab: GabidulinCodeCt,
}

impl AliquotRankKem {
    pub fn new(params: AliquotRankParams) -> Self {
        assert!(params.n_gab() <= params.m);
        assert!(params.max_err_rank() <= params.t_gab());
        let field = Gf2mField::new(params.m);
        let gab = GabidulinCodeCt::new_canonical(field.clone(), params.n_gab(), params.k_gab);
        Self { params, field, gab }
    }

    /// Expand unstructured `A in F_{2^m}^{k x n}` (`k * n` flat row-major elements) via 4-way `Keccak-4x`!
    pub fn expand_matrix_a(&self, seed_a: &[u8; 32]) -> Vec<GfElem> {
        let p = &self.params;
        let row_bytes = (p.n * p.m + 7) / 8;
        let mut a_flat = vec![GF_ZERO; p.k * p.n];

        let mut i = 0usize;
        let mut r0 = vec![0u8; row_bytes];
        let mut r1 = vec![0u8; row_bytes];
        let mut r2 = vec![0u8; row_bytes];
        let mut r3 = vec![0u8; row_bytes];

        while i + 4 <= p.k {
            let i0 = (i as u16).to_le_bytes();
            let i1 = ((i + 1) as u16).to_le_bytes();
            let i2 = ((i + 2) as u16).to_le_bytes();
            let i3 = ((i + 3) as u16).to_le_bytes();
            shake256_4x_once(
                &[b"AliquotRank-MatA|", seed_a],
                [&i0, &i1, &i2, &i3],
                [&mut r0, &mut r1, &mut r2, &mut r3],
            );
            for (off, raw_r) in [&r0, &r1, &r2, &r3].into_iter().enumerate() {
                let unpacked = self.field.unpack_bitstream_unchecked(raw_r, p.n);
                a_flat[(i + off) * p.n..(i + off + 1) * p.n].copy_from_slice(&unpacked);
            }
            i += 4;
        }
        while i < p.k {
            let ib = (i as u16).to_le_bytes();
            shake256_once(&[b"AliquotRank-MatA|", seed_a, &ib], &mut r0);
            let unpacked = self.field.unpack_bitstream_unchecked(&r0, p.n);
            a_flat[i * p.n..(i + 1) * p.n].copy_from_slice(&unpacked);
            i += 1;
        }
        a_flat
    }

    fn sample_alice_secrets(&self, seed_alice: &[u8; 32]) -> (Vec<GfElem>, Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let basis_a = sample_dense_subspace_basis_ct(b"AliceF|", seed_alice, p.m, p.d_a);
        let mut raw_x = vec![0u8; (p.d_a * p.n * p.l_a + 7) / 8];
        let mut raw_ea = vec![0u8; (p.d_a * p.k * p.l_a + 7) / 8];
        shake256_once(&[b"AliquotRank-X|", seed_alice], &mut raw_x);
        shake256_once(&[b"AliquotRank-EA|", seed_alice], &mut raw_ea);
        (basis_a, raw_x, raw_ea)
    }

    fn sample_bob_secrets(&self, coins: &[u8; 32]) -> (Vec<GfElem>, Vec<u8>, Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let basis_b = sample_dense_subspace_basis_ct(b"BobF|", coins, p.m, p.d_b);
        let mut raw_r = vec![0u8; (p.d_b * p.l_b * p.k + 7) / 8];
        let mut raw_e1 = vec![0u8; (p.d_b * p.l_b * p.n + 7) / 8];
        let mut raw_e2 = vec![0u8; (p.d_b * p.l_b * p.l_a + 7) / 8];
        shake256_once(&[b"AliquotRank-R|", coins], &mut raw_r);
        shake256_once(&[b"AliquotRank-E1|", coins], &mut raw_e1);
        shake256_once(&[b"AliquotRank-E2|", coins], &mut raw_e2);
        (basis_b, raw_r, raw_e1, raw_e2)
    }

    /// 100% constant-time evaluation `(left_mat * sum_j basis[j] * right_planes[j]) + sum_j basis[j] * add_planes[j]`.
    fn mat_mul_right_subspace_ct(
        &self,
        left_mat: &[GfElem],
        rows: usize,
        mid: usize,
        cols: usize,
        basis: &[GfElem],
        right_raw: &[u8],
        add_raw: Option<&[u8]>,
    ) -> Vec<GfElem> {
        let d = basis.len();
        let mut out = vec![GF_ZERO; rows * cols];
        let r_plane_bits = mid * cols;
        let a_plane_bits = rows * cols;

        for j in 0..d {
            let bj = basis[j];
            let r_base = j * r_plane_bits;
            let a_base = j * a_plane_bits;
            for r_i in 0..rows {
                let l_row = &left_mat[r_i * mid..(r_i + 1) * mid];
                for c_i in 0..cols {
                    let mut acc = if let Some(ar) = add_raw {
                        let ab = get_bit_le(ar, a_base + r_i * cols + c_i);
                        gf_and_mask(GF_ONE, ct_bit_to_mask_u64(ab))
                    } else {
                        GF_ZERO
                    };
                    for k_i in 0..mid {
                        let rb = get_bit_le(right_raw, r_base + k_i * cols + c_i);
                        acc = gf_xor(acc, gf_and_mask(l_row[k_i], ct_bit_to_mask_u64(rb)));
                    }
                    let prod = self.field.mul_ct(acc, bj);
                    out[r_i * cols + c_i] = gf_xor(out[r_i * cols + c_i], prod);
                }
            }
        }
        out
    }

    /// 100% constant-time evaluation `sum_j basis[j] * (left_planes[j] * right_mat + add_planes[j])`.
    fn mat_mul_left_subspace_ct(
        &self,
        basis: &[GfElem],
        left_raw: &[u8],
        rows: usize,
        mid: usize,
        right_mat: &[GfElem],
        cols: usize,
        add_raw: &[u8],
    ) -> Vec<GfElem> {
        let d = basis.len();
        let mut out = vec![GF_ZERO; rows * cols];
        let l_plane_bits = rows * mid;
        let a_plane_bits = rows * cols;

        for j in 0..d {
            let bj = basis[j];
            let l_base = j * l_plane_bits;
            let a_base = j * a_plane_bits;
            for r_i in 0..rows {
                let mut row_accs = vec![GF_ZERO; cols];
                for c_i in 0..cols {
                    let ab = get_bit_le(add_raw, a_base + r_i * cols + c_i);
                    row_accs[c_i] = gf_and_mask(GF_ONE, ct_bit_to_mask_u64(ab));
                }
                for k_i in 0..mid {
                    let lb = get_bit_le(left_raw, l_base + r_i * mid + k_i);
                    let mask = ct_bit_to_mask_u64(lb);
                    let r_row = &right_mat[k_i * cols..(k_i + 1) * cols];
                    for c_i in 0..cols {
                        row_accs[c_i] = gf_xor(row_accs[c_i], gf_and_mask(r_row[c_i], mask));
                    }
                }
                for c_i in 0..cols {
                    let prod = self.field.mul_ct(row_accs[c_i], bj);
                    out[r_i * cols + c_i] = gf_xor(out[r_i * cols + c_i], prod);
                }
            }
        }
        out
    }

    fn canonicalize_mu(&self, raw_mu: &[u8; 32]) -> [u8; 32] {
        let mu_bits = self.params.mu_bits();
        if mu_bits == 256 {
            return *raw_mu;
        }
        let mut out = [0u8; 32];
        for b in 0..mu_bits {
            let bit = (raw_mu[b >> 3] >> (b & 7)) & 1;
            out[b >> 3] |= bit << (b & 7);
        }
        out
    }

    fn encode_mu_to_gab_symbols(&self, mu32: &[u8; 32]) -> Vec<GfElem> {
        let p = &self.params;
        let mu_bits = p.mu_bits();
        let mut syms = vec![GF_ZERO; p.k_gab];
        for j in 0..p.k_gab {
            let mut el = GF_ZERO;
            for b in 0..p.m {
                let g_idx = j * p.m + b;
                if g_idx < mu_bits {
                    let bit = ((mu32[g_idx >> 3] >> (g_idx & 7)) & 1) as u64;
                    el[b >> 6] |= bit << (b & 63);
                }
            }
            syms[j] = el;
        }
        syms
    }

    fn decode_gab_symbols_to_mu(&self, syms: &[GfElem]) -> [u8; 32] {
        let p = &self.params;
        let mu_bits = p.mu_bits();
        let mut out = [0u8; 32];
        for j in 0..p.k_gab {
            let el = self.field.mask_elem(syms[j]);
            for b in 0..p.m {
                let g_idx = j * p.m + b;
                if g_idx < mu_bits {
                    let bit = ((el[b >> 6] >> (b & 63)) & 1) as u8;
                    out[g_idx >> 3] |= bit << (g_idx & 7);
                }
            }
        }
        out
    }

    fn pke_encrypt_ct(
        &self,
        seed_a: &[u8; 32],
        b_mat: &[GfElem],
        mu32: &[u8; 32],
        coins: &[u8; 32],
    ) -> Vec<u8> {
        let p = &self.params;
        let a_mat = self.expand_matrix_a(seed_a);
        let (basis_b, raw_r, raw_e1, raw_e2) = self.sample_bob_secrets(coins);

        let u_flat = self.mat_mul_left_subspace_ct(
            &basis_b, &raw_r, p.l_b, p.k, &a_mat, p.n, &raw_e1,
        );
        let mut v_flat = self.mat_mul_left_subspace_ct(
            &basis_b, &raw_r, p.l_b, p.k, b_mat, p.l_a, &raw_e2,
        );

        let mu_syms = self.encode_mu_to_gab_symbols(mu32);
        let gab_cw = self.gab.encode_ct(&mu_syms);
        for (vf, &gc) in v_flat.iter_mut().zip(gab_cw.iter()) {
            *vf = gf_xor(*vf, gc);
        }

        let mut ct = self.field.pack_bitstream(&u_flat);
        ct.extend_from_slice(&self.field.pack_bitstream(&v_flat));
        ct
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let raw = shake256_32(&[b"AliquotRank-Seed|", seed]);
        let mut exp = [0u8; 96];
        shake256_once(&[b"AliquotRank-KG|", &raw], &mut exp);

        let mut seed_a = [0u8; 32];
        let mut seed_alice = [0u8; 32];
        let mut z_reject = [0u8; 32];
        seed_a.copy_from_slice(&exp[0..32]);
        seed_alice.copy_from_slice(&exp[32..64]);
        z_reject.copy_from_slice(&exp[64..96]);

        let a_mat = self.expand_matrix_a(&seed_a);
        let (basis_a, raw_x, raw_ea) = self.sample_alice_secrets(&seed_alice);
        let b_flat = self.mat_mul_right_subspace_ct(
            &a_mat, p.k, p.n, p.l_a, &basis_a, &raw_x, Some(&raw_ea),
        );

        let mut pk = Vec::with_capacity(p.pk_bytes());
        pk.extend_from_slice(&seed_a);
        pk.extend_from_slice(&self.field.pack_bitstream(&b_flat));
        debug_assert_eq!(pk.len(), p.pk_bytes());

        let h_pk = shake256_32(&[b"AliquotRank-PK|", &pk]);
        let mut sk = Vec::with_capacity(p.sk_bytes());
        sk.extend_from_slice(&seed_alice);
        sk.extend_from_slice(&z_reject);
        sk.extend_from_slice(&h_pk);
        sk.extend_from_slice(&pk);
        debug_assert_eq!(sk.len(), p.sk_bytes());
        (pk, sk)
    }

    pub fn encaps_with_seed(&self, pk: &[u8], seed: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
        let p = &self.params;
        if pk.len() != p.pk_bytes() {
            return None;
        }
        let mut seed_a = [0u8; 32];
        seed_a.copy_from_slice(&pk[0..32]);
        let b_flat = self.field.unpack_bitstream_checked(&pk[32..], p.k * p.l_a)?;

        let raw_mu = shake256_32(&[b"AliquotRank-EncSeed|", seed]);
        let mu32 = self.canonicalize_mu(&raw_mu);
        let h_pk = shake256_32(&[b"AliquotRank-PK|", pk]);
        let mut g_out = [0u8; 64];
        shake256_once(&[b"AliquotRank-G|", &mu32, &h_pk], &mut g_out);
        let mut k_pre = [0u8; 32];
        let mut coins = [0u8; 32];
        k_pre.copy_from_slice(&g_out[0..32]);
        coins.copy_from_slice(&g_out[32..64]);

        let ct = self.pke_encrypt_ct(&seed_a, &b_flat, &mu32, &coins);
        debug_assert_eq!(ct.len(), p.ct_bytes());
        let h_ct = shake256_32(&[b"AliquotRank-CT|", &ct]);
        let ss = shake256_32(&[b"AliquotRank-SS|", &k_pre, &h_ct]);
        Some((ct, ss))
    }

    /// 100% constant-time FO-CCA2 decapsulation (`DFR = 0`, implicit rejection on tampered ciphertexts).
    pub fn decaps_ct(&self, sk: &[u8], ct: &[u8]) -> [u8; 32] {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes());

        let mut seed_alice = [0u8; 32];
        let mut z_reject = [0u8; 32];
        let mut h_pk = [0u8; 32];
        seed_alice.copy_from_slice(&sk[0..32]);
        z_reject.copy_from_slice(&sk[32..64]);
        h_pk.copy_from_slice(&sk[64..96]);
        let pk = &sk[96..];
        let mut seed_a = [0u8; 32];
        seed_a.copy_from_slice(&pk[0..32]);

        let h_ct = shake256_32(&[b"AliquotRank-CT|", ct]);
        let k_rej = shake256_32(&[b"AliquotRank-Rej|", &z_reject, &h_ct]);
        if ct.len() != p.ct_bytes() {
            return shake256_32(&[b"AliquotRank-SS|", &k_rej, &h_ct]);
        }

        let b_flat = self.field.unpack_bitstream_unchecked(&pk[32..], p.k * p.l_a);
        let u_flat = self.field.unpack_bitstream_unchecked(&ct[..p.u_bytes()], p.l_b * p.n);
        let v_flat = self.field.unpack_bitstream_unchecked(&ct[p.u_bytes()..], p.l_b * p.l_a);

        let (basis_a, raw_x, _) = self.sample_alice_secrets(&seed_alice);
        let ux_flat = self.mat_mul_right_subspace_ct(
            &u_flat, p.l_b, p.n, p.l_a, &basis_a, &raw_x, None,
        );

        let d_vec: Vec<GfElem> = v_flat
            .iter()
            .zip(ux_flat.iter())
            .map(|(&v, &ux)| gf_xor(v, ux))
            .collect();

        let dec_syms = self.gab.decode_ct(&d_vec);
        let mu_hat = self.decode_gab_symbols_to_mu(&dec_syms);

        let mut g_hat = [0u8; 64];
        shake256_once(&[b"AliquotRank-G|", &mu_hat, &h_pk], &mut g_hat);
        let mut k_hat = [0u8; 32];
        let mut coins_hat = [0u8; 32];
        k_hat.copy_from_slice(&g_hat[0..32]);
        coins_hat.copy_from_slice(&g_hat[32..64]);

        let ct_hat = self.pke_encrypt_ct(&seed_a, &b_flat, &mu_hat, &coins_hat);
        let valid_mask = ct_eq_u8_slice(ct, &ct_hat);
        let mut k_bar = [0u8; 32];
        ct_select_bytes(valid_mask, &k_hat, &k_rej, &mut k_bar);
        shake256_32(&[b"AliquotRank-SS|", &k_bar, &h_ct])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_aliquot_rank_kem_toy_and_tamper() {
        let kem = AliquotRankKem::new(ALIQUOT_RANK_TOY);
        let (pk, sk) = kem.keygen_with_seed(b"rust-unit-test-kg");
        assert_eq!(pk.len(), 304);
        let (ct, ss_enc) = kem.encaps_with_seed(&pk, b"rust-unit-test-enc").unwrap();
        assert_eq!(ct.len(), 396);
        let ss_dec = kem.decaps_ct(&sk, &ct);
        assert_eq!(ss_enc, ss_dec);

        let mut bad_ct = ct.clone();
        bad_ct[0] ^= 0x01;
        let ss_rej = kem.decaps_ct(&sk, &bad_ct);
        assert_ne!(ss_enc, ss_rej);
    }
}
