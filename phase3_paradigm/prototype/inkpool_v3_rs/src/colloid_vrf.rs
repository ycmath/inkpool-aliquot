//! Axis Omega-3A (`Colloid-VRF`): Zero-Lattice, Zero-Ring, Unconditionally-Unique Post-Quantum VRF
//! (`Colloid-VRF-128`: `PK = 292 B`, `y = 32 B`, `PROOF = 8,353 B`; `Colloid-VRF-Toy`: `PK = 32 B`, `y = 8 B`, `PROOF = 1,052 B`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, 0 external crates), 100% constant-time secret witness /
//! Mod232 carry-save / QuickSilver evaluation, hardened against ALL 5 Phase 3 VRF traps & zero-days
//! (`#40` Lossy-PK, `#40` Forbidden-Trit, `#42` `ZD-P3-CRT6`, `#44` `ZD-P3-QUAD8257`, `#45` `ZD-P3-VRF-RANKDEF`,
//! and `#46` 10-distinct-inputs ANF degree guard), with bit-for-bit parity against `colloid_vrf.py`.

use crate::aliquot_rank_kem::sample_dense_subspace_basis_ct;
use crate::btree_ggm::{
    expand_complete_btree, extract_complete_btree_cover, pack_fixed_btree_cover,
    reconstruct_complete_btree_leaves, unpack_fixed_btree_cover,
};
use crate::ct::{ct_bit_to_mask_u64, ct_bit_to_mask_u8, ct_bitset_dot_parity, ct_eq_u8_slice};
use crate::gf2m_ct::{
    gf2_136_mul_ct, gf_and_mask, gf_xor, tag_bits136_to_field_ct, Gf2mField, GfElem, GF_ZERO,
};
use crate::inkpool_rank_vole_sign::{
    check_single_pow_and_deltas, compute_u_tilde_ct, expand_leaves_and_vole_prover_ct,
    f2_mat_mul_tags136_public, grind_pow_and_deltas_4x, reconstruct_leaves_and_vole_verifier,
    transpose_public_packed_bits, xor_tag17, xor_tag17_masked, BTREE_DOMAIN,
};
use crate::shake256::{shake128_once, shake256_32, shake256_once, Shake256};

#[derive(Clone, Copy, Debug)]
pub struct ColloidVrfParams {
    pub name: &'static str,
    pub sk_m: usize,
    pub sk_n: usize,
    pub sk_k: usize,
    pub sk_r: usize,
    pub n_k_bits: usize,
    pub m2_units: usize,
    pub d2_degree: usize,
    pub w3_odd: usize,
    pub r_out_bits: usize,
    pub tau: usize,
    pub k_depth: usize,
    pub t_open: usize,
    pub w_grind: usize,
}

impl ColloidVrfParams {
    #[inline]
    pub const fn sk_k_chk(&self) -> usize {
        self.sk_n - self.sk_k
    }

    #[inline]
    pub const fn btree_leaves(&self) -> usize {
        self.tau * (1usize << self.k_depth)
    }

    #[inline]
    pub const fn sk_cf_bits(&self) -> usize {
        self.sk_r * self.sk_m
    }

    #[inline]
    pub const fn sk_rp_bits(&self) -> usize {
        self.sk_r * (self.sk_n - self.sk_r)
    }

    #[inline]
    pub const fn sk_wit_bits(&self) -> usize {
        self.sk_cf_bits() + self.sk_rp_bits()
    }

    #[inline]
    pub const fn n_pairs_per_unit(&self) -> usize {
        self.d2_degree / 2
    }

    #[inline]
    pub const fn n_inter_trits_per_unit(&self) -> usize {
        self.n_pairs_per_unit() - 2
    }

    #[inline]
    pub const fn unit_wit_bits(&self) -> usize {
        self.n_pairs_per_unit() + 2 * self.n_inter_trits_per_unit()
    }

    #[inline]
    pub const fn mod232_wit_bits(&self) -> usize {
        self.m2_units * self.unit_wit_bits()
    }

    #[inline]
    pub const fn wit_bits(&self) -> usize {
        self.sk_wit_bits() + self.n_k_bits + self.mod232_wit_bits()
    }

    #[inline]
    pub const fn wit_bytes(&self) -> usize {
        (self.wit_bits() + 7) / 8
    }

    #[inline]
    pub const fn wit_padded_bits(&self) -> usize {
        self.wit_bytes() * 8
    }

    #[inline]
    pub const fn pad_zero_bits(&self) -> usize {
        self.wit_padded_bits() - self.wit_bits()
    }

    #[inline]
    pub const fn ell_bytes(&self) -> usize {
        (self.wit_padded_bits() + 272) / 8
    }

    #[inline]
    pub const fn pk_bits(&self) -> usize {
        self.sk_k_chk() * self.sk_m
    }

    #[inline]
    pub const fn pk_bytes(&self) -> usize {
        (self.pk_bits() + 7) / 8
    }

    #[inline]
    pub const fn sk_bytes(&self) -> usize {
        64 + self.pk_bytes()
    }

    #[inline]
    pub const fn vrf_output_bytes(&self) -> usize {
        self.r_out_bits / 8
    }

    #[inline]
    pub const fn eq_per_unit(&self) -> usize {
        self.n_pairs_per_unit() + 3 * self.n_inter_trits_per_unit()
    }

    #[inline]
    pub const fn proof_bytes(&self) -> usize {
        16 + 4
            + 32
            + self.wit_bytes()
            + 17
            + 17
            + (self.tau - 1) * self.ell_bytes()
            + self.t_open * 16
            + self.tau * 32
    }
}

pub const COLLOID_VRF_TOY: ColloidVrfParams = ColloidVrfParams {
    name: "Colloid-VRF-Toy",
    sk_m: 17,
    sk_n: 22,
    sk_k: 7,
    sk_r: 3,
    n_k_bits: 64,
    m2_units: 32,
    d2_degree: 6,
    w3_odd: 17,
    r_out_bits: 64,
    tau: 6,
    k_depth: 4,
    t_open: 22,
    w_grind: 2,
};

/// RETIRED LEGACY PHASE 3 SQUARE PROFILE (`ZD-P5C-LRS-A3-SINGULAR` / `APP-P3-COLLOID-PROD-UNPATCHED`):
/// Square `256 x 256` `A_3` is singular w.p. ~71.1%, enabling polynomial-time left-nullspace key recovery.
/// Blocked by `ColloidVrf::new`; use `COLLOID_VRF_128_V2` (or `Rain256DM` in Phase 5.1/6).
#[deprecated(
    note = "RETIRED BY ZD-P5C-LRS-A3-SINGULAR: square 256x256 A_3 is 71.1% singular; use COLLOID_VRF_128_V2"
)]
pub const COLLOID_VRF_128: ColloidVrfParams = ColloidVrfParams {
    name: "Colloid-VRF-128",
    sk_m: 53,
    sk_n: 66,
    sk_k: 22,
    sk_r: 11,
    n_k_bits: 256,
    m2_units: 256,
    d2_degree: 10,
    w3_odd: 129,
    r_out_bits: 256,
    tau: 11,
    k_depth: 11,
    t_open: 107,
    w_grind: 8,
};

/// Versioned Rectangular Production Successor (`APP-P3-COLLOID-PROD-UNPATCHED` Remediation):
/// Widens `A_3(x)` from square `256 x 256` to rectangular `256 x 1024` (`w3_odd = 513`), eliminating
/// left-nullspace singularity (`Pr[rank < 256] < 2^{-768}` for uniform rows).
/// Note: overlapping 10-subsets of `u_1` make `(171/512)^81` an independence-model heuristic;
/// for new deployments, prefer `Rain256DM` (`inkpool_v5_rs::axis5c_privacy::Rain256DMTagEngine`).
pub const COLLOID_VRF_128_V2: ColloidVrfParams = ColloidVrfParams {
    name: "Colloid-VRF-128-v2",
    sk_m: 53,
    sk_n: 66,
    sk_k: 22,
    sk_r: 11,
    n_k_bits: 256,
    m2_units: 1024,
    d2_degree: 10,
    w3_odd: 513,
    r_out_bits: 256,
    tau: 11,
    k_depth: 11,
    t_open: 107,
    w_grind: 8,
};

/// Deterministic `U_2 * L * U_1` invertible binary matrix in `GL_{dim}(F_2)` (`dim <= 256`),
/// returning row-major packed bytes `(dim, (dim + 7) / 8)` matching Python `_sample_gl_f2_u2lu1` bit-for-bit!
fn sample_gl_f2_u2lu1_packed(domain_prefix: &[u8], seed: &[u8], dim: usize) -> (Vec<u8>, usize) {
    assert!(dim >= 1 && dim <= 256);
    let row_bytes = (dim + 7) / 8;
    let mut raw = vec![0u8; 3 * dim * row_bytes];
    shake128_once(&[b"ColloidVRF-GL|", domain_prefix, seed], &mut raw);

    let read_row = |r_idx: usize| -> [u64; 4] {
        let s = &raw[r_idx * row_bytes..(r_idx + 1) * row_bytes];
        let mut w = [0u64; 4];
        for c in 0..dim {
            let bit = ((s[c >> 3] >> (c & 7)) & 1) as u64;
            w[c >> 6] |= bit << (c & 63);
        }
        w
    };
    let get_b = |w: &[u64; 4], c: usize| -> u64 { (w[c >> 6] >> (c & 63)) & 1 };

    let mut u2 = vec![[0u64; 4]; dim];
    let mut l_m = vec![[0u64; 4]; dim];
    let mut u1 = vec![[0u64; 4]; dim];
    for r in 0..dim {
        let s_u2 = read_row(r);
        let s_l = read_row(dim + r);
        let s_u1 = read_row(2 * dim + r);
        for c in (r + 1)..dim {
            if get_b(&s_u2, c) != 0 {
                u2[r][c >> 6] |= 1u64 << (c & 63);
            }
            if get_b(&s_u1, c) != 0 {
                u1[r][c >> 6] |= 1u64 << (c & 63);
            }
        }
        for c in 0..r {
            if get_b(&s_l, c) != 0 {
                l_m[r][c >> 6] |= 1u64 << (c & 63);
            }
        }
        u2[r][r >> 6] |= 1u64 << (r & 63);
        l_m[r][r >> 6] |= 1u64 << (r & 63);
        u1[r][r >> 6] |= 1u64 << (r & 63);
    }

    let mut lu1 = vec![[0u64; 4]; dim];
    for r in 0..dim {
        let mut acc = [0u64; 4];
        for k in 0..dim {
            if get_b(&l_m[r], k) != 0 {
                for w in 0..4 {
                    acc[w] ^= u1[k][w];
                }
            }
        }
        lu1[r] = acc;
    }

    let mut out = vec![0u8; dim * row_bytes];
    for r in 0..dim {
        let mut acc = [0u64; 4];
        for k in 0..dim {
            if get_b(&u2[r], k) != 0 {
                for w in 0..4 {
                    acc[w] ^= lu1[k][w];
                }
            }
        }
        let dst = &mut out[r * row_bytes..(r + 1) * row_bytes];
        for c in 0..dim {
            let bit = ((acc[c >> 6] >> (c & 63)) & 1) as u8;
            dst[c >> 3] |= bit << (c & 7);
        }
    }
    (out, row_bytes)
}

/// Public partial Fisher-Yates distinct subset sampler matching Python `_sample_distinct_subsets_public` bit-for-bit!
fn sample_distinct_subsets_public(
    prefix: &[u8],
    seed: &[u8],
    count_rows: usize,
    n_pool: usize,
    subset_size: usize,
) -> Vec<usize> {
    let total_u32 = count_rows * subset_size;
    let mut raw = vec![0u8; 4 * total_u32];
    shake128_once(&[prefix, seed], &mut raw);

    let mut out = Vec::with_capacity(count_rows * subset_size);
    let mut perm: Vec<usize> = (0..n_pool).collect();
    let mut cur = 0usize;
    for _ in 0..count_rows {
        for (i, slot) in perm.iter_mut().enumerate() {
            *slot = i;
        }
        for i in 0..subset_size {
            let w = u32::from_le_bytes(raw[4 * cur..4 * (cur + 1)].try_into().unwrap()) as usize;
            cur += 1;
            let j = i + (w % (n_pool - i));
            perm.swap(i, j);
        }
        out.extend_from_slice(&perm[..subset_size]);
    }
    out
}

#[inline(always)]
fn mod3_add_bits_ct(a0: u8, a1: u8, b0: u8, b1: u8) -> (u8, u8) {
    let c0 = a0 ^ b0 ^ (a0 & b1) ^ (a1 & b0) ^ (a1 & b1);
    let c1 = a1 ^ b1 ^ (a0 & b0) ^ (a0 & b1) ^ (a1 & b0);
    (c0 & 1, c1 & 1)
}

struct PublicChallengeCircuit {
    mx_packed: Vec<u8>,
    mx_stride: usize,
    v_x: Vec<u8>,
    unit_idx: Vec<usize>,
    a3_packed: Vec<u8>,
    a3_stride: usize,
    a3_t_packed: Vec<u8>,
    a3_t_stride: usize,
    c3_packed: Vec<u8>,
    c3_stride: usize,
    c3_t_packed: Vec<u8>,
    c3_t_stride: usize,
}

pub struct ColloidVrf {
    pub params: ColloidVrfParams,
    pub sk_field: Gf2mField,
    h_crs_bin_packed: Vec<u8>,
    h_crs_stride: usize,
    h_crs_t_packed: Vec<u8>,
    h_crs_t_stride: usize,
    e_crs_packed: Vec<u8>,
    e_crs_stride: usize,
    e_crs_t_packed: Vec<u8>,
    e_crs_t_stride: usize,
}

impl ColloidVrf {
    /// Production constructor: rejects the retired vulnerable square `256 x 256` `COLLOID_VRF_128`
    /// profile (`ZD-P5C-LRS-A3-SINGULAR`). Use `COLLOID_VRF_128_V2` (256 x 1024) or `COLLOID_VRF_TOY`.
    pub fn new(params: ColloidVrfParams) -> Self {
        assert!(
            !(params.r_out_bits >= 128 && params.m2_units < 4 * params.r_out_bits),
            "RETIRED BY ZD-P5C-LRS-A3-SINGULAR: '{}' uses vulnerable {}x{} A_3; use COLLOID_VRF_128_V2 or new_retired_legacy_audit_only",
            params.name,
            params.r_out_bits,
            params.m2_units
        );
        Self::new_unchecked_internal(params)
    }

    /// Explicit opt-in constructor strictly for historical Phase 3 audit/parity replay of retired
    /// square `COLLOID_VRF_128`. Must NEVER be used in production.
    pub fn new_retired_legacy_audit_only(params: ColloidVrfParams) -> Self {
        Self::new_unchecked_internal(params)
    }

    fn new_unchecked_internal(params: ColloidVrfParams) -> Self {
        assert!(params.d2_degree == 6 || params.d2_degree == 10);
        let sk_field = Gf2mField::new(params.sk_m);
        let (m, n_tot, k_cols, k_chk) = (params.sk_m, params.sk_n, params.sk_k, params.sk_k_chk());
        let dom = params.name.as_bytes();

        let row_bytes = (k_cols * m + 7) / 8;
        let mut a_crs = Vec::with_capacity(k_chk);
        let mut rbuf = vec![0u8; row_bytes];
        for i in 0..k_chk {
            let ib = (i as u16).to_le_bytes();
            shake256_once(&[b"ColloidVRF-HCRS|", dom, &ib], &mut rbuf);
            a_crs.push(sk_field.unpack_bitstream_unchecked(&rbuf, k_cols));
        }

        let tot_e_bits = n_tot * m;
        let h_crs_stride = (tot_e_bits + 7) / 8;
        let mut h_crs_bin_packed = vec![0u8; (k_chk * m) * h_crs_stride];
        for i in 0..k_chk {
            for u in 0..m {
                let r_idx = i * m + u;
                let c_idx = i * m + u;
                h_crs_bin_packed[r_idx * h_crs_stride + (c_idx >> 3)] |= 1u8 << (c_idx & 7);
            }
            for j in 0..k_cols {
                let aij = a_crs[i][j];
                if aij == GF_ZERO {
                    continue;
                }
                let col_base = (k_chk + j) * m;
                for b in 0..m {
                    let mut unit = GF_ZERO;
                    unit[b >> 6] = 1u64 << (b & 63);
                    let pr = sk_field.mul_ct(aij, unit);
                    for u in 0..m {
                        if ((pr[u >> 6] >> (u & 63)) & 1) != 0 {
                            let r_idx = i * m + u;
                            let c_idx = col_base + b;
                            h_crs_bin_packed[r_idx * h_crs_stride + (c_idx >> 3)] |=
                                1u8 << (c_idx & 7);
                        }
                    }
                }
            }
        }
        let (h_crs_t_packed, h_crs_t_stride) = transpose_public_packed_bits(
            &h_crs_bin_packed,
            k_chk * m,
            h_crs_stride,
            tot_e_bits,
        );

        let nk = params.n_k_bits;
        let (left_gl, gl_stride) = sample_gl_f2_u2lu1_packed(b"ECRS-Left|", dom, nk);
        let rem_cols = tot_e_bits - nk;
        let rem_stride = (rem_cols + 7) / 8;
        let mut raw_rem = vec![0u8; nk * rem_stride];
        shake128_once(&[b"ColloidVRF-ECRS-Rem|", dom], &mut raw_rem);

        let e_crs_stride = (tot_e_bits + 7) / 8;
        let mut e_crs_packed = vec![0u8; nk * e_crs_stride];
        for r in 0..nk {
            for c in 0..nk {
                let bit = (left_gl[r * gl_stride + (c >> 3)] >> (c & 7)) & 1;
                e_crs_packed[r * e_crs_stride + (c >> 3)] |= bit << (c & 7);
            }
            for c in 0..rem_cols {
                let bit = (raw_rem[r * rem_stride + (c >> 3)] >> (c & 7)) & 1;
                let dst_c = nk + c;
                e_crs_packed[r * e_crs_stride + (dst_c >> 3)] |= bit << (dst_c & 7);
            }
        }
        let (e_crs_t_packed, e_crs_t_stride) =
            transpose_public_packed_bits(&e_crs_packed, nk, e_crs_stride, tot_e_bits);

        Self {
            params,
            sk_field,
            h_crs_bin_packed,
            h_crs_stride,
            h_crs_t_packed,
            h_crs_t_stride,
            e_crs_packed,
            e_crs_stride,
            e_crs_t_packed,
            e_crs_t_stride,
        }
    }

    fn matvec_packed_ct(
        mat_packed: &[u8],
        rows: usize,
        stride: usize,
        cols: usize,
        vec_bits: &[u8],
    ) -> Vec<u8> {
        let n_words = (stride + 7) / 8;
        let mut v_words = vec![0u64; n_words];
        for c in 0..cols {
            v_words[c >> 6] |= ((vec_bits[c] & 1) as u64) << (c & 63);
        }
        let mut r_words = vec![0u64; n_words];
        let mut out = vec![0u8; rows];
        for r in 0..rows {
            let r_slice = &mat_packed[r * stride..(r + 1) * stride];
            for (wi, chunk) in r_slice.chunks(8).enumerate() {
                let mut b = [0u8; 8];
                b[..chunk.len()].copy_from_slice(chunk);
                r_words[wi] = u64::from_le_bytes(b);
            }
            if (cols & 63) != 0 {
                r_words[cols >> 6] &= (1u64 << (cols & 63)) - 1;
            }
            out[r] = ct_bitset_dot_parity(&r_words, &v_words);
        }
        out
    }

    fn sample_master_secret_ct(
        &self,
        seed_w: &[u8; 32],
    ) -> (Vec<GfElem>, Vec<u8>, Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let (m, n_tot, r) = (p.sk_m, p.sk_n, p.sk_r);
        let cf = sample_dense_subspace_basis_ct(b"ColloidVRF-CF|", seed_w, m, r);
        let rp_len = r * (n_tot - r);
        let mut rp_raw = vec![0u8; (rp_len + 7) / 8];
        shake256_once(&[b"ColloidVRF-RP|", seed_w], &mut rp_raw);
        let mut rp_bits = vec![0u8; rp_len];
        for idx in 0..rp_len {
            rp_bits[idx] = (rp_raw[idx >> 3] >> (idx & 7)) & 1;
        }

        let mut e_elems = Vec::with_capacity(n_tot);
        e_elems.extend_from_slice(&cf);
        for j in 0..(n_tot - r) {
            let mut acc = GF_ZERO;
            for a in 0..r {
                let mask = ct_bit_to_mask_u64(rp_bits[a * (n_tot - r) + j] as u64);
                acc = gf_xor(acc, gf_and_mask(cf[a], mask));
            }
            e_elems.push(acc);
        }

        let mut e_bits = vec![0u8; n_tot * m];
        for idx in 0..n_tot {
            for u in 0..m {
                e_bits[idx * m + u] = ((e_elems[idx][u >> 6] >> (u & 63)) & 1) as u8;
            }
        }
        let k_bits = Self::matvec_packed_ct(
            &self.e_crs_packed,
            p.n_k_bits,
            self.e_crs_stride,
            n_tot * m,
            &e_bits,
        );
        (cf, rp_bits, e_bits, k_bits)
    }

    fn derive_public_circuit(&self, pk: &[u8], alpha: &[u8]) -> PublicChallengeCircuit {
        let p = &self.params;
        let x_seed = shake256_32(&[b"Colloid-VRF-In|", pk, alpha]);
        let (mx_packed, mx_stride) = sample_gl_f2_u2lu1_packed(b"Mx|", &x_seed, p.n_k_bits);

        let mut vx_raw = vec![0u8; (p.n_k_bits + 7) / 8];
        shake128_once(&[b"ColloidVRF-Vx|", &x_seed], &mut vx_raw);
        let mut v_x = vec![0u8; p.n_k_bits];
        for i in 0..p.n_k_bits {
            v_x[i] = (vx_raw[i >> 3] >> (i & 7)) & 1;
        }

        let unit_idx = sample_distinct_subsets_public(
            b"ColloidVRF-Idx|",
            &x_seed,
            p.m2_units,
            p.n_k_bits,
            p.d2_degree,
        );
        let a3_idx = sample_distinct_subsets_public(
            b"ColloidVRF-A3|",
            &x_seed,
            p.r_out_bits,
            p.m2_units,
            p.w3_odd,
        );
        let a3_stride = (p.m2_units + 7) / 8;
        let mut a3_packed = vec![0u8; p.r_out_bits * a3_stride];
        for r in 0..p.r_out_bits {
            for k in 0..p.w3_odd {
                let c = a3_idx[r * p.w3_odd + k];
                a3_packed[r * a3_stride + (c >> 3)] |= 1u8 << (c & 7);
            }
        }
        let (a3_t_packed, a3_t_stride) =
            transpose_public_packed_bits(&a3_packed, p.r_out_bits, a3_stride, p.m2_units);

        let c3_stride = (p.n_k_bits + 7) / 8;
        let mut c3_packed = vec![0u8; p.r_out_bits * c3_stride];
        shake128_once(&[b"ColloidVRF-C3|", &x_seed], &mut c3_packed);
        let (c3_t_packed, c3_t_stride) =
            transpose_public_packed_bits(&c3_packed, p.r_out_bits, c3_stride, p.n_k_bits);

        PublicChallengeCircuit {
            mx_packed,
            mx_stride,
            v_x,
            unit_idx,
            a3_packed,
            a3_stride,
            a3_t_packed,
            a3_t_stride,
            c3_packed,
            c3_stride,
            c3_t_packed,
            c3_t_stride,
        }
    }

    fn eval_mod232_and_witness_ct(
        &self,
        k_bits: &[u8],
        circ: &PublicChallengeCircuit,
    ) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let mut u1 = Self::matvec_packed_ct(
            &circ.mx_packed,
            p.n_k_bits,
            circ.mx_stride,
            p.n_k_bits,
            k_bits,
        );
        for i in 0..p.n_k_bits {
            u1[i] ^= circ.v_x[i];
        }

        let uw_stride = p.unit_wit_bits();
        let mut unit_wit = vec![0u8; p.m2_units * uw_stride];
        let mut z2_bits = vec![0u8; p.m2_units];

        for j in 0..p.m2_units {
            let idx_row = &circ.unit_idx[j * p.d2_degree..(j + 1) * p.d2_degree];
            let uw_dst = &mut unit_wit[j * uw_stride..(j + 1) * uw_stride];
            let n_pairs = p.n_pairs_per_unit();
            let mut tx = [0u8; 5];
            let mut pa = [0u8; 5];
            for q in 0..n_pairs {
                let b_ev = u1[idx_row[2 * q]];
                let b_od = u1[idx_row[2 * q + 1]];
                tx[q] = b_ev ^ b_od;
                pa[q] = b_ev & b_od;
                uw_dst[q] = pa[q];
            }

            if p.d2_degree == 10 {
                let (t12_0, t12_1) = mod3_add_bits_ct(tx[0], pa[0], tx[1], pa[1]);
                let (t34_0, t34_1) = mod3_add_bits_ct(tx[2], pa[2], tx[3], pa[3]);
                let (t1234_0, t1234_1) = mod3_add_bits_ct(t12_0, t12_1, t34_0, t34_1);
                let (z2, _) = mod3_add_bits_ct(t1234_0, t1234_1, tx[4], pa[4]);
                uw_dst[5] = t12_0;
                uw_dst[6] = t12_1;
                uw_dst[7] = t34_0;
                uw_dst[8] = t34_1;
                uw_dst[9] = t1234_0;
                uw_dst[10] = t1234_1;
                z2_bits[j] = z2;
            } else {
                let (t12_0, t12_1) = mod3_add_bits_ct(tx[0], pa[0], tx[1], pa[1]);
                let (z2, _) = mod3_add_bits_ct(t12_0, t12_1, tx[2], pa[2]);
                uw_dst[3] = t12_0;
                uw_dst[4] = t12_1;
                z2_bits[j] = z2;
            }
        }

        let a3_z2 = Self::matvec_packed_ct(
            &circ.a3_packed,
            p.r_out_bits,
            circ.a3_stride,
            p.m2_units,
            &z2_bits,
        );
        let c3_k = Self::matvec_packed_ct(
            &circ.c3_packed,
            p.r_out_bits,
            circ.c3_stride,
            p.n_k_bits,
            k_bits,
        );

        let mut y_bytes = vec![0u8; p.vrf_output_bytes()];
        for r in 0..p.r_out_bits {
            let bit = (a3_z2[r] ^ c3_k[r]) & 1;
            y_bytes[r >> 3] |= bit << (r & 7);
        }
        (y_bytes, u1, unit_wit)
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let raw = shake256_32(&[b"ColloidVRF-Seed|", seed]);
        let mut exp = [0u8; 64];
        shake256_once(&[b"ColloidVRF-KG|", &raw], &mut exp);
        let sk_master = &exp[0..32];
        let mut seed_w = [0u8; 32];
        seed_w.copy_from_slice(&exp[32..64]);

        let (_cf, _rp, e_bits, _k_bits) = self.sample_master_secret_ct(&seed_w);
        let pk_bits = Self::matvec_packed_ct(
            &self.h_crs_bin_packed,
            p.pk_bits(),
            self.h_crs_stride,
            p.sk_n * p.sk_m,
            &e_bits,
        );
        let mut pk_elems = vec![GF_ZERO; p.sk_k_chk()];
        for i in 0..p.sk_k_chk() {
            let mut el = GF_ZERO;
            for u in 0..p.sk_m {
                let bit = pk_bits[i * p.sk_m + u] as u64;
                el[u >> 6] |= bit << (u & 63);
            }
            pk_elems[i] = el;
        }
        let pk = self.sk_field.pack_bitstream(&pk_elems);
        debug_assert_eq!(pk.len(), p.pk_bytes());

        let mut sk = Vec::with_capacity(p.sk_bytes());
        sk.extend_from_slice(sk_master);
        sk.extend_from_slice(&seed_w);
        sk.extend_from_slice(&pk);
        (pk, sk)
    }

    pub fn eval_only_ct(&self, sk: &[u8], alpha: &[u8]) -> Vec<u8> {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes());
        let mut seed_w = [0u8; 32];
        seed_w.copy_from_slice(&sk[32..64]);
        let pk = &sk[64..];
        let (_cf, _rp, _eb, k_bits) = self.sample_master_secret_ct(&seed_w);
        let circ = self.derive_public_circuit(pk, alpha);
        let (y_bytes, _, _) = self.eval_mod232_and_witness_ct(&k_bits, &circ);
        y_bytes
    }

    pub fn prove_with_rand(&self, sk: &[u8], alpha: &[u8], opt_rand: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes());
        let sk_master = &sk[0..32];
        let mut seed_w = [0u8; 32];
        seed_w.copy_from_slice(&sk[32..64]);
        let pk = &sk[64..];

        let (cf, rp_bits, _eb, k_bits) = self.sample_master_secret_ct(&seed_w);
        let circ = self.derive_public_circuit(pk, alpha);
        let (y_bytes, u1_bits, unit_wit) = self.eval_mod232_and_witness_ct(&k_bits, &circ);

        let mut cf_bits = vec![0u8; p.sk_cf_bits()];
        for a in 0..p.sk_r {
            for u in 0..p.sk_m {
                cf_bits[a * p.sk_m + u] = ((cf[a][u >> 6] >> (u & 63)) & 1) as u8;
            }
        }

        let mut w_bytes = vec![0u8; p.wit_bytes()];
        let mut bit_cursor = 0usize;
        for slice in [&cf_bits[..], &rp_bits[..], &k_bits[..], &unit_wit[..]] {
            for &b in slice {
                w_bytes[bit_cursor >> 3] |= (b & 1) << (bit_cursor & 7);
                bit_cursor += 1;
            }
        }
        debug_assert_eq!(bit_cursor, p.wit_bits());

        let rnd = shake256_32(&[b"ColloidVRF-OptRand|", opt_rand]);
        let mut rho = [0u8; 48];
        shake256_once(
            &[b"ColloidVRF-Rand|", sk_master, pk, alpha, &y_bytes, &rnd],
            &mut rho,
        );
        let mut salt16 = [0u8; 16];
        let mut root_seed = [0u8; 16];
        salt16.copy_from_slice(&rho[0..16]);
        root_seed.copy_from_slice(&rho[16..32]);

        let n_leaves = p.btree_leaves();
        let tree = expand_complete_btree(BTREE_DOMAIN, &salt16, 0, &root_seed, n_leaves);
        let raw_leaves = &tree[n_leaves..2 * n_leaves];

        let (h_com, coms_all, u0_bytes, c_corrs, v_tags) = expand_leaves_and_vole_prover_ct(
            b"ColloidVRF-Com|",
            &salt16,
            raw_leaves,
            p.tau,
            p.k_depth,
            p.ell_bytes(),
        );

        let mut d_0 = vec![0u8; p.wit_bytes()];
        for i in 0..p.wit_bytes() {
            d_0[i] = w_bytes[i] ^ u0_bytes[i];
        }

        let h_1 = shake256_32(&[
            b"ColloidVRF-Ch1|",
            pk,
            alpha,
            &y_bytes,
            &salt16,
            &h_com,
            &d_0,
            &c_corrs,
        ]);

        let wp = p.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 136 * main_bytes];
        shake128_once(&[b"ColloidVRF-Hchk|", &h_1], &mut h_chk_raw);

        let n_qs_eqs = p.pk_bits()
            + p.n_k_bits
            + p.m2_units * p.eq_per_unit()
            + p.r_out_bits
            + p.pad_zero_bits();
        let mut chi_raw = vec![0u8; n_qs_eqs * 17];
        shake256_once(&[b"ColloidVRF-Chi|", &h_1], &mut chi_raw);
        let chi_all: Vec<[u8; 17]> = chi_raw
            .chunks_exact(17)
            .map(|c| c.try_into().unwrap())
            .collect();

        let mut u_chk_17 = [0u8; 17];
        let mut u_qs_17 = [0u8; 17];
        u_chk_17.copy_from_slice(&u0_bytes[p.wit_bytes()..p.wit_bytes() + 17]);
        u_qs_17.copy_from_slice(&u0_bytes[p.wit_bytes() + 17..p.wit_bytes() + 34]);
        let u_tilde = compute_u_tilde_ct(
            &h_chk_raw,
            main_len,
            &u0_bytes[..p.wit_bytes()],
            &u_chk_17,
            &u_qs_17,
        );

        let v_wit_padded = &v_tags[..wp];
        let v_chk = &v_tags[wp..wp + 136];
        let v_qs = &v_tags[wp + 136..];
        let mut v_main = Vec::with_capacity(main_len);
        v_main.extend_from_slice(v_wit_padded);
        v_main.extend_from_slice(v_qs);
        let mut v_tilde_chk =
            f2_mat_mul_tags136_public(&h_chk_raw, 136, main_bytes, main_len, &v_main);
        for i in 0..136 {
            xor_tag17(&mut v_tilde_chk[i], &v_chk[i]);
        }

        let u_star = u_qs_17;
        let v_star = tag_bits136_to_field_ct(v_qs);

        let (a0_tot, a1_tot) = self.prover_quicksilver_ct(
            &cf_bits,
            &rp_bits,
            &u1_bits,
            &unit_wit,
            v_wit_padded,
            &circ,
            &chi_all,
        );

        let mut a0_tilde = v_star;
        xor_tag17(&mut a0_tilde, &a0_tot);
        let mut a1_tilde = u_star;
        xor_tag17(&mut a1_tilde, &a1_tot);

        let mut hv_xof = Shake256::new();
        hv_xof.absorb(b"ColloidVRF-Hv|");
        for row in &v_tilde_chk {
            hv_xof.absorb(row);
        }
        hv_xof.absorb(&a0_tilde);
        let mut h_v = [0u8; 32];
        hv_xof.squeeze(&mut h_v);

        let c_2 = shake256_32(&[b"ColloidVRF-Ch2|", &h_1, &u_tilde, &a1_tilde, &h_v]);
        let (nonce, punctures, _delta_17, _cov_len) =
            grind_pow_and_deltas_4x(&c_2, p.tau, p.k_depth, p.w_grind, n_leaves, p.t_open);

        let cover = extract_complete_btree_cover(&tree, n_leaves, &punctures);
        let cover_bytes = pack_fixed_btree_cover(&cover, p.t_open);

        let mut proof = Vec::with_capacity(p.proof_bytes());
        proof.extend_from_slice(&salt16);
        proof.extend_from_slice(&nonce.to_le_bytes());
        proof.extend_from_slice(&c_2);
        proof.extend_from_slice(&d_0);
        proof.extend_from_slice(&u_tilde);
        proof.extend_from_slice(&a1_tilde);
        proof.extend_from_slice(&c_corrs);
        proof.extend_from_slice(&cover_bytes);
        for &pos in &punctures {
            proof.extend_from_slice(&coms_all[pos as usize]);
        }
        debug_assert_eq!(proof.len(), p.proof_bytes());
        (y_bytes, proof)
    }

    pub fn verify(&self, pk: &[u8], alpha: &[u8], y_bytes: &[u8], proof: &[u8]) -> bool {
        let p = &self.params;
        if pk.len() != p.pk_bytes()
            || y_bytes.len() != p.vrf_output_bytes()
            || proof.len() != p.proof_bytes()
        {
            return false;
        }
        let Some(pk_elems) = self.sk_field.unpack_bitstream_checked(pk, p.sk_k_chk()) else {
            return false;
        };
        let mut pk_bits = vec![0u8; p.pk_bits()];
        for i in 0..p.sk_k_chk() {
            for u in 0..p.sk_m {
                pk_bits[i * p.sk_m + u] = ((pk_elems[i][u >> 6] >> (u & 63)) & 1) as u8;
            }
        }
        let mut y_bits = vec![0u8; p.r_out_bits];
        for i in 0..p.r_out_bits {
            y_bits[i] = (y_bytes[i >> 3] >> (i & 7)) & 1;
        }

        let mut off = 0usize;
        let mut salt16 = [0u8; 16];
        salt16.copy_from_slice(&proof[off..off + 16]);
        off += 16;
        let nonce = u32::from_le_bytes(proof[off..off + 4].try_into().unwrap());
        off += 4;
        let mut c_2 = [0u8; 32];
        c_2.copy_from_slice(&proof[off..off + 32]);
        off += 32;
        let d_0 = &proof[off..off + p.wit_bytes()];
        off += p.wit_bytes();
        let mut u_tilde = [0u8; 17];
        u_tilde.copy_from_slice(&proof[off..off + 17]);
        off += 17;
        let mut a1_tilde = [0u8; 17];
        a1_tilde.copy_from_slice(&proof[off..off + 17]);
        off += 17;
        let c_corrs_len = (p.tau - 1) * p.ell_bytes();
        let c_corrs = &proof[off..off + c_corrs_len];
        off += c_corrs_len;
        let cover_raw = &proof[off..off + p.t_open * 16];
        off += p.t_open * 16;
        let unopened_coms_raw = &proof[off..];

        let n_leaves = p.btree_leaves();
        let Some((punctures, delta_17, expected_cov)) =
            check_single_pow_and_deltas(&c_2, nonce, p.tau, p.k_depth, p.w_grind, n_leaves, p.t_open)
        else {
            return false;
        };
        let Some(cover) = unpack_fixed_btree_cover(cover_raw, expected_cov, p.t_open) else {
            return false;
        };
        let Some(rec_leaves) =
            reconstruct_complete_btree_leaves(BTREE_DOMAIN, &salt16, 0, n_leaves, &punctures, &cover)
        else {
            return false;
        };

        let (h_com, q_raw) = reconstruct_leaves_and_vole_verifier(
            b"ColloidVRF-Com|",
            &salt16,
            &rec_leaves,
            unopened_coms_raw,
            &punctures,
            c_corrs,
            p.tau,
            p.k_depth,
            p.ell_bytes(),
        );

        let h_1 = shake256_32(&[
            b"ColloidVRF-Ch1|",
            pk,
            alpha,
            y_bytes,
            &salt16,
            &h_com,
            d_0,
            c_corrs,
        ]);

        let wp = p.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 136 * main_bytes];
        shake128_once(&[b"ColloidVRF-Hchk|", &h_1], &mut h_chk_raw);

        let n_qs_eqs = p.pk_bits()
            + p.n_k_bits
            + p.m2_units * p.eq_per_unit()
            + p.r_out_bits
            + p.pad_zero_bits();
        let mut chi_raw = vec![0u8; n_qs_eqs * 17];
        shake256_once(&[b"ColloidVRF-Chi|", &h_1], &mut chi_raw);
        let chi_all: Vec<[u8; 17]> = chi_raw
            .chunks_exact(17)
            .map(|c| c.try_into().unwrap())
            .collect();

        let q_raw_wit_padded = &q_raw[..wp];
        let q_chk = &q_raw[wp..wp + 136];
        let q_qs = &q_raw[wp + 136..];
        let mut q_raw_main = Vec::with_capacity(main_len);
        q_raw_main.extend_from_slice(q_raw_wit_padded);
        q_raw_main.extend_from_slice(q_qs);

        let mut v_tilde_chk_hat =
            f2_mat_mul_tags136_public(&h_chk_raw, 136, main_bytes, main_len, &q_raw_main);
        for r_i in 0..136 {
            xor_tag17(&mut v_tilde_chk_hat[r_i], &q_chk[r_i]);
            if ((u_tilde[r_i >> 3] >> (r_i & 7)) & 1) != 0 {
                xor_tag17(&mut v_tilde_chk_hat[r_i], &delta_17);
            }
        }

        let mut q_wit_padded = q_raw_wit_padded.to_vec();
        for b in 0..wp {
            if ((d_0[b >> 3] >> (b & 7)) & 1) != 0 {
                xor_tag17(&mut q_wit_padded[b], &delta_17);
            }
        }

        let circ = self.derive_public_circuit(pk, alpha);
        let b_rel = self.verifier_quicksilver(&q_wit_padded, &pk_bits, &y_bits, &circ, &chi_all, &delta_17);

        let q_star = tag_bits136_to_field_ct(q_qs);
        let mut a0_tilde_hat = q_star;
        xor_tag17(&mut a0_tilde_hat, &b_rel);
        xor_tag17(&mut a0_tilde_hat, &gf2_136_mul_ct(&a1_tilde, &delta_17));

        let mut hv_xof = Shake256::new();
        hv_xof.absorb(b"ColloidVRF-Hv|");
        for row in &v_tilde_chk_hat {
            hv_xof.absorb(row);
        }
        hv_xof.absorb(&a0_tilde_hat);
        let mut h_v_hat = [0u8; 32];
        hv_xof.squeeze(&mut h_v_hat);

        let c_2_hat = shake256_32(&[b"ColloidVRF-Ch2|", &h_1, &u_tilde, &a1_tilde, &h_v_hat]);
        ct_eq_u8_slice(&c_2, &c_2_hat) == 0xFF
    }

    #[allow(clippy::too_many_arguments)]
    fn prover_quicksilver_ct(
        &self,
        cf_bits: &[u8],
        rp_bits: &[u8],
        u1_bits: &[u8],
        unit_wit: &[u8],
        v_wit_padded: &[[u8; 17]],
        circ: &PublicChallengeCircuit,
        chi_all: &[[u8; 17]],
    ) -> ([u8; 17], [u8; 17]) {
        let p = &self.params;
        let (m, n_tot, r) = (p.sk_m, p.sk_n, p.sk_r);
        let eq_u = p.eq_per_unit();

        let mut c_off = 0usize;
        let chi_pk = &chi_all[c_off..c_off + p.pk_bits()];
        c_off += p.pk_bits();
        let chi_k = &chi_all[c_off..c_off + p.n_k_bits];
        c_off += p.n_k_bits;
        let chi_units = &chi_all[c_off..c_off + p.m2_units * eq_u];
        c_off += p.m2_units * eq_u;
        let chi_y = &chi_all[c_off..c_off + p.r_out_bits];
        c_off += p.r_out_bits;
        let chi_pad = &chi_all[c_off..];

        let mut w_off = 0usize;
        let v_cf = &v_wit_padded[w_off..w_off + p.sk_cf_bits()];
        w_off += p.sk_cf_bits();
        let v_rp = &v_wit_padded[w_off..w_off + p.sk_rp_bits()];
        w_off += p.sk_rp_bits();
        let v_k = &v_wit_padded[w_off..w_off + p.n_k_bits];
        w_off += p.n_k_bits;
        let v_uw = &v_wit_padded[w_off..w_off + p.mod232_wit_bits()];
        w_off += p.mod232_wit_bits();
        let v_pad = &v_wit_padded[w_off..];

        let mut a0_acc = [0u8; 17];
        let mut a1_acc = [0u8; 17];

        // 1. Combined `H_CRS * e_sk^T == pk` & `E_CRS * bits(e_sk) ^ k == 0`
        let tot_e_bits = n_tot * m;
        let mut chi_e = f2_mat_mul_tags136_public(
            &self.h_crs_t_packed,
            tot_e_bits,
            self.h_crs_t_stride,
            p.pk_bits(),
            chi_pk,
        );
        let chi_e_k = f2_mat_mul_tags136_public(
            &self.e_crs_t_packed,
            tot_e_bits,
            self.e_crs_t_stride,
            p.n_k_bits,
            chi_k,
        );
        for i in 0..tot_e_bits {
            xor_tag17(&mut chi_e[i], &chi_e_k[i]);
        }

        let chi_e_left = &chi_e[..r * m];
        let chi_e_right = &chi_e[r * m..];

        for i in 0..(r * m) {
            xor_tag17(&mut a1_acc, &gf2_136_mul_ct(&chi_e_left[i], &v_cf[i]));
        }
        for i in 0..p.n_k_bits {
            xor_tag17(&mut a1_acc, &gf2_136_mul_ct(&chi_k[i], &v_k[i]));
        }

        for a in 0..r {
            for j in 0..(n_tot - r) {
                let mut b_cf = [0u8; 17];
                let mut v_bcf = [0u8; 17];
                let ce_j = &chi_e_right[j * m..(j + 1) * m];
                for u in 0..m {
                    let cf_mask = ct_bit_to_mask_u8(cf_bits[a * m + u]);
                    xor_tag17_masked(&mut b_cf, &ce_j[u], cf_mask);
                    xor_tag17(&mut v_bcf, &gf2_136_mul_ct(&ce_j[u], &v_cf[a * m + u]));
                }
                let vrp_aj = v_rp[a * (n_tot - r) + j];
                let rp_mask = ct_bit_to_mask_u8(rp_bits[a * (n_tot - r) + j]);
                xor_tag17(&mut a0_acc, &gf2_136_mul_ct(&vrp_aj, &v_bcf));
                xor_tag17(&mut a1_acc, &gf2_136_mul_ct(&vrp_aj, &b_cf));
                xor_tag17_masked(&mut a1_acc, &v_bcf, rp_mask);
            }
        }

        // 2. Mod232 Carry-Save Units + Output `y`
        let v_u1 = f2_mat_mul_tags136_public(
            &circ.mx_packed,
            p.n_k_bits,
            circ.mx_stride,
            p.n_k_bits,
            v_k,
        );
        let chi_z2 = f2_mat_mul_tags136_public(
            &circ.a3_t_packed,
            p.m2_units,
            circ.a3_t_stride,
            p.r_out_bits,
            chi_y,
        );
        let chi_ck = f2_mat_mul_tags136_public(
            &circ.c3_t_packed,
            p.n_k_bits,
            circ.c3_t_stride,
            p.r_out_bits,
            chi_y,
        );
        for i in 0..p.n_k_bits {
            xor_tag17(&mut a1_acc, &gf2_136_mul_ct(&chi_ck[i], &v_k[i]));
        }

        let accum_gate_ct = |a0_b: u8,
                             v_a0: &[u8; 17],
                             a1_b: u8,
                             v_a1: &[u8; 17],
                             b0_b: u8,
                             v_b0: &[u8; 17],
                             b1_b: u8,
                             v_b1: &[u8; 17],
                             c0_b: u8,
                             v_c0: &[u8; 17],
                             c1_b: u8,
                             v_c1: &[u8; 17],
                             chi_3: &[[u8; 17]],
                             a0_dst: &mut [u8; 17],
                             a1_dst: &mut [u8; 17]| {
            let ma0 = ct_bit_to_mask_u8(a0_b);
            let ma1 = ct_bit_to_mask_u8(a1_b);
            let mb0 = ct_bit_to_mask_u8(b0_b);
            let mb1 = ct_bit_to_mask_u8(b1_b);
            let mc0 = ct_bit_to_mask_u8(c0_b);
            let mc1 = ct_bit_to_mask_u8(c1_b);

            let p_00 = gf2_136_mul_ct(v_a0, v_b0);
            let p_01 = gf2_136_mul_ct(v_a0, v_b1);
            let p_10 = gf2_136_mul_ct(v_a1, v_b0);
            let p_11 = gf2_136_mul_ct(v_a1, v_b1);

            // Eq 0
            let mut q0_a0 = p_01;
            xor_tag17(&mut q0_a0, &p_10);
            xor_tag17(&mut q0_a0, &p_11);
            let mut q0_a1 = *v_a0;
            xor_tag17(&mut q0_a1, v_b0);
            xor_tag17(&mut q0_a1, v_c0);
            xor_tag17_masked(&mut q0_a1, v_b1, ma0);
            xor_tag17_masked(&mut q0_a1, v_a0, mb1);
            xor_tag17_masked(&mut q0_a1, v_b0, ma1);
            xor_tag17_masked(&mut q0_a1, v_a1, mb0);
            xor_tag17_masked(&mut q0_a1, v_b1, ma1);
            xor_tag17_masked(&mut q0_a1, v_a1, mb1);

            // Eq 1
            let mut q1_a0 = p_00;
            xor_tag17(&mut q1_a0, &p_01);
            xor_tag17(&mut q1_a0, &p_10);
            let mut q1_a1 = *v_a1;
            xor_tag17(&mut q1_a1, v_b1);
            xor_tag17(&mut q1_a1, v_c1);
            xor_tag17_masked(&mut q1_a1, v_b0, ma0);
            xor_tag17_masked(&mut q1_a1, v_a0, mb0);
            xor_tag17_masked(&mut q1_a1, v_b1, ma0);
            xor_tag17_masked(&mut q1_a1, v_a0, mb1);
            xor_tag17_masked(&mut q1_a1, v_b0, ma1);
            xor_tag17_masked(&mut q1_a1, v_a1, mb0);

            // Eq 2: `c0 & c1 == 0`
            let q2_a0 = gf2_136_mul_ct(v_c0, v_c1);
            let mut q2_a1 = [0u8; 17];
            xor_tag17_masked(&mut q2_a1, v_c1, mc0);
            xor_tag17_masked(&mut q2_a1, v_c0, mc1);

            xor_tag17(a0_dst, &gf2_136_mul_ct(&chi_3[0], &q0_a0));
            xor_tag17(a0_dst, &gf2_136_mul_ct(&chi_3[1], &q1_a0));
            xor_tag17(a0_dst, &gf2_136_mul_ct(&chi_3[2], &q2_a0));

            xor_tag17(a1_dst, &gf2_136_mul_ct(&chi_3[0], &q0_a1));
            xor_tag17(a1_dst, &gf2_136_mul_ct(&chi_3[1], &q1_a1));
            xor_tag17(a1_dst, &gf2_136_mul_ct(&chi_3[2], &q2_a1));
        };

        let uw_stride = p.unit_wit_bits();
        let np_u = p.n_pairs_per_unit();
        for j in 0..p.m2_units {
            let idx_row = &circ.unit_idx[j * p.d2_degree..(j + 1) * p.d2_degree];
            let uw_j = &unit_wit[j * uw_stride..(j + 1) * uw_stride];
            let vuw_j = &v_uw[j * uw_stride..(j + 1) * uw_stride];
            let cu_j = &chi_units[j * eq_u..(j + 1) * eq_u];

            let mut tx = [0u8; 5];
            let mut v_tx = [[0u8; 17]; 5];
            let mut pa = [0u8; 5];
            let mut v_pa = [[0u8; 17]; 5];

            for q in 0..np_u {
                let i_ev = idx_row[2 * q];
                let i_od = idx_row[2 * q + 1];
                let b_ev = u1_bits[i_ev];
                let b_od = u1_bits[i_od];
                let v_bev = v_u1[i_ev];
                let v_bod = v_u1[i_od];

                tx[q] = b_ev ^ b_od;
                v_tx[q] = v_bev;
                xor_tag17(&mut v_tx[q], &v_bod);
                pa[q] = uw_j[q];
                v_pa[q] = vuw_j[q];

                // Pair-AND check `(b_ev & b_od) ^ pa == 0`
                let pa_a0 = gf2_136_mul_ct(&v_bev, &v_bod);
                let mut pa_a1 = v_pa[q];
                xor_tag17_masked(&mut pa_a1, &v_bod, ct_bit_to_mask_u8(b_ev));
                xor_tag17_masked(&mut pa_a1, &v_bev, ct_bit_to_mask_u8(b_od));
                xor_tag17(&mut a0_acc, &gf2_136_mul_ct(&cu_j[q], &pa_a0));
                xor_tag17(&mut a1_acc, &gf2_136_mul_ct(&cu_j[q], &pa_a1));
            }

            let (fin_a0, v_fin_a0, fin_a1, v_fin_a1, fin_b0, v_fin_b0, fin_b1, v_fin_b1) =
                if p.d2_degree == 10 {
                    let (t12_0, t12_1) = (uw_j[5], uw_j[6]);
                    let (t34_0, t34_1) = (uw_j[7], uw_j[8]);
                    let (t1234_0, t1234_1) = (uw_j[9], uw_j[10]);
                    let (vt12_0, vt12_1) = (vuw_j[5], vuw_j[6]);
                    let (vt34_0, vt34_1) = (vuw_j[7], vuw_j[8]);
                    let (vt1234_0, vt1234_1) = (vuw_j[9], vuw_j[10]);

                    accum_gate_ct(
                        tx[0], &v_tx[0], pa[0], &v_pa[0], tx[1], &v_tx[1], pa[1], &v_pa[1],
                        t12_0, &vt12_0, t12_1, &vt12_1, &cu_j[np_u..np_u + 3],
                        &mut a0_acc, &mut a1_acc,
                    );
                    accum_gate_ct(
                        tx[2], &v_tx[2], pa[2], &v_pa[2], tx[3], &v_tx[3], pa[3], &v_pa[3],
                        t34_0, &vt34_0, t34_1, &vt34_1, &cu_j[np_u + 3..np_u + 6],
                        &mut a0_acc, &mut a1_acc,
                    );
                    accum_gate_ct(
                        t12_0, &vt12_0, t12_1, &vt12_1, t34_0, &vt34_0, t34_1, &vt34_1,
                        t1234_0, &vt1234_0, t1234_1, &vt1234_1, &cu_j[np_u + 6..np_u + 9],
                        &mut a0_acc, &mut a1_acc,
                    );
                    (t1234_0, vt1234_0, t1234_1, vt1234_1, tx[4], v_tx[4], pa[4], v_pa[4])
                } else {
                    let (t12_0, t12_1) = (uw_j[3], uw_j[4]);
                    let (vt12_0, vt12_1) = (vuw_j[3], vuw_j[4]);
                    accum_gate_ct(
                        tx[0], &v_tx[0], pa[0], &v_pa[0], tx[1], &v_tx[1], pa[1], &v_pa[1],
                        t12_0, &vt12_0, t12_1, &vt12_1, &cu_j[np_u..np_u + 3],
                        &mut a0_acc, &mut a1_acc,
                    );
                    (t12_0, vt12_0, t12_1, vt12_1, tx[2], v_tx[2], pa[2], v_pa[2])
                };

            // Final degree-2 `z_{2, j}` substituted into `chi_z2[j]`
            let mut z2_a0 = gf2_136_mul_ct(&v_fin_a0, &v_fin_b1);
            xor_tag17(&mut z2_a0, &gf2_136_mul_ct(&v_fin_a1, &v_fin_b0));
            xor_tag17(&mut z2_a0, &gf2_136_mul_ct(&v_fin_a1, &v_fin_b1));

            let mut z2_a1 = v_fin_a0;
            xor_tag17(&mut z2_a1, &v_fin_b0);
            xor_tag17_masked(&mut z2_a1, &v_fin_b1, ct_bit_to_mask_u8(fin_a0));
            xor_tag17_masked(&mut z2_a1, &v_fin_a0, ct_bit_to_mask_u8(fin_b1));
            xor_tag17_masked(&mut z2_a1, &v_fin_b0, ct_bit_to_mask_u8(fin_a1));
            xor_tag17_masked(&mut z2_a1, &v_fin_a1, ct_bit_to_mask_u8(fin_b0));
            xor_tag17_masked(&mut z2_a1, &v_fin_b1, ct_bit_to_mask_u8(fin_a1));
            xor_tag17_masked(&mut z2_a1, &v_fin_a1, ct_bit_to_mask_u8(fin_b1));

            xor_tag17(&mut a0_acc, &gf2_136_mul_ct(&chi_z2[j], &z2_a0));
            xor_tag17(&mut a1_acc, &gf2_136_mul_ct(&chi_z2[j], &z2_a1));
        }

        for i in 0..p.pad_zero_bits() {
            xor_tag17(&mut a1_acc, &gf2_136_mul_ct(&chi_pad[i], &v_pad[i]));
        }

        (a0_acc, a1_acc)
    }

    fn verifier_quicksilver(
        &self,
        q_wit_padded: &[[u8; 17]],
        pk_bits: &[u8],
        y_bits: &[u8],
        circ: &PublicChallengeCircuit,
        chi_all: &[[u8; 17]],
        delta_17: &[u8; 17],
    ) -> [u8; 17] {
        let p = &self.params;
        let (m, n_tot, r) = (p.sk_m, p.sk_n, p.sk_r);
        let eq_u = p.eq_per_unit();
        let delta_sq = gf2_136_mul_ct(delta_17, delta_17);

        let mut c_off = 0usize;
        let chi_pk = &chi_all[c_off..c_off + p.pk_bits()];
        c_off += p.pk_bits();
        let chi_k = &chi_all[c_off..c_off + p.n_k_bits];
        c_off += p.n_k_bits;
        let chi_units = &chi_all[c_off..c_off + p.m2_units * eq_u];
        c_off += p.m2_units * eq_u;
        let chi_y = &chi_all[c_off..c_off + p.r_out_bits];
        c_off += p.r_out_bits;
        let chi_pad = &chi_all[c_off..];

        let mut w_off = 0usize;
        let q_cf = &q_wit_padded[w_off..w_off + p.sk_cf_bits()];
        w_off += p.sk_cf_bits();
        let q_rp = &q_wit_padded[w_off..w_off + p.sk_rp_bits()];
        w_off += p.sk_rp_bits();
        let q_k = &q_wit_padded[w_off..w_off + p.n_k_bits];
        w_off += p.n_k_bits;
        let q_uw = &q_wit_padded[w_off..w_off + p.mod232_wit_bits()];
        w_off += p.mod232_wit_bits();
        let q_pad = &q_wit_padded[w_off..];

        let mut quad_acc = [0u8; 17];
        let mut lin_acc = [0u8; 17];
        let mut const_acc = [0u8; 17];

        let tot_e_bits = n_tot * m;
        let mut chi_e = f2_mat_mul_tags136_public(
            &self.h_crs_t_packed,
            tot_e_bits,
            self.h_crs_t_stride,
            p.pk_bits(),
            chi_pk,
        );
        let chi_e_k = f2_mat_mul_tags136_public(
            &self.e_crs_t_packed,
            tot_e_bits,
            self.e_crs_t_stride,
            p.n_k_bits,
            chi_k,
        );
        for i in 0..tot_e_bits {
            xor_tag17(&mut chi_e[i], &chi_e_k[i]);
        }
        let chi_e_left = &chi_e[..r * m];
        let chi_e_right = &chi_e[r * m..];

        for i in 0..(r * m) {
            xor_tag17(&mut lin_acc, &gf2_136_mul_ct(&chi_e_left[i], &q_cf[i]));
        }
        for i in 0..p.n_k_bits {
            xor_tag17(&mut lin_acc, &gf2_136_mul_ct(&chi_k[i], &q_k[i]));
        }
        for i in 0..p.pk_bits() {
            if pk_bits[i] != 0 {
                xor_tag17(&mut const_acc, &chi_pk[i]);
            }
        }

        for a in 0..r {
            for j in 0..(n_tot - r) {
                let mut q_bcf = [0u8; 17];
                let ce_j = &chi_e_right[j * m..(j + 1) * m];
                for u in 0..m {
                    xor_tag17(&mut q_bcf, &gf2_136_mul_ct(&ce_j[u], &q_cf[a * m + u]));
                }
                xor_tag17(&mut quad_acc, &gf2_136_mul_ct(&q_rp[a * (n_tot - r) + j], &q_bcf));
            }
        }

        let mut q_u1 = f2_mat_mul_tags136_public(
            &circ.mx_packed,
            p.n_k_bits,
            circ.mx_stride,
            p.n_k_bits,
            q_k,
        );
        for i in 0..p.n_k_bits {
            if circ.v_x[i] != 0 {
                xor_tag17(&mut q_u1[i], delta_17);
            }
        }

        let chi_z2 = f2_mat_mul_tags136_public(
            &circ.a3_t_packed,
            p.m2_units,
            circ.a3_t_stride,
            p.r_out_bits,
            chi_y,
        );
        let chi_ck = f2_mat_mul_tags136_public(
            &circ.c3_t_packed,
            p.n_k_bits,
            circ.c3_t_stride,
            p.r_out_bits,
            chi_y,
        );
        for i in 0..p.n_k_bits {
            xor_tag17(&mut lin_acc, &gf2_136_mul_ct(&chi_ck[i], &q_k[i]));
        }
        for i in 0..p.r_out_bits {
            if y_bits[i] != 0 {
                xor_tag17(&mut const_acc, &chi_y[i]);
            }
        }

        let ver_gate = |q_a0: &[u8; 17],
                        q_a1: &[u8; 17],
                        q_b0: &[u8; 17],
                        q_b1: &[u8; 17],
                        q_c0: &[u8; 17],
                        q_c1: &[u8; 17],
                        chi_3: &[[u8; 17]],
                        q_dst: &mut [u8; 17],
                        l_dst: &mut [u8; 17]| {
            let p_00 = gf2_136_mul_ct(q_a0, q_b0);
            let p_01 = gf2_136_mul_ct(q_a0, q_b1);
            let p_10 = gf2_136_mul_ct(q_a1, q_b0);
            let p_11 = gf2_136_mul_ct(q_a1, q_b1);

            let mut q0_quad = p_01;
            xor_tag17(&mut q0_quad, &p_10);
            xor_tag17(&mut q0_quad, &p_11);
            let mut q0_lin = *q_a0;
            xor_tag17(&mut q0_lin, q_b0);
            xor_tag17(&mut q0_lin, q_c0);

            let mut q1_quad = p_00;
            xor_tag17(&mut q1_quad, &p_01);
            xor_tag17(&mut q1_quad, &p_10);
            let mut q1_lin = *q_a1;
            xor_tag17(&mut q1_lin, q_b1);
            xor_tag17(&mut q1_lin, q_c1);

            let q2_quad = gf2_136_mul_ct(q_c0, q_c1);

            xor_tag17(q_dst, &gf2_136_mul_ct(&chi_3[0], &q0_quad));
            xor_tag17(q_dst, &gf2_136_mul_ct(&chi_3[1], &q1_quad));
            xor_tag17(q_dst, &gf2_136_mul_ct(&chi_3[2], &q2_quad));

            xor_tag17(l_dst, &gf2_136_mul_ct(&chi_3[0], &q0_lin));
            xor_tag17(l_dst, &gf2_136_mul_ct(&chi_3[1], &q1_lin));
        };

        let uw_stride = p.unit_wit_bits();
        let np_u = p.n_pairs_per_unit();
        for j in 0..p.m2_units {
            let idx_row = &circ.unit_idx[j * p.d2_degree..(j + 1) * p.d2_degree];
            let quw_j = &q_uw[j * uw_stride..(j + 1) * uw_stride];
            let cu_j = &chi_units[j * eq_u..(j + 1) * eq_u];

            let mut q_tx = [[0u8; 17]; 5];
            let mut q_pa = [[0u8; 17]; 5];
            for q in 0..np_u {
                let q_bev = q_u1[idx_row[2 * q]];
                let q_bod = q_u1[idx_row[2 * q + 1]];
                q_tx[q] = q_bev;
                xor_tag17(&mut q_tx[q], &q_bod);
                q_pa[q] = quw_j[q];

                xor_tag17(
                    &mut quad_acc,
                    &gf2_136_mul_ct(&cu_j[q], &gf2_136_mul_ct(&q_bev, &q_bod)),
                );
                xor_tag17(&mut lin_acc, &gf2_136_mul_ct(&cu_j[q], &q_pa[q]));
            }

            let (q_fin_a0, q_fin_a1, q_fin_b0, q_fin_b1) = if p.d2_degree == 10 {
                let (qt12_0, qt12_1) = (quw_j[5], quw_j[6]);
                let (qt34_0, qt34_1) = (quw_j[7], quw_j[8]);
                let (qt1234_0, qt1234_1) = (quw_j[9], quw_j[10]);

                ver_gate(
                    &q_tx[0], &q_pa[0], &q_tx[1], &q_pa[1], &qt12_0, &qt12_1,
                    &cu_j[np_u..np_u + 3], &mut quad_acc, &mut lin_acc,
                );
                ver_gate(
                    &q_tx[2], &q_pa[2], &q_tx[3], &q_pa[3], &qt34_0, &qt34_1,
                    &cu_j[np_u + 3..np_u + 6], &mut quad_acc, &mut lin_acc,
                );
                ver_gate(
                    &qt12_0, &qt12_1, &qt34_0, &qt34_1, &qt1234_0, &qt1234_1,
                    &cu_j[np_u + 6..np_u + 9], &mut quad_acc, &mut lin_acc,
                );
                (qt1234_0, qt1234_1, q_tx[4], q_pa[4])
            } else {
                let (qt12_0, qt12_1) = (quw_j[3], quw_j[4]);
                ver_gate(
                    &q_tx[0], &q_pa[0], &q_tx[1], &q_pa[1], &qt12_0, &qt12_1,
                    &cu_j[np_u..np_u + 3], &mut quad_acc, &mut lin_acc,
                );
                (qt12_0, qt12_1, q_tx[2], q_pa[2])
            };

            let mut z2_quad = gf2_136_mul_ct(&q_fin_a0, &q_fin_b1);
            xor_tag17(&mut z2_quad, &gf2_136_mul_ct(&q_fin_a1, &q_fin_b0));
            xor_tag17(&mut z2_quad, &gf2_136_mul_ct(&q_fin_a1, &q_fin_b1));
            let mut z2_lin = q_fin_a0;
            xor_tag17(&mut z2_lin, &q_fin_b0);

            xor_tag17(&mut quad_acc, &gf2_136_mul_ct(&chi_z2[j], &z2_quad));
            xor_tag17(&mut lin_acc, &gf2_136_mul_ct(&chi_z2[j], &z2_lin));
        }

        for i in 0..p.pad_zero_bits() {
            xor_tag17(&mut lin_acc, &gf2_136_mul_ct(&chi_pad[i], &q_pad[i]));
        }

        let mut b_rel = quad_acc;
        xor_tag17(&mut b_rel, &gf2_136_mul_ct(delta_17, &lin_acc));
        xor_tag17(&mut b_rel, &gf2_136_mul_ct(&delta_sq, &const_acc));
        b_rel
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_colloid_vrf_toy_uniqueness_and_tamper() {
        let vrf = ColloidVrf::new(COLLOID_VRF_TOY);
        let (pk, sk) = vrf.keygen_with_seed(b"vrf-toy-kg");
        assert_eq!(pk.len(), 32);
        let alpha = b"vrf-alpha-challenge";
        let y_fast = vrf.eval_only_ct(&sk, alpha);
        let (y_out, proof) = vrf.prove_with_rand(&sk, alpha, b"vrf-opt-1");
        assert_eq!(y_fast, y_out);
        assert_eq!(y_out.len(), 8);
        assert_eq!(proof.len(), 1052);
        assert!(vrf.verify(&pk, alpha, &y_out, &proof));

        let mut bad_y = y_out.clone();
        bad_y[0] ^= 0x01;
        assert!(!vrf.verify(&pk, alpha, &bad_y, &proof));
    }

    #[test]
    #[should_panic(expected = "RETIRED BY ZD-P5C-LRS-A3-SINGULAR")]
    #[allow(deprecated)]
    fn test_retired_square_colloid_vrf_128_blocked_by_production_constructor() {
        let _ = ColloidVrf::new(COLLOID_VRF_128);
    }

    #[test]
    fn test_colloid_vrf_128_v2_rectangular_production_roundtrip_and_full_rank_a3() {
        let vrf = ColloidVrf::new(COLLOID_VRF_128_V2);
        let (pk, sk) = vrf.keygen_with_seed(b"vrf-128-v2-kg");
        assert_eq!(pk.len(), 292);
        let alpha = b"vrf-128-v2-alpha";
        let y_fast = vrf.eval_only_ct(&sk, alpha);
        let (y_out, proof) = vrf.prove_with_rand(&sk, alpha, b"vrf-128-v2-opt");
        assert_eq!(y_fast, y_out);
        assert_eq!(y_out.len(), 32);
        assert_eq!(proof.len(), COLLOID_VRF_128_V2.proof_bytes());
        assert!(vrf.verify(&pk, alpha, &y_out, &proof));
        // Bit-exact Python <-> Rust parity check against `phase3_paradigm/prototype/python/colloid_vrf.py`!
        let mut pk_h32 = [0u8; 32];
        shake256_once(&[&pk], &mut pk_h32);
        let mut prf_h32 = [0u8; 32];
        shake256_once(&[&proof], &mut prf_h32);
        let to_hex = |bs: &[u8]| -> String {
            bs.iter().map(|b| format!("{:02x}", b)).collect()
        };
        assert_eq!(
            to_hex(&pk_h32),
            "27d87b48495af6edf5659ee7506230f0284d3673685f6fb9dc723c7d5783d8c3"
        );
        assert_eq!(
            to_hex(&y_out),
            "f97f8a196728f810e06a44255ee0fb938223fb674aebf498c700dd3afacf136d"
        );
        assert_eq!(proof.len(), 19969);
        assert_eq!(
            to_hex(&prf_h32),
            "8bae02a291e91b9a4d27d199fe83679993a2f4ee0725acf3d74eb6d05792f6d0"
        );

        let mut bad_y = y_out.clone();
        bad_y[0] ^= 0x01;
        assert!(!vrf.verify(&pk, alpha, &bad_y, &proof));

        // Verify 16/16 live production `A_3` (`256 x 1024`) matrices have exact F_2 row-rank 256!
        for sc_i in 0..16u32 {
            let a_in = format!("vrf-v2-rank-scope-{}", sc_i);
            let circ = vrf.derive_public_circuit(&pk, a_in.as_bytes());
            assert_eq!(circ.a3_stride, 128);
            let mut rows: Vec<[u64; 16]> = Vec::with_capacity(256);
            for r in 0..256 {
                let mut words = [0u64; 16];
                for (w, dst) in words.iter_mut().enumerate() {
                    let off = r * 128 + w * 8;
                    *dst = u64::from_le_bytes(circ.a3_packed[off..off + 8].try_into().unwrap());
                }
                rows.push(words);
            }
            let mut piv = 0usize;
            for col in 0..1024 {
                let w = col >> 6;
                let b = col & 63;
                let Some(sel) = (piv..256).find(|&r| ((rows[r][w] >> b) & 1) != 0) else {
                    continue;
                };
                rows.swap(piv, sel);
                let prow = rows[piv];
                for row in &mut rows[(piv + 1)..256] {
                    if ((row[w] >> b) & 1) != 0 {
                        for (dst, src) in row.iter_mut().zip(prow.iter()) {
                            *dst ^= *src;
                        }
                    }
                }
                piv += 1;
                if piv == 256 {
                    break;
                }
            }
            assert_eq!(piv, 256, "COLLOID_VRF_128_V2 A_3 rank-deficient on scope {}", sc_i);
        }
    }
}
