//! Phase 5/6 Leg 2 (`Aliquot-Rank-v5`, `#![no_std]` + `alloc`):
//! Compressed Unstructured Prime-Degree MRD KEM with Independent Dense `F_2` Subspace (`U_2 L U_1`),
//! explicit constant-time `subspace_contains_one` & `bin_planes_full_rank` guards,
//! and 256-Way Bit-Sliced Karatsuba Kotter-Loidreau Gabidulin MRD Decoding (`DFR = 0`).

use alloc::vec;
use alloc::vec::Vec;

use crate::ct::{ct_barrier_u64, ct_bit_to_mask_u64};
use crate::gabidulin_bitsliced_ct::GabidulinBitSlicedCt;
use crate::gf_ct::{gf_and_mask, gf_xor, Gf2mField, GfElem, GF_ONE, GF_ZERO};
use crate::keccak_simd::ShortPrefix4x;
use crate::shake256::shake256_once;

#[derive(Clone, Copy, Debug)]
pub struct AliquotRankV5Params {
    pub name: &'static str,
    pub m: usize,
    pub n: usize,
    pub k: usize,
    pub d_a: usize,
    pub d_b: usize,
    pub d_2: usize,
    pub l_a: usize,
    pub l_b: usize,
    pub k_gab: usize,
    pub independent_f2: bool,
}

impl AliquotRankV5Params {
    #[inline]
    pub const fn n_gab(&self) -> usize {
        self.l_a * self.l_b
    }
    #[inline]
    pub const fn t_gab(&self) -> usize {
        (self.n_gab() - self.k_gab) / 2
    }
    #[inline]
    pub const fn b_bytes(&self) -> usize {
        (self.k * self.l_a * self.m).div_ceil(8)
    }
    #[inline]
    pub const fn u_bytes(&self) -> usize {
        (self.l_b * self.n * self.m).div_ceil(8)
    }
    #[inline]
    pub const fn v_bytes(&self) -> usize {
        (self.l_b * self.l_a * self.m).div_ceil(8)
    }
    #[inline]
    pub const fn pk_bytes(&self) -> usize {
        32 + self.b_bytes()
    }
    #[inline]
    pub const fn ct_bytes(&self) -> usize {
        self.u_bytes() + self.v_bytes()
    }
    #[inline]
    pub const fn mu_bits(&self) -> usize {
        let cap = self.k_gab * self.m;
        if cap < 256 { cap } else { 256 }
    }
}

pub const ALIQUOT_RANK_V5_TOY: AliquotRankV5Params = AliquotRankV5Params {
    name: "Aliquot-Rank-v5-Toy",
    m: 31,
    n: 12,
    k: 14,
    d_a: 2,
    d_b: 2,
    d_2: 2,
    l_a: 5,
    l_b: 6,
    k_gab: 9,
    independent_f2: true,
};

pub const ALIQUOT_RANK_V5_BAL_128: AliquotRankV5Params = AliquotRankV5Params {
    name: "Aliquot-Rank-v5-Bal-128",
    m: 151,
    n: 43,
    k: 44,
    d_a: 8,
    d_b: 8,
    d_2: 10,
    l_a: 10,
    l_b: 15,
    k_gab: 2,
    independent_f2: true,
};

pub const ALIQUOT_RANK_V7_BAL_LANE4: AliquotRankV5Params = AliquotRankV5Params {
    name: "Aliquot-Rank-v7-Bal-Lane4",
    m: 173,
    n: 44,
    k: 51,
    d_a: 9,
    d_b: 8,
    d_2: 11,
    l_a: 8,
    l_b: 21,
    k_gab: 2,
    independent_f2: true,
};

#[inline]
fn low_bits_mask(count: usize) -> GfElem {
    if count == 0 {
        GF_ZERO
    } else if count <= 64 {
        [if count == 64 { u64::MAX } else { (1u64 << count) - 1 }, 0, 0]
    } else if count <= 128 {
        [
            u64::MAX,
            if count == 128 { u64::MAX } else { (1u64 << (count - 64)) - 1 },
            0,
        ]
    } else {
        [
            u64::MAX,
            u64::MAX,
            if count == 192 { u64::MAX } else { (1u64 << (count - 128)) - 1 },
        ]
    }
}

#[inline(always)]
fn get_bit_le(buf: &[u8], bit_idx: usize) -> u64 {
    ((buf[bit_idx >> 3] >> (bit_idx & 7)) & 1) as u64
}

/// 100% branchless constant-time exact `F_2` full-rank predicate on `rows` (`<= 16` rows,
/// each packed into `GfElem = [u64; 3]` of `width <= 192` bits).
/// Returns `u64::MAX` iff `rank_{F_2}(rows) == rows.len()`, else `0`.
pub fn f2_rows_full_rank_ct(rows_in: &[GfElem], width: usize) -> u64 {
    assert!(rows_in.len() <= 16 && width <= 192);
    let r = rows_in.len();
    let mut rows = [GF_ZERO; 16];
    rows[..r].copy_from_slice(rows_in);
    let mut used = [0u64; 16];

    for col in 0..width {
        let word = col >> 6;
        let bit = col & 63;

        let mut found = 0u64;
        let mut piv_row = GF_ZERO;
        for i in 0..r {
            let b_mask = ct_bit_to_mask_u64((rows[i][word] >> bit) & 1);
            let take = (!used[i]) & b_mask & (!found);
            piv_row[0] ^= rows[i][0] & take;
            piv_row[1] ^= rows[i][1] & take;
            piv_row[2] ^= rows[i][2] & take;
            used[i] |= take;
            found |= take;
        }
        for i in 0..r {
            let b_mask = ct_bit_to_mask_u64((rows[i][word] >> bit) & 1);
            let elim = (!used[i]) & b_mask & found;
            rows[i][0] ^= piv_row[0] & elim;
            rows[i][1] ^= piv_row[1] & elim;
            rows[i][2] ^= piv_row[2] & elim;
        }
    }

    let mut all_used = u64::MAX;
    for &u in used.iter().take(r) {
        all_used &= u;
    }
    ct_barrier_u64(all_used)
}

/// Constant-time exact `F_2` Gaussian elimination check returning `true` iff
/// `1 in span_{F_2}(basis)` OR `basis` is not full `F_2`-rank!
/// Algebraically identical to `rank_{F_2}(basis || [1]) < basis.len() + 1`.
pub fn subspace_contains_one(basis: &[GfElem], m: usize) -> bool {
    assert!(basis.len() <= 15 && m <= 192);
    let mut aug = [GF_ZERO; 16];
    let d = basis.len();
    aug[..d].copy_from_slice(basis);
    aug[d] = GF_ONE;
    f2_rows_full_rank_ct(&aug[..d + 1], m) == 0
}

/// Constant-time exact `F_2` row-rank check verifying that a `(d, rows, cols)` packed binary
/// tensor (`raw_planes`, `d * n_coords` bits sequential little-endian) has full `F_2`-rank `d`!
pub fn bin_planes_full_rank(raw_planes: &[u8], d: usize, n_coords: usize) -> bool {
    assert!(d <= 16 && n_coords <= 192);
    assert!(raw_planes.len() * 8 >= d * n_coords);
    let mut rows = [GF_ZERO; 16];
    for (j, row_slot) in rows.iter_mut().enumerate().take(d) {
        let base = j * n_coords;
        let mut v = GF_ZERO;
        for idx in 0..n_coords {
            let bit = get_bit_le(raw_planes, base + idx);
            v[idx >> 6] |= bit << (idx & 63);
        }
        *row_slot = v;
    }
    f2_rows_full_rank_ct(&rows[..d], n_coords) == u64::MAX
}

/// 100% branchless, word-masked `U_2 * L * U_1` full-rank `dim`-dimensional `F_2`-subspace sampler.
pub fn sample_dense_subspace_basis_ct(
    domain_prefix: &[u8],
    seed: &[u8],
    m: usize,
    dim: usize,
) -> Vec<GfElem> {
    assert!(dim >= 1 && dim <= m && m <= 192);
    let row_bytes = m.div_ceil(8);
    let mut raw = vec![0u8; 3 * m * row_bytes];
    shake256_once(&[b"AliquotRank-U2LU1|", domain_prefix, seed], &mut raw);

    let full_mask = low_bits_mask(m);
    let read_row = |r_idx: usize| -> GfElem {
        let s = &raw[r_idx * row_bytes..(r_idx + 1) * row_bytes];
        let mut tmp = [0u8; 24];
        tmp[..row_bytes].copy_from_slice(s);
        [
            u64::from_le_bytes(tmp[0..8].try_into().unwrap()) & full_mask[0],
            u64::from_le_bytes(tmp[8..16].try_into().unwrap()) & full_mask[1],
            u64::from_le_bytes(tmp[16..24].try_into().unwrap()) & full_mask[2],
        ]
    };
    let set_diag = |w: &mut GfElem, r: usize| {
        w[r >> 6] |= 1u64 << (r & 63);
    };
    let get_bit = |w: &GfElem, pos: usize| -> u64 { (w[pos >> 6] >> (pos & 63)) & 1 };

    let mut u2 = vec![GF_ZERO; dim];
    for (r, slot) in u2.iter_mut().enumerate() {
        let src = read_row(r);
        let lo_incl = low_bits_mask(r + 1);
        let mut row = [
            src[0] & full_mask[0] & !lo_incl[0],
            src[1] & full_mask[1] & !lo_incl[1],
            src[2] & full_mask[2] & !lo_incl[2],
        ];
        set_diag(&mut row, r);
        *slot = row;
    }

    let mut l_mat = vec![GF_ZERO; m];
    for (r, slot) in l_mat.iter_mut().enumerate() {
        let src = read_row(m + r);
        let lo_strict = low_bits_mask(r);
        let mut row = [src[0] & lo_strict[0], src[1] & lo_strict[1], src[2] & lo_strict[2]];
        set_diag(&mut row, r);
        *slot = row;
    }

    let mut u1 = vec![GF_ZERO; m];
    for (r, slot) in u1.iter_mut().enumerate() {
        let src = read_row(2 * m + r);
        let lo_incl = low_bits_mask(r + 1);
        let mut row = [
            src[0] & full_mask[0] & !lo_incl[0],
            src[1] & full_mask[1] & !lo_incl[1],
            src[2] & full_mask[2] & !lo_incl[2],
        ];
        set_diag(&mut row, r);
        *slot = row;
    }

    let mut lu1 = vec![GF_ZERO; m];
    for r in 0..m {
        let lr = l_mat[r];
        let mut acc = u1[r];
        for (k, &u1_k) in u1.iter().enumerate().take(r) {
            let mask = ct_bit_to_mask_u64(get_bit(&lr, k));
            acc[0] ^= u1_k[0] & mask;
            acc[1] ^= u1_k[1] & mask;
            acc[2] ^= u1_k[2] & mask;
        }
        lu1[r] = acc;
    }

    let mut top_d = vec![GF_ZERO; dim];
    for a in 0..dim {
        let ua = u2[a];
        let mut acc = lu1[a];
        for (i, &lu1_i) in lu1.iter().enumerate().skip(a + 1) {
            let mask = ct_bit_to_mask_u64(get_bit(&ua, i));
            acc[0] ^= lu1_i[0] & mask;
            acc[1] ^= lu1_i[1] & mask;
            acc[2] ^= lu1_i[2] & mask;
        }
        top_d[a] = acc;
    }
    top_d
}

#[derive(Clone, Copy)]
struct MatDims {
    rows: usize,
    mid: usize,
    cols: usize,
}

struct BobSecrets {
    basis_b: Vec<GfElem>,
    basis_2: Vec<GfElem>,
    raw_r: Vec<u8>,
    raw_e1: Vec<u8>,
    raw_e2: Vec<u8>,
}

pub struct RankV5Core<const M: usize, const RED: u64> {
    pub params: AliquotRankV5Params,
    pub gab: GabidulinBitSlicedCt<M, RED>,
}

impl<const M: usize, const RED: u64> RankV5Core<M, RED> {
    pub fn new(params: AliquotRankV5Params) -> Self {
        assert_eq!(params.m, M);
        let gab = GabidulinBitSlicedCt::<M, RED>::new_canonical(params.n_gab(), params.k_gab);
        Self { params, gab }
    }

    pub fn validate_pk_spare_bits(&self, pk: &[u8]) -> bool {
        let p = &self.params;
        if pk.len() != p.pk_bytes() {
            return false;
        }
        Gf2mField::<M, RED>::unpack_bitstream_checked(&pk[32..], p.k * p.l_a).is_some()
    }

    pub fn expand_matrix_a(&self, seed_a: &[u8; 32]) -> Vec<GfElem> {
        let p = &self.params;
        let row_bytes = (p.n * M).div_ceil(8);
        let mut a_flat = vec![GF_ZERO; p.k * p.n];
        let pref = ShortPrefix4x::<136>::new(&[b"AliquotRankv5-MatA|", seed_a]);
        let mut r0 = vec![0u8; row_bytes];
        let mut r1 = vec![0u8; row_bytes];
        let mut r2 = vec![0u8; row_bytes];
        let mut r3 = vec![0u8; row_bytes];

        let mut i = 0usize;
        while i + 4 <= p.k {
            let i0 = (i as u16).to_le_bytes();
            let i1 = ((i + 1) as u16).to_le_bytes();
            let i2 = ((i + 2) as u16).to_le_bytes();
            let i3 = ((i + 3) as u16).to_le_bytes();
            pref.eval_4x([&i0, &i1, &i2, &i3], [&mut r0, &mut r1, &mut r2, &mut r3]);
            for (off, raw_r) in [&r0, &r1, &r2, &r3].into_iter().enumerate() {
                let unpacked = Gf2mField::<M, RED>::unpack_bitstream_unchecked(raw_r, p.n);
                a_flat[(i + off) * p.n..(i + off + 1) * p.n].copy_from_slice(&unpacked);
            }
            i += 4;
        }
        while i < p.k {
            let ib = (i as u16).to_le_bytes();
            shake256_once(&[b"AliquotRankv5-MatA|", seed_a, &ib], &mut r0);
            let unpacked = Gf2mField::<M, RED>::unpack_bitstream_unchecked(&r0, p.n);
            a_flat[i * p.n..(i + 1) * p.n].copy_from_slice(&unpacked);
            i += 1;
        }
        a_flat
    }

    /// Total, panic-free, strictly constant-time Alice secret sampler (`APP-P5B-RANK-SAMPLER-PANIC`).
    /// `U_2 L U_1` deterministically guarantees full `F_2`-rank `d_A`; rare `1 in F_A` preserves
    /// exact `DFR = 0` and is charged to the security reduction (`~2^{-139.195}` aggregate union).
    fn sample_alice_secrets(&self, seed_alice: &[u8; 32]) -> (Vec<GfElem>, Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let basis_a = sample_dense_subspace_basis_ct(b"V5AliceF|", seed_alice, M, p.d_a);
        let mut raw_x = vec![0u8; (p.d_a * p.n * p.l_a).div_ceil(8)];
        let mut raw_ea = vec![0u8; (p.d_a * p.k * p.l_a).div_ceil(8)];
        shake256_once(&[b"AliquotRankv5-X|", seed_alice], &mut raw_x);
        shake256_once(&[b"AliquotRankv5-EA|", seed_alice], &mut raw_ea);
        (basis_a, raw_x, raw_ea)
    }

    /// Total, panic-free, strictly constant-time Bob secret sampler (`APP-P5B-RANK-SAMPLER-PANIC`)
    /// safe for unconditional deterministic FO re-encryption on arbitrary inputs.
    fn sample_bob_secrets(&self, coins: &[u8; 32]) -> BobSecrets {
        let p = &self.params;
        let basis_b = sample_dense_subspace_basis_ct(b"V5BobFB|", coins, M, p.d_b);
        let basis_2 = if p.independent_f2 {
            sample_dense_subspace_basis_ct(b"V5BobF2|", coins, M, p.d_2)
        } else {
            basis_b.clone()
        };
        let d2_eff = if p.independent_f2 { p.d_2 } else { p.d_b };
        let mut raw_r = vec![0u8; (p.d_b * p.l_b * p.k).div_ceil(8)];
        let mut raw_e1 = vec![0u8; (p.d_b * p.l_b * p.n).div_ceil(8)];
        let mut raw_e2 = vec![0u8; (d2_eff * p.l_b * p.l_a).div_ceil(8)];
        shake256_once(&[b"AliquotRankv5-R|", coins], &mut raw_r);
        shake256_once(&[b"AliquotRankv5-E1|", coins], &mut raw_e1);
        shake256_once(&[b"AliquotRankv5-E2|", coins], &mut raw_e2);
        BobSecrets {
            basis_b,
            basis_2,
            raw_r,
            raw_e1,
            raw_e2,
        }
    }

    fn mat_mul_right_subspace_ct(
        &self,
        left_mat: &[GfElem],
        dims: MatDims,
        basis: &[GfElem],
        right_raw: &[u8],
        add_raw: Option<&[u8]>,
    ) -> Vec<GfElem> {
        let MatDims { rows, mid, cols } = dims;
        let mut out = vec![GF_ZERO; rows * cols];
        let r_plane_bits = mid * cols;
        let a_plane_bits = rows * cols;

        for (j, &basis_j) in basis.iter().enumerate() {
            let plan_bj = Gf2mField::<M, RED>::prepare_scalar(basis_j);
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
                    for (k_i, &l_elem) in l_row.iter().enumerate() {
                        let rb = get_bit_le(right_raw, r_base + k_i * cols + c_i);
                        let m = ct_bit_to_mask_u64(rb);
                        acc[0] ^= l_elem[0] & m;
                        acc[1] ^= l_elem[1] & m;
                        acc[2] ^= l_elem[2] & m;
                    }
                    let prod = Gf2mField::<M, RED>::mul_with_plan_ct(acc, &plan_bj);
                    out[r_i * cols + c_i] = gf_xor(out[r_i * cols + c_i], prod);
                }
            }
        }
        out
    }

    fn mat_mul_left_subspace_ct(
        &self,
        basis: &[GfElem],
        left_raw: &[u8],
        dims: MatDims,
        right_mat: &[GfElem],
        add_basis: &[GfElem],
        add_raw: &[u8],
    ) -> Vec<GfElem> {
        let MatDims { rows, mid, cols } = dims;
        let mut out = vec![GF_ZERO; rows * cols];
        let l_plane_bits = rows * mid;
        let a_plane_bits = rows * cols;
        let mut row_accs = vec![GF_ZERO; cols];

        for (j, &basis_j) in basis.iter().enumerate() {
            let plan_bj = Gf2mField::<M, RED>::prepare_scalar(basis_j);
            let l_base = j * l_plane_bits;
            for r_i in 0..rows {
                row_accs.fill(GF_ZERO);
                for k_i in 0..mid {
                    let lb = get_bit_le(left_raw, l_base + r_i * mid + k_i);
                    let mask = ct_bit_to_mask_u64(lb);
                    let r_row = &right_mat[k_i * cols..(k_i + 1) * cols];
                    for c_i in 0..cols {
                        row_accs[c_i][0] ^= r_row[c_i][0] & mask;
                        row_accs[c_i][1] ^= r_row[c_i][1] & mask;
                        row_accs[c_i][2] ^= r_row[c_i][2] & mask;
                    }
                }
                for c_i in 0..cols {
                    let prod = Gf2mField::<M, RED>::mul_with_plan_ct(row_accs[c_i], &plan_bj);
                    out[r_i * cols + c_i] = gf_xor(out[r_i * cols + c_i], prod);
                }
            }
        }

        for (j, &ab_j) in add_basis.iter().enumerate() {
            let a_base = j * a_plane_bits;
            for (idx, dst) in out.iter_mut().enumerate().take(a_plane_bits) {
                let ab = get_bit_le(add_raw, a_base + idx);
                let mask = ct_bit_to_mask_u64(ab);
                dst[0] ^= ab_j[0] & mask;
                dst[1] ^= ab_j[1] & mask;
                dst[2] ^= ab_j[2] & mask;
            }
        }
        out
    }

    fn encode_mu_to_gab_symbols(&self, mu32: &[u8; 32]) -> Vec<GfElem> {
        let p = &self.params;
        let mu_bits = p.mu_bits();
        let mut syms = vec![GF_ZERO; p.k_gab];
        for (j, slot) in syms.iter_mut().enumerate() {
            let mut el = GF_ZERO;
            for b in 0..M {
                let g_idx = j * M + b;
                if g_idx < mu_bits {
                    let bit = ((mu32[g_idx >> 3] >> (g_idx & 7)) & 1) as u64;
                    el[b >> 6] |= bit << (b & 63);
                }
            }
            *slot = el;
        }
        syms
    }

    fn decode_gab_symbols_to_mu(&self, syms: &[GfElem]) -> [u8; 32] {
        let p = &self.params;
        let mu_bits = p.mu_bits();
        let mut out = [0u8; 32];
        for (j, &sym_j) in syms.iter().enumerate().take(p.k_gab) {
            let el = Gf2mField::<M, RED>::mask_elem(sym_j);
            for b in 0..M {
                let g_idx = j * M + b;
                if g_idx < mu_bits {
                    let bit = ((el[b >> 6] >> (b & 63)) & 1) as u8;
                    out[g_idx >> 3] |= bit << (g_idx & 7);
                }
            }
        }
        out
    }

    pub fn pke_keygen_ct(&self, seed_a: &[u8; 32], seed_alice: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let a_mat = self.expand_matrix_a(seed_a);
        let (basis_a, raw_x, raw_ea) = self.sample_alice_secrets(seed_alice);
        let b_flat = self.mat_mul_right_subspace_ct(
            &a_mat,
            MatDims { rows: p.k, mid: p.n, cols: p.l_a },
            &basis_a,
            &raw_x,
            Some(&raw_ea),
        );
        let mut pk = Vec::with_capacity(p.pk_bytes());
        pk.extend_from_slice(seed_a);
        pk.extend_from_slice(&Gf2mField::<M, RED>::pack_bitstream(&b_flat));
        debug_assert_eq!(pk.len(), p.pk_bytes());
        pk
    }

    pub fn pke_encrypt_ct(&self, pk: &[u8], mu32: &[u8; 32], coins: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        let mut seed_a = [0u8; 32];
        seed_a.copy_from_slice(&pk[0..32]);
        let b_flat = Gf2mField::<M, RED>::unpack_bitstream_unchecked(&pk[32..], p.k * p.l_a);
        let a_mat = self.expand_matrix_a(&seed_a);
        let BobSecrets {
            basis_b,
            basis_2,
            raw_r,
            raw_e1,
            raw_e2,
        } = self.sample_bob_secrets(coins);

        let u_flat = self.mat_mul_left_subspace_ct(
            &basis_b,
            &raw_r,
            MatDims { rows: p.l_b, mid: p.k, cols: p.n },
            &a_mat,
            &basis_b,
            &raw_e1,
        );
        let mut v_flat = self.mat_mul_left_subspace_ct(
            &basis_b,
            &raw_r,
            MatDims { rows: p.l_b, mid: p.k, cols: p.l_a },
            &b_flat,
            &basis_2,
            &raw_e2,
        );

        let mu_syms = self.encode_mu_to_gab_symbols(mu32);
        let gab_cw = self.gab.encode_ct(&mu_syms);
        for (vf, &gc) in v_flat.iter_mut().zip(gab_cw.iter()) {
            *vf = gf_xor(*vf, gc);
        }

        let mut ct = Gf2mField::<M, RED>::pack_bitstream(&u_flat);
        ct.extend_from_slice(&Gf2mField::<M, RED>::pack_bitstream(&v_flat));
        debug_assert_eq!(ct.len(), p.ct_bytes());
        ct
    }

    pub fn pke_decrypt_ct(&self, seed_alice: &[u8; 32], ct: &[u8]) -> [u8; 32] {
        let p = &self.params;
        let u_flat = Gf2mField::<M, RED>::unpack_bitstream_unchecked(&ct[..p.u_bytes()], p.l_b * p.n);
        let v_flat = Gf2mField::<M, RED>::unpack_bitstream_unchecked(&ct[p.u_bytes()..], p.l_b * p.l_a);
        let (basis_a, raw_x, _) = self.sample_alice_secrets(seed_alice);
        let ux_flat = self.mat_mul_right_subspace_ct(
            &u_flat,
            MatDims { rows: p.l_b, mid: p.n, cols: p.l_a },
            &basis_a,
            &raw_x,
            None,
        );
        let d_vec: Vec<GfElem> = v_flat
            .iter()
            .zip(ux_flat.iter())
            .map(|(&v, &ux)| gf_xor(v, ux))
            .collect();
        let dec_syms = self.gab.decode_ct(&d_vec);
        self.decode_gab_symbols_to_mu(&dec_syms)
    }
}

pub enum AliquotRankV5Kem {
    M31(RankV5Core<31, 0x9>),
    M151(RankV5Core<151, 0x9>),
    M173(RankV5Core<173, 0x125>),
}

impl AliquotRankV5Kem {
    pub fn new(params: AliquotRankV5Params) -> Self {
        match params.m {
            31 => Self::M31(RankV5Core::<31, 0x9>::new(params)),
            151 => Self::M151(RankV5Core::<151, 0x9>::new(params)),
            173 => Self::M173(RankV5Core::<173, 0x125>::new(params)),
            _ => panic!("Unsupported Rank degree m={}", params.m),
        }
    }

    pub fn validate_pk_spare_bits(&self, pk: &[u8]) -> bool {
        match self {
            Self::M31(c) => c.validate_pk_spare_bits(pk),
            Self::M151(c) => c.validate_pk_spare_bits(pk),
            Self::M173(c) => c.validate_pk_spare_bits(pk),
        }
    }

    pub fn pke_keygen_ct(&self, seed_a: &[u8; 32], seed_alice: &[u8; 32]) -> Vec<u8> {
        match self {
            Self::M31(c) => c.pke_keygen_ct(seed_a, seed_alice),
            Self::M151(c) => c.pke_keygen_ct(seed_a, seed_alice),
            Self::M173(c) => c.pke_keygen_ct(seed_a, seed_alice),
        }
    }

    pub fn pke_encrypt_ct(&self, pk: &[u8], mu32: &[u8; 32], coins: &[u8; 32]) -> Vec<u8> {
        match self {
            Self::M31(c) => c.pke_encrypt_ct(pk, mu32, coins),
            Self::M151(c) => c.pke_encrypt_ct(pk, mu32, coins),
            Self::M173(c) => c.pke_encrypt_ct(pk, mu32, coins),
        }
    }

    pub fn pke_decrypt_ct(&self, seed_alice: &[u8; 32], ct: &[u8]) -> [u8; 32] {
        match self {
            Self::M31(c) => c.pke_decrypt_ct(seed_alice, ct),
            Self::M151(c) => c.pke_decrypt_ct(seed_alice, ct),
            Self::M173(c) => c.pke_decrypt_ct(seed_alice, ct),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_subspace_contains_one_and_bin_planes_full_rank_guards() {
        // Basis not containing 1: {2, 4, 8}
        assert!(!subspace_contains_one(&[[2, 0, 0], [4, 0, 0], [8, 0, 0]], 31));
        // Basis containing 1 via linear combination: {3, 6, 4} -> 3 ^ 6 ^ 4 = 1!
        assert!(subspace_contains_one(&[[3, 0, 0], [6, 0, 0], [4, 0, 0]], 31));
        // Rank-deficient basis without 1: {2, 4, 6} -> 2 ^ 4 = 6
        assert!(subspace_contains_one(&[[2, 0, 0], [4, 0, 0], [6, 0, 0]], 31));

        // 3 independent planes of 8 coords each: 0x01, 0x02, 0x04 -> full rank
        assert!(bin_planes_full_rank(&[0x01, 0x02, 0x04], 3, 8));
        // Dependent 3rd plane: 0x01 ^ 0x02 = 0x03 -> rank deficient
        assert!(!bin_planes_full_rank(&[0x01, 0x02, 0x03], 3, 8));
    }

    #[test]
    fn test_rank_v5_roundtrip_with_guards() {
        assert_eq!(ALIQUOT_RANK_V7_BAL_LANE4.n_gab(), 168);
        assert_eq!(ALIQUOT_RANK_V7_BAL_LANE4.t_gab(), 83);
        assert_eq!(ALIQUOT_RANK_V7_BAL_LANE4.pk_bytes(), 8855);
        assert_eq!(ALIQUOT_RANK_V7_BAL_LANE4.ct_bytes(), 23615);
        for rp in [
            ALIQUOT_RANK_V5_TOY,
            ALIQUOT_RANK_V5_BAL_128,
            ALIQUOT_RANK_V7_BAL_LANE4,
        ] {
            let kem = AliquotRankV5Kem::new(rp);
            let pk = kem.pke_keygen_ct(&[0x44u8; 32], &[0x55u8; 32]);
            assert_eq!(pk.len(), rp.pk_bytes());
            assert!(kem.validate_pk_spare_bits(&pk));
            let mu = [0x7Au8; 32];
            let ct = kem.pke_encrypt_ct(&pk, &mu, &[0x66u8; 32]);
            assert_eq!(ct.len(), rp.ct_bytes());
            assert_eq!(kem.pke_decrypt_ct(&[0x55u8; 32], &ct), mu);
        }
    }
}
