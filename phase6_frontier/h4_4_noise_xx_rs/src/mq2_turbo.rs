//! Post-5.1 Hardened `InkPool-v5-MQ2-Turbo-128` (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`):
//!   - `PK = 53 B`, `SK = 149 B`, `Sig = 2,772 B`
//!   - Zero lattices, zero rings, zero trapdoors, zero rejection aborts
//!   - Hardened `144-bit H_chk` (`18 B`) + `GF(2^136)` QuickSilver (`17 B`) + deterministic spare-bit checks
//!   - 100% bit-exact parity with `phase5_horizon/analysis/axis5a_sig_design.py::Axis5ASign(INKPOOL_V5_MQ2_TURBO_128)`.

use alloc::vec;
use alloc::vec::Vec;

use crate::btree_ggm::{
    count_complete_btree_cover, expand_complete_btree, extract_complete_btree_cover,
    pack_fixed_btree_cover, reconstruct_complete_btree_leaves, unpack_fixed_btree_cover, Seed16,
    BTREE_V5_DOMAIN,
};
use crate::ct::{ct_bit_to_mask_u8, ct_eq_u8_slice};
use crate::gf_ct::{
    gf136_mul_active_ct, gf136_mul_ct, tag_bits136_to_gf136_ct, Gf136, GF136_ZERO,
};
use crate::keccak_simd::ShortPrefix4x;
use crate::shake256::{shake128_once, shake256_32, shake256_once, Shake256};

#[derive(Clone, Copy, Debug)]
pub struct Mq2TurboParams {
    name: &'static str,
    m_dim: usize,
    n_dim: usize,
    tau: usize,
    k_depths: [usize; 16],
    t_open: usize,
    w_grind: usize,
}

impl Mq2TurboParams {
    #[inline]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    #[inline]
    pub const fn m_dim(&self) -> usize {
        self.m_dim
    }

    #[inline]
    pub const fn n_dim(&self) -> usize {
        self.n_dim
    }

    #[inline]
    pub const fn tau(&self) -> usize {
        self.tau
    }

    #[inline]
    pub const fn t_open(&self) -> usize {
        self.t_open
    }

    #[inline]
    pub const fn w_grind(&self) -> usize {
        self.w_grind
    }

    pub fn validate(&self) {
        assert!(self.tau >= 1 && self.tau <= self.k_depths.len(), "tau out of bounds");
        assert!(self.m_dim >= 1 && self.n_dim >= 2, "invalid MQ2 dimensions");
        assert!(self.w_grind <= 32, "w_grind exceeds 32 bits");
        assert!(self.t_open >= 1, "t_open must be >= 1");
        let k_lo = self.k_lo();
        let k_hi = self.k_hi();
        assert!(k_lo >= 1 && k_hi <= 20 && k_hi <= k_lo + 1, "invalid k_depths");
    }

    #[inline]
    pub fn k_slice(&self) -> &[usize] {
        &self.k_depths[..self.tau]
    }

    #[inline]
    pub fn b_chal_bits(&self) -> usize {
        self.k_slice().iter().sum()
    }

    #[inline]
    pub fn total_leaves(&self) -> usize {
        self.k_slice().iter().map(|&k| 1usize << k).sum()
    }

    #[inline]
    pub fn k_lo(&self) -> usize {
        *self.k_slice().iter().min().unwrap()
    }

    #[inline]
    pub fn k_hi(&self) -> usize {
        *self.k_slice().iter().max().unwrap()
    }

    #[inline]
    pub fn leaf_pos(&self, rep_e: usize, vat_d: usize) -> usize {
        let k_lo = self.k_lo();
        let k_hi = self.k_hi();
        let n_lo = 1usize << k_lo;
        if k_lo == k_hi || vat_d < n_lo {
            return vat_d * self.tau + rep_e;
        }
        let mut hi_idx = 0usize;
        let mut hi_cnt = 0usize;
        for e in 0..self.tau {
            if self.k_depths[e] == k_hi {
                if e == rep_e {
                    hi_idx = hi_cnt;
                }
                hi_cnt += 1;
            }
        }
        n_lo * self.tau + (vat_d - n_lo) * hi_cnt + hi_idx
    }

    #[inline]
    pub const fn wit_bits(&self) -> usize {
        self.n_dim
    }

    #[inline]
    pub const fn wit_bytes(&self) -> usize {
        self.n_dim.div_ceil(8)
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
    pub const fn syn_bits(&self) -> usize {
        self.m_dim
    }

    #[inline]
    pub const fn syn_bytes(&self) -> usize {
        self.m_dim.div_ceil(8)
    }

    /// Post-5.1 hardened: `wit_padded_bits + 144 (H_chk) + 136 (GF(2^136) QS)` = `wit_padded_bits + 280`.
    #[inline]
    pub const fn ell_vole(&self) -> usize {
        self.wit_padded_bits() + 280
    }

    #[inline]
    pub const fn ell_bytes(&self) -> usize {
        self.ell_vole() / 8
    }

    #[inline]
    pub const fn pk_bytes(&self) -> usize {
        32 + self.syn_bytes()
    }

    #[inline]
    pub const fn sk_bytes(&self) -> usize {
        96 + self.pk_bytes()
    }

    /// `salt(16) + nonce(4) + c_2(32) + d_0(wit_bytes) + u_tilde(18) + a1(17) + c_corrs((tau-1)*ell_bytes) + cover(t_open*16) + coms(tau*32)`
    #[inline]
    pub const fn sig_bytes(&self) -> usize {
        16 + 4
            + 32
            + self.wit_bytes()
            + 18
            + 17
            + (self.tau - 1) * self.ell_bytes()
            + self.t_open * 16
            + self.tau * 32
    }
}

pub const INKPOOL_V5_MQ2_BTREE_TOY: Mq2TurboParams = Mq2TurboParams {
    name: "InkPool-v5-MQ2-BTree-Toy",
    m_dim: 40,
    n_dim: 40,
    tau: 6,
    k_depths: [5, 5, 5, 5, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 25,
    w_grind: 3,
};

pub const INKPOOL_V5_MQ2_TURBO_128: Mq2TurboParams = Mq2TurboParams {
    name: "InkPool-v5-MQ2-Turbo-128",
    m_dim: 168,
    n_dim: 168,
    tau: 12,
    k_depths: [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0],
    t_open: 104,
    w_grind: 9,
};

/// Constant-time PUBLIC packed binary matrix `h_packed (rows x cols)` times `tags[0..cols]` (`Gf136`).
/// Uses 8-bit PUBLIC byte-table indexing (zero secret indexing!).
pub fn f2_mat_mul_gf136_public(
    h_packed: &[u8],
    rows: usize,
    row_stride_bytes: usize,
    cols: usize,
    tags: &[Gf136],
) -> Vec<Gf136> {
    assert_eq!(tags.len(), cols);
    let mut out = vec![GF136_ZERO; rows];
    if rows == 0 || cols == 0 {
        return out;
    }
    let mut tab = [GF136_ZERO; 256];
    let mut c = 0usize;
    while c + 8 <= cols {
        tab[0] = GF136_ZERO;
        for bit in 0..8 {
            let step = 1usize << bit;
            let tv = tags[c + bit];
            for prev in 0..step {
                tab[step + prev] = tab[prev].xor(tv);
            }
        }
        let byte_idx = c >> 3;
        for r in 0..rows {
            let b = h_packed[r * row_stride_bytes + byte_idx] as usize;
            out[r] = out[r].xor(tab[b]);
        }
        c += 8;
    }
    while c < cols {
        let tc = tags[c];
        let byte_idx = c >> 3;
        let bit_idx = c & 7;
        for r in 0..rows {
            if ((h_packed[r * row_stride_bytes + byte_idx] >> bit_idx) & 1) != 0 {
                out[r] = out[r].xor(tc);
            }
        }
        c += 1;
    }
    out
}

/// Constant-time 144-bit (`18 B`) consistency check vector `u_tilde = H_chk * u_main ^ u_chk`.
fn compute_u_tilde_144_ct(
    h_chk_raw: &[u8],
    main_bytes: usize,
    u_main_bytes: &[u8],
    u_chk_bytes: &[u8],
) -> [u8; 18] {
    assert_eq!(u_main_bytes.len(), main_bytes);
    assert_eq!(u_chk_bytes.len(), 18);
    let mut out = [0u8; 18];
    for row in 0..144 {
        let h_row = &h_chk_raw[row * main_bytes..(row + 1) * main_bytes];
        let mut parity = 0u32;
        for j in 0..main_bytes {
            parity ^= (h_row[j] & u_main_bytes[j]).count_ones();
        }
        let u_chk_bit = ((u_chk_bytes[row >> 3] >> (row & 7)) & 1) as u32;
        let bit = ((parity ^ u_chk_bit) & 1) as u8;
        out[row >> 3] |= bit << (row & 7);
    }
    out
}

struct GrindMatch136 {
    deltas: Vec<usize>,
    punctures: Vec<u32>,
    z_d: Gf136,
    cov_len: usize,
}

#[inline]
fn extract_bits_le(buf: &[u8], bit_off: usize, width: usize) -> usize {
    let mut val = 0usize;
    for b in 0..width {
        let idx = bit_off + b;
        let bit = ((buf[idx >> 3] >> (idx & 7)) & 1) as usize;
        val |= bit << b;
    }
    val
}

fn check_grind_digest_mq2(p: &Mq2TurboParams, dig: &[u8]) -> Option<GrindMatch136> {
    let pow_val = u32::from_le_bytes(dig[0..4].try_into().unwrap());
    if p.w_grind > 0 && (pow_val & ((1u32 << p.w_grind) - 1)) != 0 {
        return None;
    }
    let b_chal = p.b_chal_bits();
    assert!(b_chal <= 136);
    let chal_slice = &dig[4..];

    let mut deltas = Vec::with_capacity(p.tau);
    let mut punctures = Vec::with_capacity(p.tau);
    let mut bit_off = 0usize;
    let mut any_nz = false;
    for (e, &k_e) in p.k_slice().iter().enumerate() {
        let d_e = extract_bits_le(chal_slice, bit_off, k_e);
        if d_e != 0 {
            any_nz = true;
        }
        deltas.push(d_e);
        punctures.push(p.leaf_pos(e, d_e) as u32);
        bit_off += k_e;
    }
    if !any_nz {
        return None;
    }

    let cov_len = count_complete_btree_cover(p.total_leaves(), &punctures);
    if cov_len > p.t_open {
        return None;
    }

    // Mask `chal_slice` strictly to `b_chal` bits into `Gf136`
    let mut chal17 = [0u8; 17];
    let n_copy = chal_slice.len().min(17);
    chal17[..n_copy].copy_from_slice(&chal_slice[..n_copy]);
    let full_bytes = b_chal >> 3;
    let rem_bits = b_chal & 7;
    if full_bytes < 17 {
        if rem_bits != 0 {
            chal17[full_bytes] &= (1u8 << rem_bits) - 1;
            for b in &mut chal17[(full_bytes + 1)..] {
                *b = 0;
            }
        } else {
            for b in &mut chal17[full_bytes..] {
                *b = 0;
            }
        }
    }
    let z_d = Gf136::from_bytes(&chal17);

    Some(GrindMatch136 {
        deltas,
        punctures,
        z_d,
        cov_len,
    })
}

fn grind_pow_mq2_4x(p: &Mq2TurboParams, param_tag: &[u8], c_2: &[u8; 32]) -> (u32, GrindMatch136) {
    let n_bytes = 4 + p.b_chal_bits().div_ceil(8);
    let pref = ShortPrefix4x::<136>::new(&[b"InkPool-V5-Grind|", param_tag, c_2]);
    let mut d0 = [0u8; 32];
    let mut d1 = [0u8; 32];
    let mut d2 = [0u8; 32];
    let mut d3 = [0u8; 32];
    let w_mask = if p.w_grind == 0 {
        0u32
    } else {
        (1u32 << p.w_grind) - 1
    };

    let mut nonce = 0u32;
    loop {
        let n0 = nonce.to_le_bytes();
        let n1 = nonce.wrapping_add(1).to_le_bytes();
        let n2 = nonce.wrapping_add(2).to_le_bytes();
        let n3 = nonce.wrapping_add(3).to_le_bytes();
        pref.eval_4x(
            [&n0, &n1, &n2, &n3],
            [
                &mut d0[..n_bytes],
                &mut d1[..n_bytes],
                &mut d2[..n_bytes],
                &mut d3[..n_bytes],
            ],
        );
        for (off, dig) in [
            &d0[..n_bytes],
            &d1[..n_bytes],
            &d2[..n_bytes],
            &d3[..n_bytes],
        ]
        .into_iter()
        .enumerate()
        {
            if w_mask != 0 {
                let pv = u32::from_le_bytes(dig[0..4].try_into().unwrap());
                if (pv & w_mask) != 0 {
                    continue;
                }
            }
            if let Some(m) = check_grind_digest_mq2(p, dig) {
                return (nonce.wrapping_add(off as u32), m);
            }
        }
        nonce = nonce
            .checked_add(4)
            .expect("PoW grinding exhausted u32 nonce space");
    }
}

pub struct Mq2TurboSign {
    params: Mq2TurboParams,
    param_tag: Vec<u8>,
}

impl Mq2TurboSign {
    pub fn new(params: Mq2TurboParams) -> Self {
        params.validate();
        let mut param_tag = Vec::with_capacity(params.name.len() + 1);
        param_tag.extend_from_slice(params.name.as_bytes());
        param_tag.push(b'|');
        Self { params, param_tag }
    }

    #[inline]
    pub const fn params(&self) -> Mq2TurboParams {
        self.params
    }

    fn expand_mq2(&self, seed_h: &[u8; 32]) -> (Vec<u8>, Vec<u8>, usize) {
        let p = &self.params;
        let n_pairs = (p.n_dim * (p.n_dim - 1)) / 2;
        let row_bytes = p.m_dim.div_ceil(8);
        let mut raw = vec![0u8; (n_pairs + p.n_dim) * row_bytes];
        shake256_once(&[b"InkPool-V5-MQ2F|", &self.param_tag, seed_h], &mut raw);
        let l_lin = raw.split_off(n_pairs * row_bytes);
        (raw, l_lin, row_bytes)
    }

    fn sample_mq2_witness(&self, seed_w: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let mut raw = vec![0u8; p.wit_bytes()];
        shake256_once(&[b"InkPool-V5-MQ2W|", &self.param_tag, seed_w], &mut raw);
        let rem = p.wit_bits() & 7;
        if rem != 0 {
            raw[p.wit_bytes() - 1] &= (1u8 << rem) - 1;
        }
        let mut x_bits = vec![0u8; p.n_dim];
        for i in 0..p.n_dim {
            x_bits[i] = (raw[i >> 3] >> (i & 7)) & 1;
        }
        (x_bits, raw)
    }

    fn eval_mq2_ct(&self, f_pairs: &[u8], l_lin: &[u8], row_bytes: usize, x_bits: &[u8]) -> Vec<u8> {
        let p = &self.params;
        let mut y = vec![0u8; row_bytes];
        let mut idx = 0usize;
        for i in 0..p.n_dim {
            let xi = x_bits[i];
            let m_i = ct_bit_to_mask_u8(xi);
            let l_row = &l_lin[i * row_bytes..(i + 1) * row_bytes];
            for b in 0..row_bytes {
                y[b] ^= l_row[b] & m_i;
            }
            for &xj in &x_bits[(i + 1)..p.n_dim] {
                let m_ij = ct_bit_to_mask_u8(xi & xj);
                let f_row = &f_pairs[idx * row_bytes..(idx + 1) * row_bytes];
                for b in 0..row_bytes {
                    y[b] ^= f_row[b] & m_ij;
                }
                idx += 1;
            }
        }
        let rem = p.m_dim & 7;
        if rem != 0 {
            y[row_bytes - 1] &= (1u8 << rem) - 1;
        }
        y
    }

    fn build_pos_maps(&self) -> (Vec<u8>, Vec<u32>) {
        let p = &self.params;
        let n_leaves = p.total_leaves();
        let mut pos_to_rep = vec![0u8; n_leaves];
        let mut pos_to_vat = vec![0u32; n_leaves];
        for (e, &k_e) in p.k_slice().iter().enumerate() {
            let n_v = 1usize << k_e;
            for d in 0..n_v {
                let pos = p.leaf_pos(e, d);
                pos_to_rep[pos] = e as u8;
                pos_to_vat[pos] = d as u32;
            }
        }
        (pos_to_rep, pos_to_vat)
    }

    pub fn keygen_with_seed(&self, seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let raw = shake256_32(&[b"InkPool-V5-Seed|", &self.param_tag, seed]);
        let mut exp = [0u8; 96];
        shake256_once(&[b"InkPool-V5-KG|", &self.param_tag, &raw], &mut exp);

        let mut seed_h = [0u8; 32];
        let mut seed_w = [0u8; 32];
        let mut sk_master = [0u8; 32];
        seed_h.copy_from_slice(&exp[0..32]);
        seed_w.copy_from_slice(&exp[32..64]);
        sk_master.copy_from_slice(&exp[64..96]);

        let (fp, ll, rb) = self.expand_mq2(&seed_h);
        let (xb, _) = self.sample_mq2_witness(&seed_w);
        let y_bytes = self.eval_mq2_ct(&fp, &ll, rb, &xb);

        let mut pk = Vec::with_capacity(p.pk_bytes());
        pk.extend_from_slice(&seed_h);
        pk.extend_from_slice(&y_bytes);
        debug_assert_eq!(pk.len(), p.pk_bytes());

        let tr = shake256_32(&[b"InkPool-V5-PK|", &self.param_tag, &pk]);
        let mut sk = Vec::with_capacity(p.sk_bytes());
        sk.extend_from_slice(&sk_master);
        sk.extend_from_slice(&seed_w);
        sk.extend_from_slice(&tr);
        sk.extend_from_slice(&pk);
        debug_assert_eq!(sk.len(), p.sk_bytes());
        (pk, sk)
    }

    /// Constant-time hardened `Sign` (`144-bit H_chk` + `GF(2^136)` QuickSilver).
    pub fn sign_with_rand(&self, sk: &[u8], message: &[u8], opt_rand: &[u8]) -> Vec<u8> {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes(), "Invalid MQ2-Turbo SK length");
        let sk_master = &sk[0..32];
        let mut seed_w = [0u8; 32];
        seed_w.copy_from_slice(&sk[32..64]);
        let tr = &sk[64..96];
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&sk[96..128]);

        let rnd = shake256_32(&[b"InkPool-V5-OptRand|", &self.param_tag, opt_rand]);
        let rho = shake256_32(&[
            b"InkPool-V5-Rand|",
            &self.param_tag,
            sk_master,
            tr,
            message,
            &rnd,
        ]);
        let mut salt16 = [0u8; 16];
        let mut root_seed: Seed16 = [0u8; 16];
        salt16.copy_from_slice(&rho[0..16]);
        root_seed.copy_from_slice(&rho[16..32]);

        let ell_b = p.ell_bytes();
        let ell_v = p.ell_vole();
        let wb = p.wit_bytes();
        let out_len = ell_b + 32;
        let n_leaves = p.total_leaves();
        let b_chal = p.b_chal_bits();
        let active_b = b_chal.div_ceil(8);
        let wit_spare_mask = if p.pad_zero_bits() > 0 {
            (1u8 << (p.wit_bits() & 7)) - 1
        } else {
            0xFF
        };

        let (f_pairs, l_lin, rb) = self.expand_mq2(&seed_h);
        let (x_bits, w_bytes) = self.sample_mq2_witness(&seed_w);

        let tree = expand_complete_btree(BTREE_V5_DOMAIN, &salt16, 0, &root_seed, n_leaves);
        let raw_leaves = &tree[n_leaves..2 * n_leaves];

        let (pos_to_rep, pos_to_vat) = self.build_pos_maps();
        let mut rep_bit_base = [0usize; 16];
        for e in 1..p.tau {
            rep_bit_base[e] = rep_bit_base[e - 1] + p.k_depths[e - 1];
        }

        let mut u_rounds = vec![0u8; p.tau * ell_b];
        let mut v_cols_bytes = vec![0u8; b_chal * ell_b];
        let mut coms_all = vec![[0u8; 32]; n_leaves];

        let mut com_xof = Shake256::new();
        com_xof.absorb(b"InkPool-V5-Com|");
        com_xof.absorb(&self.param_tag);

        let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-V5-Leaf|", &self.param_tag, &salt16]);
        let mut o0 = vec![0u8; out_len];
        let mut o1 = vec![0u8; out_len];
        let mut o2 = vec![0u8; out_len];
        let mut o3 = vec![0u8; out_len];

        let mut fold_one = |pos: usize, ob: &mut [u8]| {
            ob[wb - 1] &= wit_spare_mask;
            let e = pos_to_rep[pos] as usize;
            let d = pos_to_vat[pos] as usize;
            let k_e = p.k_depths[e];
            let b_base = rep_bit_base[e];
            let leaf_u = &ob[..ell_b];
            let ur = &mut u_rounds[e * ell_b..(e + 1) * ell_b];
            for b in 0..ell_b {
                ur[b] ^= leaf_u[b];
            }
            for beta in 0..k_e {
                if ((d >> beta) & 1) != 0 {
                    let dst = &mut v_cols_bytes[(b_base + beta) * ell_b..(b_base + beta + 1) * ell_b];
                    for b in 0..ell_b {
                        dst[b] ^= leaf_u[b];
                    }
                }
            }
            coms_all[pos].copy_from_slice(&ob[ell_b..out_len]);
            com_xof.absorb(&coms_all[pos]);
        };

        let mut pos = 0usize;
        while pos + 4 <= n_leaves {
            let mut s0 = [0u8; 20];
            let mut s1 = [0u8; 20];
            let mut s2 = [0u8; 20];
            let mut s3 = [0u8; 20];
            for (off, buf) in [&mut s0, &mut s1, &mut s2, &mut s3].into_iter().enumerate() {
                let pi = pos + off;
                buf[0..4].copy_from_slice(&(pi as u32).to_le_bytes());
                buf[4..20].copy_from_slice(&raw_leaves[pi]);
            }
            leaf_pref.eval_4x([&s0, &s1, &s2, &s3], [&mut o0, &mut o1, &mut o2, &mut o3]);
            fold_one(pos, &mut o0);
            fold_one(pos + 1, &mut o1);
            fold_one(pos + 2, &mut o2);
            fold_one(pos + 3, &mut o3);
            pos += 4;
        }
        while pos < n_leaves {
            let pos_le = (pos as u32).to_le_bytes();
            shake128_once(
                &[b"InkPool-V5-Leaf|", &self.param_tag, &salt16, &pos_le, &raw_leaves[pos]],
                &mut o0,
            );
            fold_one(pos, &mut o0);
            pos += 1;
        }

        let mut h_com = [0u8; 32];
        com_xof.squeeze(&mut h_com);

        // Transpose `v_cols_bytes (b_chal x ell_b)` -> `v_tags (ell_v x Gf136)`
        let mut v_tags = vec![GF136_ZERO; ell_v];
        for bit_col in 0..b_chal {
            let col = &v_cols_bytes[bit_col * ell_b..(bit_col + 1) * ell_b];
            if bit_col < 128 {
                for (w, vt) in v_tags.iter_mut().enumerate() {
                    let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
                    vt.lo |= bit << bit_col;
                }
            } else {
                let shift = bit_col - 128;
                for (w, vt) in v_tags.iter_mut().enumerate() {
                    let bit = (col[w >> 3] >> (w & 7)) & 1;
                    vt.top |= bit << shift;
                }
            }
        }

        let u0 = &u_rounds[0..ell_b];
        let mut d_0 = vec![0u8; wb];
        for i in 0..wb {
            d_0[i] = w_bytes[i] ^ u0[i];
        }
        let mut c_corrs = vec![0u8; (p.tau - 1) * ell_b];
        for e in 1..p.tau {
            let ue = &u_rounds[e * ell_b..(e + 1) * ell_b];
            let dst = &mut c_corrs[(e - 1) * ell_b..e * ell_b];
            for i in 0..ell_b {
                dst[i] = u0[i] ^ ue[i];
            }
        }

        let h_1 = shake256_32(&[
            b"InkPool-V5-Ch1|",
            &self.param_tag,
            tr,
            message,
            &salt16,
            &h_com,
            &d_0,
            &c_corrs,
        ]);

        let wp = p.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 144 * main_bytes];
        shake128_once(&[b"InkPool-V5-Hchk|", &self.param_tag, &h_1], &mut h_chk_raw);

        let mut chi_raw = vec![0u8; p.m_dim * 17];
        shake256_once(&[b"InkPool-V5-Chi|", &self.param_tag, &h_1], &mut chi_raw);
        let chi_eq: Vec<Gf136> = (0..p.m_dim)
            .map(|i| Gf136::from_slice_le(&chi_raw[17 * i..17 * (i + 1)]))
            .collect();

        let mut u_main_bytes = Vec::with_capacity(main_bytes);
        u_main_bytes.extend_from_slice(&u0[..wb]);
        u_main_bytes.extend_from_slice(&u0[wb + 18..wb + 35]);
        let u_chk_bytes = &u0[wb..wb + 18];
        let u_tilde = compute_u_tilde_144_ct(&h_chk_raw, main_bytes, &u_main_bytes, u_chk_bytes);

        let mut v_main = Vec::with_capacity(main_len);
        v_main.extend_from_slice(&v_tags[..wp]);
        v_main.extend_from_slice(&v_tags[wp + 144..wp + 280]);
        let mut v_tilde_chk = f2_mat_mul_gf136_public(&h_chk_raw, 144, main_bytes, main_len, &v_main);
        for r in 0..144 {
            v_tilde_chk[r] = v_tilde_chk[r].xor(v_tags[wp + r]);
        }

        let u_star = Gf136::from_slice_le(&u0[wb + 18..wb + 35]);
        let v_star = tag_bits136_to_gf136_ct(&v_tags[wp + 144..wp + 280]);
        let ve = &v_tags[..p.wit_bits()];

        // Constant-time GF(2^136) QuickSilver for F_2-MQ
        let n = p.n_dim;
        let n_pairs = (n * (n - 1)) / 2;
        let w_pairs = f2_mat_mul_gf136_public(&f_pairs, n_pairs, rb, p.m_dim, &chi_eq);
        let l_w = f2_mat_mul_gf136_public(&l_lin, n, rb, p.m_dim, &chi_eq);

        let mut a0_acc = v_star;
        let mut a1_acc = u_star;
        let mut idx = 0usize;
        for i in 0..n {
            let mut r_i = GF136_ZERO;
            let mut vr_i = GF136_ZERO;
            for j in (i + 1)..n {
                let wij = w_pairs[idx];
                idx += 1;
                let mj = ct_bit_to_mask_u8(x_bits[j]);
                r_i = r_i.xor(wij.and_mask_u8(mj));
                vr_i = vr_i.xor(gf136_mul_active_ct(wij, ve[j], active_b));
            }
            let vi = ve[i];
            let mi = ct_bit_to_mask_u8(x_bits[i]);
            a0_acc = a0_acc.xor(gf136_mul_active_ct(vr_i, vi, active_b));
            a1_acc = a1_acc
                .xor(gf136_mul_active_ct(r_i, vi, active_b))
                .xor(vr_i.and_mask_u8(mi))
                .xor(gf136_mul_active_ct(l_w[i], vi, active_b));
        }

        let a0_bytes = a0_acc.to_bytes();
        let a1_bytes = a1_acc.to_bytes();

        let mut v_chk_bytes = [0u8; 144 * 17];
        for r in 0..144 {
            v_chk_bytes[17 * r..17 * (r + 1)].copy_from_slice(&v_tilde_chk[r].to_bytes());
        }
        let h_v = shake256_32(&[b"InkPool-V5-Hv|", &self.param_tag, &v_chk_bytes, &a0_bytes]);
        let c_2 = shake256_32(&[
            b"InkPool-V5-Ch2|",
            &self.param_tag,
            &h_1,
            &u_tilde,
            &a1_bytes,
            &h_v,
        ]);

        let (nonce, gm) = grind_pow_mq2_4x(p, &self.param_tag, &c_2);
        let cover = extract_complete_btree_cover(&tree, n_leaves, &gm.punctures);
        let cover_bytes = pack_fixed_btree_cover(&cover, p.t_open);

        let mut sig = Vec::with_capacity(p.sig_bytes());
        sig.extend_from_slice(&salt16);
        sig.extend_from_slice(&nonce.to_le_bytes());
        sig.extend_from_slice(&c_2);
        sig.extend_from_slice(&d_0);
        sig.extend_from_slice(&u_tilde);
        sig.extend_from_slice(&a1_bytes);
        sig.extend_from_slice(&c_corrs);
        sig.extend_from_slice(&cover_bytes);
        for &pos_p in &gm.punctures {
            sig.extend_from_slice(&coms_all[pos_p as usize]);
        }
        debug_assert_eq!(sig.len(), p.sig_bytes());
        sig
    }

    pub fn verify(&self, pk: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let p = &self.params;
        if pk.len() != p.pk_bytes() || signature.len() != p.sig_bytes() {
            return false;
        }
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk[0..32]);
        let y_raw = &pk[32..];
        let rem_syn = p.syn_bits() & 7;
        if rem_syn != 0 && (y_raw[y_raw.len() - 1] & !((1u8 << rem_syn) - 1)) != 0 {
            return false;
        }

        let wb = p.wit_bytes();
        let ell_b = p.ell_bytes();
        let ell_v = p.ell_vole();
        let out_len = ell_b + 32;
        let n_leaves = p.total_leaves();
        let b_chal = p.b_chal_bits();
        let active_b = b_chal.div_ceil(8);

        let mut off = 0usize;
        let mut salt16 = [0u8; 16];
        salt16.copy_from_slice(&signature[off..off + 16]);
        off += 16;
        let nonce_bytes: [u8; 4] = signature[off..off + 4].try_into().unwrap();
        off += 4;
        let c_2: [u8; 32] = signature[off..off + 32].try_into().unwrap();
        off += 32;
        let d_0 = &signature[off..off + wb];
        off += wb;
        let u_tilde = &signature[off..off + 18];
        off += 18;
        let a1_bytes: [u8; 17] = signature[off..off + 17].try_into().unwrap();
        off += 17;
        let c_corrs_len = (p.tau - 1) * ell_b;
        let c_corrs = &signature[off..off + c_corrs_len];
        off += c_corrs_len;
        let cover_raw = &signature[off..off + p.t_open * 16];
        off += p.t_open * 16;
        let unopened_coms_raw = &signature[off..];
        if unopened_coms_raw.len() != p.tau * 32 {
            return false;
        }

        // Deterministic canonical zero spare-bit check on `d_0` and every `c_e`
        if p.pad_zero_bits() > 0 {
            let spare_mask = !((1u8 << (p.wit_bits() & 7)) - 1);
            if (d_0[wb - 1] & spare_mask) != 0 {
                return false;
            }
            for e_idx in 0..(p.tau - 1) {
                if (c_corrs[e_idx * ell_b + wb - 1] & spare_mask) != 0 {
                    return false;
                }
            }
        }

        let n_grind_bytes = 4 + b_chal.div_ceil(8);
        let mut dig = vec![0u8; n_grind_bytes];
        shake256_once(
            &[b"InkPool-V5-Grind|", &self.param_tag, &c_2, &nonce_bytes],
            &mut dig,
        );
        let gm = match check_grind_digest_mq2(p, &dig) {
            Some(m) => m,
            None => return false,
        };

        let cover = match unpack_fixed_btree_cover(cover_raw, gm.cov_len, p.t_open) {
            Some(c) => c,
            None => return false,
        };

        let rec_leaves = match reconstruct_complete_btree_leaves(
            BTREE_V5_DOMAIN,
            &salt16,
            0,
            n_leaves,
            &gm.punctures,
            &cover,
        ) {
            Some(l) => l,
            None => return false,
        };

        let mut punc_rep = vec![u8::MAX; n_leaves];
        for (e, &pos_p) in gm.punctures.iter().enumerate() {
            punc_rep[pos_p as usize] = e as u8;
        }

        let (pos_to_rep, pos_to_vat) = self.build_pos_maps();
        let mut rep_bit_base = [0usize; 16];
        for e in 1..p.tau {
            rep_bit_base[e] = rep_bit_base[e - 1] + p.k_depths[e - 1];
        }
        let wit_spare_mask = if p.pad_zero_bits() > 0 {
            (1u8 << (p.wit_bits() & 7)) - 1
        } else {
            0xFF
        };

        let mut q_cols_bytes = vec![0u8; b_chal * ell_b];
        let mut com_xof = Shake256::new();
        com_xof.absorb(b"InkPool-V5-Com|");
        com_xof.absorb(&self.param_tag);

        let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-V5-Leaf|", &self.param_tag, &salt16]);
        let mut o0 = vec![0u8; out_len];
        let mut o1 = vec![0u8; out_len];
        let mut o2 = vec![0u8; out_len];
        let mut o3 = vec![0u8; out_len];

        let mut fold_opened = |pos: usize, ob: &mut [u8], cx: &mut Shake256| {
            ob[wb - 1] &= wit_spare_mask;
            let e = pos_to_rep[pos] as usize;
            let w_idx = (pos_to_vat[pos] as usize) ^ gm.deltas[e];
            let k_e = p.k_depths[e];
            let b_base = rep_bit_base[e];
            let leaf_u = &ob[..ell_b];
            for beta in 0..k_e {
                if ((w_idx >> beta) & 1) != 0 {
                    let dst = &mut q_cols_bytes[(b_base + beta) * ell_b..(b_base + beta + 1) * ell_b];
                    for b in 0..ell_b {
                        dst[b] ^= leaf_u[b];
                    }
                }
            }
            cx.absorb(&ob[ell_b..out_len]);
        };

        let mut pos = 0usize;
        while pos < n_leaves {
            if pos + 4 <= n_leaves
                && punc_rep[pos] == u8::MAX
                && punc_rep[pos + 1] == u8::MAX
                && punc_rep[pos + 2] == u8::MAX
                && punc_rep[pos + 3] == u8::MAX
            {
                let mut s0 = [0u8; 20];
                let mut s1 = [0u8; 20];
                let mut s2 = [0u8; 20];
                let mut s3 = [0u8; 20];
                for (off_i, buf) in [&mut s0, &mut s1, &mut s2, &mut s3].into_iter().enumerate() {
                    let pi = pos + off_i;
                    buf[0..4].copy_from_slice(&(pi as u32).to_le_bytes());
                    buf[4..20].copy_from_slice(&rec_leaves[pi]);
                }
                leaf_pref.eval_4x([&s0, &s1, &s2, &s3], [&mut o0, &mut o1, &mut o2, &mut o3]);
                fold_opened(pos, &mut o0, &mut com_xof);
                fold_opened(pos + 1, &mut o1, &mut com_xof);
                fold_opened(pos + 2, &mut o2, &mut com_xof);
                fold_opened(pos + 3, &mut o3, &mut com_xof);
                pos += 4;
            } else {
                let pr = punc_rep[pos];
                if pr != u8::MAX {
                    let e_idx = pr as usize;
                    com_xof.absorb(&unopened_coms_raw[32 * e_idx..32 * (e_idx + 1)]);
                } else {
                    let pos_le = (pos as u32).to_le_bytes();
                    shake128_once(
                        &[b"InkPool-V5-Leaf|", &self.param_tag, &salt16, &pos_le, &rec_leaves[pos]],
                        &mut o0,
                    );
                    fold_opened(pos, &mut o0, &mut com_xof);
                }
                pos += 1;
            }
        }

        let mut h_com = [0u8; 32];
        com_xof.squeeze(&mut h_com);

        // Apply Round-1 `c_corrs` shifts for `e >= 1`
        for e in 1..p.tau {
            let hidden_d = gm.deltas[e];
            let k_e = p.k_depths[e];
            let b_base = rep_bit_base[e];
            let c_e = &c_corrs[(e - 1) * ell_b..e * ell_b];
            for beta in 0..k_e {
                if ((hidden_d >> beta) & 1) != 0 {
                    let dst = &mut q_cols_bytes[(b_base + beta) * ell_b..(b_base + beta + 1) * ell_b];
                    for b in 0..ell_b {
                        dst[b] ^= c_e[b];
                    }
                }
            }
        }

        // Transpose `q_cols_bytes` -> `q_raw (ell_v x Gf136)`
        let mut q_raw = vec![GF136_ZERO; ell_v];
        for bit_col in 0..b_chal {
            let col = &q_cols_bytes[bit_col * ell_b..(bit_col + 1) * ell_b];
            if bit_col < 128 {
                for (w, qt) in q_raw.iter_mut().enumerate() {
                    let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
                    qt.lo |= bit << bit_col;
                }
            } else {
                let shift = bit_col - 128;
                for (w, qt) in q_raw.iter_mut().enumerate() {
                    let bit = (col[w >> 3] >> (w & 7)) & 1;
                    qt.top |= bit << shift;
                }
            }
        }

        let tr = shake256_32(&[b"InkPool-V5-PK|", &self.param_tag, pk]);
        let h_1 = shake256_32(&[
            b"InkPool-V5-Ch1|",
            &self.param_tag,
            &tr,
            message,
            &salt16,
            &h_com,
            d_0,
            c_corrs,
        ]);

        let wp = p.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let mut h_chk_raw = vec![0u8; 144 * main_bytes];
        shake128_once(&[b"InkPool-V5-Hchk|", &self.param_tag, &h_1], &mut h_chk_raw);

        let mut chi_raw = vec![0u8; p.m_dim * 17];
        shake256_once(&[b"InkPool-V5-Chi|", &self.param_tag, &h_1], &mut chi_raw);
        let chi_eq: Vec<Gf136> = (0..p.m_dim)
            .map(|i| Gf136::from_slice_le(&chi_raw[17 * i..17 * (i + 1)]))
            .collect();

        let mut q_main = Vec::with_capacity(main_len);
        q_main.extend_from_slice(&q_raw[..wp]);
        q_main.extend_from_slice(&q_raw[wp + 144..wp + 280]);

        let z_d = gm.z_d;
        let z_d_sq = gf136_mul_active_ct(z_d, z_d, active_b);

        let mut v_tilde_chk = f2_mat_mul_gf136_public(&h_chk_raw, 144, main_bytes, main_len, &q_main);
        for (r, slot) in v_tilde_chk.iter_mut().enumerate() {
            let ub = (u_tilde[r >> 3] >> (r & 7)) & 1;
            *slot = slot.xor(q_raw[wp + r]).xor(z_d.and_mask_u8(ct_bit_to_mask_u8(ub)));
        }

        let mut q_e = vec![GF136_ZERO; p.wit_bits()];
        for (i, slot) in q_e.iter_mut().enumerate() {
            let db = (d_0[i >> 3] >> (i & 7)) & 1;
            *slot = q_raw[i].xor(z_d.and_mask_u8(ct_bit_to_mask_u8(db)));
        }
        let q_star = tag_bits136_to_gf136_ct(&q_raw[wp + 144..wp + 280]);

        let n = p.n_dim;
        let n_pairs = (n * (n - 1)) / 2;
        let (f_pairs, l_lin, rb) = self.expand_mq2(&seed_h);
        let w_pairs = f2_mat_mul_gf136_public(&f_pairs, n_pairs, rb, p.m_dim, &chi_eq);
        let l_w = f2_mat_mul_gf136_public(&l_lin, n, rb, p.m_dim, &chi_eq);

        let mut quad_sum = GF136_ZERO;
        let mut lin_sum = GF136_ZERO;
        let mut idx = 0usize;
        for i in 0..n {
            let mut qr_i = GF136_ZERO;
            for &q_j in &q_e[(i + 1)..n] {
                let wij = w_pairs[idx];
                idx += 1;
                qr_i = qr_i.xor(gf136_mul_active_ct(wij, q_j, active_b));
            }
            quad_sum = quad_sum.xor(gf136_mul_active_ct(qr_i, q_e[i], active_b));
            lin_sum = lin_sum.xor(gf136_mul_active_ct(l_w[i], q_e[i], active_b));
        }

        let mut y_chi = GF136_ZERO;
        for (k, &ck) in chi_eq.iter().enumerate() {
            let yb = (y_raw[k >> 3] >> (k & 7)) & 1;
            y_chi = y_chi.xor(ck.and_mask_u8(ct_bit_to_mask_u8(yb)));
        }

        let q_eval = q_star
            .xor(quad_sum)
            .xor(gf136_mul_active_ct(lin_sum, z_d, active_b))
            .xor(gf136_mul_ct(y_chi, z_d_sq));
        let a1 = Gf136::from_bytes(&a1_bytes);
        let a0_hat = q_eval.xor(gf136_mul_active_ct(a1, z_d, active_b));

        let mut v_chk_bytes = [0u8; 144 * 17];
        for r in 0..144 {
            v_chk_bytes[17 * r..17 * (r + 1)].copy_from_slice(&v_tilde_chk[r].to_bytes());
        }
        let h_v_hat = shake256_32(&[b"InkPool-V5-Hv|", &self.param_tag, &v_chk_bytes, &a0_hat.to_bytes()]);
        let c_2_hat = shake256_32(&[
            b"InkPool-V5-Ch2|",
            &self.param_tag,
            &h_1,
            u_tilde,
            &a1_bytes,
            &h_v_hat,
        ]);

        ct_eq_u8_slice(&c_2, &c_2_hat) == 0xFF
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;

    fn hex_lower(bytes: &[u8]) -> String {
        let mut s = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            use core::fmt::Write;
            let _ = write!(&mut s, "{:02x}", b);
        }
        s
    }

    #[test]
    fn test_mq2_turbo_128_bit_exact_python_parity_and_tamper() {
        assert_eq!(INKPOOL_V5_MQ2_TURBO_128.pk_bytes(), 53);
        assert_eq!(INKPOOL_V5_MQ2_TURBO_128.sk_bytes(), 149);
        assert_eq!(INKPOOL_V5_MQ2_TURBO_128.sig_bytes(), 2772);

        let eng = Mq2TurboSign::new(INKPOOL_V5_MQ2_TURBO_128);
        let (pk, sk) = eng.keygen_with_seed(b"p5-parity-5a-kg|InkPool-v5-MQ2-Turbo-128");
        let msg = b"InkPool-Phase5-Parity|InkPool-v5-MQ2-Turbo-128";
        let sig = eng.sign_with_rand(&sk, msg, b"p5-parity-5a-op|InkPool-v5-MQ2-Turbo-128");

        assert_eq!(
            hex_lower(&pk),
            "a4cc572b2f38882aec4c15ab82af0ea61bd9cf904a0a491143a868d79c81daa8e1d92ef8a43ad08bfe5892800d32d6f5da6748eb0a"
        );
        assert_eq!(
            hex_lower(&shake256_32(&[&sk])),
            "6aa7173aef3e6afd6bc71cbc5c9e11cf1dc33cbcc479584fc6585cd0ce8fc060"
        );
        assert_eq!(
            hex_lower(&shake256_32(&[&sig])),
            "a699f2b6899707611e317e77b26843c3de6e9be297b7299cf1ad705896530b5b"
        );
        assert!(eng.verify(&pk, msg, &sig));

        // Active SUF-CMA tamper checks
        assert!(!eng.verify(&pk, b"wrong-msg", &sig));
        for &flip_pos in &[0usize, 18, 40, 60, 80, 100, 150, 1000, sig.len() - 1] {
            let mut bad = sig.clone();
            bad[flip_pos] ^= 0x01;
            assert!(!eng.verify(&pk, msg, &bad), "Tamper at {} accepted!", flip_pos);
        }
    }

    #[test]
    fn test_mq2_toy_roundtrip() {
        let eng = Mq2TurboSign::new(INKPOOL_V5_MQ2_BTREE_TOY);
        let (pk, sk) = eng.keygen_with_seed(b"toy-kg");
        let msg = b"toy-msg";
        let sig = eng.sign_with_rand(&sk, msg, b"toy-opt");
        assert!(eng.verify(&pk, msg, &sig));
        let mut bad = sig.clone();
        bad[20] ^= 0x80;
        assert!(!eng.verify(&pk, msg, &bad));
    }
}
