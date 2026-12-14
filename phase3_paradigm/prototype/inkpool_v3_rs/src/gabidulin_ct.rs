//! Constant-Time Public Gabidulin Maximum Rank Distance (MRD) Encoder & Decoder (`DFR = 0`)
//! over arbitrary `F_{2^m}` (`2 <= m <= 192`, `N_g <= m`, `GfElem = [u64; 3]`).
//!
//! Supports `@p3-adversary`'s hardened `m = 163, N_g = 156, K_g = 2, t_rank = 77` (`DFR = 0` exact!)
//! with zero secret-dependent branches, zero secret-indexed lookups, and zero panics on invalid inputs.

use crate::gf2m_ct::{
    gf_and_mask, gf_ct_eq, gf_ct_nz, gf_ct_select, gf_xor, Gf2mField, GfElem, GF_ONE, GF_ZERO,
};

#[derive(Clone)]
pub struct GabidulinCodeCt {
    pub field: Gf2mField,
    pub n_g: usize,
    pub k_g: usize,
    pub t_rank: usize,
    pub g_basis: Vec<GfElem>,
    g_frob: Vec<Vec<GfElem>>,
}

impl GabidulinCodeCt {
    /// Construct a canonical public Gabidulin `[n_g, k_g]` MRD code over `field` using `g_i = X^i`.
    pub fn new_canonical(field: Gf2mField, n_g: usize, k_g: usize) -> Self {
        assert!(n_g <= field.m && k_g >= 1 && k_g < n_g);
        let g_basis: Vec<GfElem> = (0..n_g)
            .map(|i| {
                let mut g = GF_ZERO;
                g[i >> 6] = 1u64 << (i & 63);
                g
            })
            .collect();
        Self::with_basis(field, g_basis, k_g)
    }

    pub fn with_basis(field: Gf2mField, g_basis: Vec<GfElem>, k_g: usize) -> Self {
        let n_g = g_basis.len();
        assert!(n_g <= field.m && k_g >= 1 && k_g < n_g);
        assert_eq!(
            f2_rank_public(&g_basis),
            n_g,
            "Gabidulin evaluation points must be F_2-linearly independent"
        );
        let t_rank = (n_g - k_g) / 2;
        let max_exp = k_g + t_rank;
        let mut g_frob = vec![vec![GF_ZERO; n_g]; max_exp];
        g_frob[0].copy_from_slice(&g_basis);
        for exp in 1..max_exp {
            for i in 0..n_g {
                g_frob[exp][i] = field.sq_ct(g_frob[exp - 1][i]);
            }
        }
        Self {
            field,
            n_g,
            k_g,
            t_rank,
            g_basis,
            g_frob,
        }
    }

    /// Constant-time Gabidulin MRD encoding `mu[0..k_g] -> cw[0..n_g]`.
    pub fn encode_ct(&self, mu: &[GfElem]) -> Vec<GfElem> {
        assert_eq!(mu.len(), self.k_g);
        let mut cw = vec![GF_ZERO; self.n_g];
        for (j, &mj) in mu.iter().enumerate() {
            let row = &self.g_frob[j];
            for i in 0..self.n_g {
                cw[i] = gf_xor(cw[i], self.field.mul_ct(mj, row[i]));
            }
        }
        cw
    }

    /// 100% constant-time Gabidulin MRD rank decoder (`DFR = 0` for all `rank_{F_2}(e) <= t_rank`).
    pub fn decode_ct(&self, received: &[GfElem]) -> Vec<GfElem> {
        assert_eq!(received.len(), self.n_g);
        let f = &self.field;
        let t = self.t_rank;
        let n_len = self.k_g + t;
        let v_len = t + 1;
        let r_used = self.k_g + 2 * t;
        let cols = v_len + n_len; // == r_used + 1

        // Store `top` and `bot` in COLUMN-MAJOR layout (`col * r_used + row` and `col * cols + b`)
        // for unit-stride L1-cache vectorization during column elimination!
        let mut top = vec![GF_ZERO; cols * r_used];
        let mut y_pow: Vec<GfElem> = received[..r_used].iter().map(|&x| f.mask_elem(x)).collect();
        for a in 0..=t {
            let col_off = a * r_used;
            for i in 0..r_used {
                top[col_off + i] = y_pow[i];
            }
            if a < t {
                for val in &mut y_pow {
                    *val = f.sq_ct(*val);
                }
            }
        }
        for b in 0..n_len {
            let gf = &self.g_frob[b];
            let col_off = (v_len + b) * r_used;
            for i in 0..r_used {
                top[col_off + i] = gf[i];
            }
        }

        let mut bot = vec![GF_ZERO; cols * cols];
        for c in 0..cols {
            bot[c * cols + c] = GF_ONE;
        }
        let mut used_col = vec![0u64; cols];

        let mut piv_top = vec![GF_ZERO; r_used];
        let mut piv_bot = vec![GF_ZERO; cols];

        for row in 0..r_used {
            let mut found = 0u64;
            piv_top.fill(GF_ZERO);
            piv_bot.fill(GF_ZERO);

            for c in 0..cols {
                let t_col = &top[c * r_used..(c + 1) * r_used];
                let b_col = &bot[c * cols..(c + 1) * cols];
                let can_pick = (!used_col[c]) & gf_ct_nz(t_col[row]) & (!found);
                used_col[c] |= can_pick;
                found |= can_pick;

                for r2 in row..r_used {
                    piv_top[r2] = gf_xor(piv_top[r2], gf_and_mask(t_col[r2], can_pick));
                }
                for b2 in 0..cols {
                    piv_bot[b2] = gf_xor(piv_bot[b2], gf_and_mask(b_col[b2], can_pick));
                }
            }

            let inv_piv = gf_and_mask(f.inv_ct(piv_top[row]), found);

            for c in 0..cols {
                let active_c = (!used_col[c]) & found;
                let t_col = &mut top[c * r_used..(c + 1) * r_used];
                let b_col = &mut bot[c * cols..(c + 1) * cols];
                let factor = gf_and_mask(f.mul_ct(t_col[row], inv_piv), active_c);
                for r2 in row..r_used {
                    t_col[r2] = gf_xor(t_col[r2], f.mul_ct(factor, piv_top[r2]));
                }
                for b2 in 0..cols {
                    b_col[b2] = gf_xor(b_col[b2], f.mul_ct(factor, piv_bot[b2]));
                }
            }
        }

        let mut picked = 0u64;
        let mut sol = vec![GF_ZERO; cols];
        for c in 0..cols {
            let take = (!used_col[c]) & (!picked);
            picked |= take;
            let b_col = &bot[c * cols..(c + 1) * cols];
            for b2 in 0..cols {
                sol[b2] = gf_xor(sol[b2], gf_and_mask(b_col[b2], take));
            }
        }

        let mut v_poly = sol[..v_len].to_vec();
        let mut n_poly = sol[v_len..].to_vec();

        // Constant-time degree normalization (`t` fixed passes)
        for _ in 0..t {
            let shift_mask = gf_ct_eq(v_poly[t], GF_ZERO);
            for a in (1..=t).rev() {
                let sq_prev = f.sq_ct(v_poly[a - 1]);
                v_poly[a] = gf_ct_select(shift_mask, sq_prev, v_poly[a]);
            }
            v_poly[0] = gf_ct_select(shift_mask, GF_ZERO, v_poly[0]);

            for b in (1..n_len).rev() {
                let sq_prev = f.sq_ct(n_poly[b - 1]);
                n_poly[b] = gf_ct_select(shift_mask, sq_prev, n_poly[b]);
            }
            n_poly[0] = gf_ct_select(shift_mask, GF_ZERO, n_poly[0]);
        }

        let inv_vt = f.inv_ct(v_poly[t]);
        let inv_frob_shift = (f.m - (t % f.m)) % f.m;
        let mut mu = vec![GF_ZERO; self.k_g];

        for j in (0..self.k_g).rev() {
            let mut rhs = n_poly[t + j];
            let max_i = (self.k_g - 1).min(t + j);
            for i in (j + 1)..=max_i {
                let a = t + j - i;
                rhs = gf_xor(rhs, f.mul_ct(v_poly[a], f.frobenius_ct(mu[i], a)));
            }
            let mj_pow = f.mul_ct(inv_vt, rhs);
            mu[j] = f.frobenius_ct(mj_pow, inv_frob_shift);
        }
        mu
    }
}

fn top_bit_192(v: GfElem) -> Option<usize> {
    if v[2] != 0 {
        Some(191 - (v[2].leading_zeros() as usize))
    } else if v[1] != 0 {
        Some(127 - (v[1].leading_zeros() as usize))
    } else if v[0] != 0 {
        Some(63 - (v[0].leading_zeros() as usize))
    } else {
        None
    }
}

/// Public helper computing exact `F_2`-rank of a vector over `F_{2^m}` (`m <= 192`).
pub fn f2_rank_public(elems: &[GfElem]) -> usize {
    let mut basis: Vec<(usize, GfElem)> = Vec::new();
    for &x in elems {
        let mut v = x;
        for &(tb, brow) in &basis {
            if ((v[tb >> 6] >> (tb & 63)) & 1) != 0 {
                v = gf_xor(v, brow);
            }
        }
        if let Some(tb) = top_bit_192(v) {
            basis.push((tb, v));
            basis.sort_by(|a, b| b.0.cmp(&a.0));
        }
    }
    basis.len()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shake256::Shake256;

    #[test]
    fn test_gabidulin_ct_m163_and_adversarial_inputs() {
        let mut rng = Shake256::new();
        rng.absorb(b"gabidulin-ct-192-test");

        for &(m, n_g, k_g) in &[(31usize, 30usize, 9usize), (163, 156, 2)] {
            let f = Gf2mField::new(m);
            let gab = GabidulinCodeCt::new_canonical(f.clone(), n_g, k_g);
            let t_max = gab.t_rank; // 10 and 77!

            for &r_err in &[0usize, 1, t_max / 2, 72.min(t_max), t_max] {
                let mu: Vec<GfElem> = (0..k_g)
                    .map(|_| f.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
                    .collect();
                let mut cw = gab.encode_ct(&mu);

                let err_basis: Vec<GfElem> = (0..r_err)
                    .map(|_| f.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
                    .collect();
                for item in &mut cw {
                    let m0 = rng.next_u64();
                    let m1 = rng.next_u64();
                    let mut e_i = GF_ZERO;
                    for (b_idx, &eb) in err_basis.iter().enumerate() {
                        let bit = if b_idx < 64 { (m0 >> b_idx) & 1 } else { (m1 >> (b_idx - 64)) & 1 };
                        if bit != 0 {
                            e_i = gf_xor(e_i, eb);
                        }
                    }
                    *item = gf_xor(*item, e_i);
                }

                let dec = gab.decode_ct(&cw);
                assert_eq!(dec, mu, "Gabidulin failed at m={}, n_g={}, r_err={}", m, n_g, r_err);
            }

            let garbage: Vec<GfElem> = (0..n_g)
                .map(|_| f.mask_elem([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
                .collect();
            let _ = gab.decode_ct(&garbage);
        }
    }
}
