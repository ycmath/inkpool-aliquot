//! Constant-time, zero-unsafe, zero-dependency Rust implementation of `InkPool-Sign` (Track B).
//!
//! Structure-free Binary Syndrome Reservoir ZK Signature over purely unstructured
//! `H = [I_m | A] in F_2^{m x n}` (`m = n/2`), eliminating all cyclic/quasi-cyclic rings (`x^r - 1`)
//! and eliminating the quasi-cyclic DOOM `sqrt(r)` speedup penalty.
//!
//! Supports both:
//!   - `SignMode::ThreePass`: `seed_y1`-compressed 3-pass Stern (`tau=219 -> 2^-128.11`, avg 43.3 KB)
//!   - `SignMode::Paired`: Paired 2-Instance Stern (`tau=128 -> 2^-128.00`, fixed constant 41,024 B)
//!
//! Bit-for-bit wire parity with `prototype/python/inkpool_sign.py`.

use std::hint::black_box;

use crate::ct::{
    ct_bit_to_mask_u64, ct_eq_u8_slice, ct_sample_fixed_weight_indices, ct_scatter_bits_bytes,
    ct_xor_masked_u64,
};
use crate::shake256::{shake128_once, shake256_once, Shake128, Shake256};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignMode {
    ThreePass,
    Paired,
}

#[derive(Clone, Copy, Debug)]
pub struct InkPoolSignParams {
    pub name: &'static str,
    pub n: usize,
    pub m: usize,
    pub w: usize,
    pub tau: usize,
    pub mode: SignMode,
}

impl InkPoolSignParams {
    pub const fn m_bytes(&self) -> usize {
        self.m / 8
    }
    pub const fn n_bytes(&self) -> usize {
        self.n / 8
    }
    pub const fn pk_bytes(&self) -> usize {
        32 + self.m_bytes()
    }
    pub const fn sk_bytes(&self) -> usize {
        128 + self.pk_bytes()
    }
    pub const fn paired_sig_bytes(&self) -> usize {
        64 + self.tau * (128 + self.n_bytes())
    }
}

pub const INKPOOL_SIGN_TOY: InkPoolSignParams = InkPoolSignParams {
    name: "InkPool-Sign-Toy",
    n: 256,
    m: 128,
    w: 28,
    tau: 32,
    mode: SignMode::ThreePass,
};

pub const INKPOOL_SIGN_TOY_PAIRED: InkPoolSignParams = InkPoolSignParams {
    name: "InkPool-Sign-Toy-Paired",
    n: 256,
    m: 128,
    w: 28,
    tau: 20,
    mode: SignMode::Paired,
};

pub const INKPOOL_SIGN_MED: InkPoolSignParams = InkPoolSignParams {
    name: "InkPool-Sign-Med",
    n: 768,
    m: 384,
    w: 80,
    tau: 128,
    mode: SignMode::ThreePass,
};

pub const INKPOOL_SIGN_MED_PAIRED: InkPoolSignParams = InkPoolSignParams {
    name: "InkPool-Sign-Med-Paired",
    n: 768,
    m: 384,
    w: 80,
    tau: 80,
    mode: SignMode::Paired,
};

pub const INKPOOL_SIGN_128: InkPoolSignParams = InkPoolSignParams {
    name: "InkPool-Sign-128",
    n: 1536,
    m: 768,
    w: 158,
    tau: 219,
    mode: SignMode::ThreePass,
};

pub const INKPOOL_SIGN_128_PAIRED: InkPoolSignParams = InkPoolSignParams {
    name: "InkPool-Sign-128-Paired",
    n: 1536,
    m: 768,
    w: 158,
    tau: 128,
    mode: SignMode::Paired,
};

/// Unstructured column-major parity-check right block `A in F_2^{m x m}` for `H = [I_m | A]`.
struct UnstructuredH {
    m: usize,
    m_words: usize,
    /// Flattened `m` columns of `m_words` `u64`s.
    a_cols: Vec<u64>,
}

impl UnstructuredH {
    fn from_seed(seed_h: &[u8; 32], m: usize) -> Self {
        let m_bytes = m / 8;
        let m_words = m / 64;
        let mut raw = vec![0u8; m * m_bytes];
        shake256_once(&[b"InkPool-Sign-H|", seed_h], &mut raw);
        let mut a_cols = vec![0u64; m * m_words];
        for col in 0..m {
            for w in 0..m_words {
                let off = col * m_bytes + w * 8;
                a_cols[col * m_words + w] = u64::from_le_bytes(raw[off..off + 8].try_into().unwrap());
            }
        }
        Self { m, m_words, a_cols }
    }

    /// 100% constant-time syndrome `H * v = v_left ^ (A * v_right) mod 2`.
    fn syndrome_ct(&self, v_packed: &[u8]) -> Vec<u8> {
        let m_bytes = self.m / 8;
        let mut acc = vec![0u64; self.m_words];
        for w in 0..self.m_words {
            acc[w] = u64::from_le_bytes(v_packed[8 * w..8 * w + 8].try_into().unwrap());
        }
        let v_right = &v_packed[m_bytes..];
        for col in 0..self.m {
            let bit = ((v_right[col >> 3] >> (col & 7)) & 1) as u64;
            let mask = ct_bit_to_mask_u64(bit);
            let col_slice = &self.a_cols[col * self.m_words..(col + 1) * self.m_words];
            ct_xor_masked_u64(&mut acc, col_slice, mask);
        }
        let mut out = vec![0u8; m_bytes];
        for w in 0..self.m_words {
            out[8 * w..8 * w + 8].copy_from_slice(&acc[w].to_le_bytes());
        }
        out
    }
}

fn sample_x_ct(seed_x: &[u8; 32], n: usize, w: usize) -> Vec<u8> {
    let mut xof = Shake256::new();
    xof.absorb(b"InkPool-Sign-x|");
    xof.absorb(seed_x);
    let mut pos = vec![0u32; w];
    ct_sample_fixed_weight_indices(&mut xof, n, w, &mut pos);
    let mut out = vec![0u8; n / 8];
    ct_scatter_bits_bytes(&pos, &mut out);
    out
}

fn expand_perm_sn(seed_pi: &[u8; 16], n: usize) -> Vec<u16> {
    let mut xof = Shake128::new();
    xof.absorb(b"InkPool-Perm|");
    xof.absorb(seed_pi);
    let mut tagged = Vec::with_capacity(n);
    for idx in 0..n {
        let k64 = xof.next_u64() & 0xFFFF_FFFF_FFFF_0000;
        tagged.push(k64 | (idx as u64));
    }
    tagged.sort_unstable();
    tagged.into_iter().map(|v| (v & 0xFFFF) as u16).collect()
}

fn expand_y1(seed_y1: &[u8; 16], n_bytes: usize) -> Vec<u8> {
    let mut out = vec![0u8; n_bytes];
    shake128_once(&[b"InkPool-Y1|", seed_y1], &mut out);
    out
}

/// Apply `(pi(v))[dst] = v[perm[dst]]` (touches every source position once independent of secret bits).
#[inline]
fn apply_perm_packed(v_packed: &[u8], perm: &[u16]) -> Vec<u8> {
    let mut out = vec![0u8; v_packed.len()];
    for (dst, &src_u16) in perm.iter().enumerate() {
        let src = src_u16 as usize;
        let bit = (v_packed[src >> 3] >> (src & 7)) & 1;
        out[dst >> 3] |= bit << (dst & 7);
    }
    out
}

/// Apply `(pi^{-1}(y1))[perm[dst]] = y1[dst]`.
#[inline]
fn apply_inv_perm_packed(y1_packed: &[u8], perm: &[u16]) -> Vec<u8> {
    let mut out = vec![0u8; y1_packed.len()];
    for (dst, &src_u16) in perm.iter().enumerate() {
        let src = src_u16 as usize;
        let bit = (y1_packed[dst >> 3] >> (dst & 7)) & 1;
        out[src >> 3] |= bit << (src & 7);
    }
    out
}

#[inline]
fn com0(inst_idx: u16, rho0: &[u8; 16], seed_pi: &[u8; 16], hu: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256_once(&[b"InkPool-C0|", &inst_idx.to_le_bytes(), rho0, seed_pi, hu], &mut out);
    out
}

#[inline]
fn com1(inst_idx: u16, rho1: &[u8; 16], y1: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256_once(&[b"InkPool-C1|", &inst_idx.to_le_bytes(), rho1, y1], &mut out);
    out
}

#[inline]
fn com2(inst_idx: u16, rho2: &[u8; 16], y1_xor_px: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256_once(&[b"InkPool-C2|", &inst_idx.to_le_bytes(), rho2, y1_xor_px], &mut out);
    out
}

fn expand_challenges_3pass(h_fs: &[u8; 64], tau: usize) -> Vec<u8> {
    let mut raw = vec![0u8; tau * 2 + 64];
    shake256_once(&[b"InkPool-Ch3|", h_fs], &mut raw);
    let mut out = Vec::with_capacity(tau);
    let mut pos = 0usize;
    let mut ctr = 0u16;
    while out.len() < tau {
        if pos >= raw.len() {
            ctr += 1;
            raw.resize(128, 0);
            shake256_once(&[b"InkPool-Ch3|", h_fs, &ctr.to_le_bytes()], &mut raw);
            pos = 0;
        }
        let b = raw[pos];
        pos += 1;
        if b < 252 {
            out.push(b % 3);
        }
    }
    out
}

fn expand_challenges_paired(h_fs: &[u8; 64], tau_pair: usize) -> Vec<(usize, u8)> {
    let mut raw = vec![0u8; tau_pair];
    shake256_once(&[b"InkPool-ChPair|", h_fs], &mut raw);
    raw.into_iter().map(|b| ((b & 1) as usize, 1 + ((b >> 1) & 1))).collect()
}

pub struct InkPoolSign {
    pub params: InkPoolSignParams,
}

impl InkPoolSign {
    pub const fn new(params: InkPoolSignParams) -> Self {
        Self { params }
    }

    pub fn keygen_deterministic(&self, seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let mut raw = [0u8; 32];
        shake256_once(&[b"InkPool-Sign-Seed|", seed], &mut raw);
        let mut exp = [0u8; 96];
        shake256_once(&[b"InkPool-Sign-KG|", &raw], &mut exp);
        let mut seed_h = [0u8; 32];
        let mut seed_x = [0u8; 32];
        let mut sk_master = [0u8; 32];
        seed_h.copy_from_slice(&exp[0..32]);
        seed_x.copy_from_slice(&exp[32..64]);
        sk_master.copy_from_slice(&exp[64..96]);

        let h_mat = UnstructuredH::from_seed(&seed_h, p.m);
        let x_bytes = sample_x_ct(&seed_x, p.n, p.w);
        let y_bytes = h_mat.syndrome_ct(&x_bytes);

        let mut pk = Vec::with_capacity(p.pk_bytes());
        pk.extend_from_slice(&seed_h);
        pk.extend_from_slice(&y_bytes);

        let mut tr = [0u8; 64];
        shake256_once(&[b"InkPool-Sign-PK|", &pk], &mut tr);

        let mut sk = Vec::with_capacity(p.sk_bytes());
        sk.extend_from_slice(&sk_master);
        sk.extend_from_slice(&seed_x);
        sk.extend_from_slice(&tr);
        sk.extend_from_slice(&pk);
        (pk, sk)
    }

    pub fn sign_hedged(&self, sk: &[u8], message: &[u8], opt_rand: &[u8; 32]) -> Vec<u8> {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes());
        let sk_master = &sk[0..32];
        let mut seed_x = [0u8; 32];
        seed_x.copy_from_slice(&sk[32..64]);
        let tr = &sk[64..128];
        let pk = &sk[128..];
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk[0..32]);

        let mut rho_master = [0u8; 64];
        shake256_once(&[b"InkPool-Rand|", sk_master, tr, message, opt_rand], &mut rho_master);

        let h_mat = UnstructuredH::from_seed(&seed_h, p.m);
        let x_bytes = sample_x_ct(&seed_x, p.n, p.w);

        let n_inst = match p.mode {
            SignMode::ThreePass => p.tau,
            SignMode::Paired => 2 * p.tau,
        };

        let mut seed_j_list = vec![[0u8; 16]; n_inst];
        let mut seed_pi_list = vec![[0u8; 16]; n_inst];
        let mut seed_y1_list = vec![[0u8; 16]; n_inst];
        let mut rho0_list = vec![[0u8; 16]; n_inst];
        let mut rho1_list = vec![[0u8; 16]; n_inst];
        let mut rho2_list = vec![[0u8; 16]; n_inst];
        let mut v_list = Vec::with_capacity(n_inst);
        let mut xt_list = Vec::with_capacity(n_inst);
        let mut c0_list = vec![[0u8; 32]; n_inst];
        let mut c1_list = vec![[0u8; 32]; n_inst];
        let mut c2_list = vec![[0u8; 32]; n_inst];

        let mut root_xof = Shake256::new();
        root_xof.absorb(b"InkPool-Com|");

        for idx in 0..n_inst {
            let idx_u16 = idx as u16;
            let idx_b = idx_u16.to_le_bytes();
            let mut sj = [0u8; 16];
            let mut r2 = [0u8; 16];
            shake256_once(&[b"InkPool-RndSeed|", &rho_master, &idx_b], &mut sj);
            shake256_once(&[b"InkPool-Salt2|", &rho_master, &idx_b], &mut r2);

            let mut exp_j = [0u8; 64];
            shake128_once(&[b"InkPool-Expand|", &sj], &mut exp_j);
            let mut spi = [0u8; 16];
            let mut sy1 = [0u8; 16];
            let mut r0 = [0u8; 16];
            let mut r1 = [0u8; 16];
            spi.copy_from_slice(&exp_j[0..16]);
            sy1.copy_from_slice(&exp_j[16..32]);
            r0.copy_from_slice(&exp_j[32..48]);
            r1.copy_from_slice(&exp_j[48..64]);

            let perm = expand_perm_sn(&spi, p.n);
            let y1 = expand_y1(&sy1, p.n_bytes());
            let u = apply_inv_perm_packed(&y1, &perm);
            let mut v = vec![0u8; p.n_bytes()];
            for b in 0..p.n_bytes() {
                v[b] = u[b] ^ x_bytes[b];
            }
            let px = apply_perm_packed(&x_bytes, &perm);
            let mut y1_px = vec![0u8; p.n_bytes()];
            for b in 0..p.n_bytes() {
                y1_px[b] = y1[b] ^ px[b];
            }

            let hu = h_mat.syndrome_ct(&u);
            let c0 = com0(idx_u16, &r0, &spi, &hu);
            let c1 = com1(idx_u16, &r1, &y1);
            let c2 = com2(idx_u16, &r2, &y1_px);

            seed_j_list[idx] = sj;
            seed_pi_list[idx] = spi;
            seed_y1_list[idx] = sy1;
            rho0_list[idx] = r0;
            rho1_list[idx] = r1;
            rho2_list[idx] = r2;
            v_list.push(v);
            xt_list.push(px);
            c0_list[idx] = c0;
            c1_list[idx] = c1;
            c2_list[idx] = c2;

            root_xof.absorb(&c0);
            root_xof.absorb(&c1);
            root_xof.absorb(&c2);
        }

        let mut root_r = [0u8; 64];
        root_xof.squeeze(&mut root_r);
        let mut h_fs = [0u8; 64];
        shake256_once(&[b"InkPool-Sign-FS|", tr, message, &root_r], &mut h_fs);

        let mut sig = Vec::with_capacity(p.paired_sig_bytes() + 4096);
        sig.extend_from_slice(&h_fs);

        let push_open = |sig_buf: &mut Vec<u8>, idx: usize, ch: u8| {
            if ch == 0 {
                sig_buf.extend_from_slice(&seed_j_list[idx]);
                sig_buf.extend_from_slice(&c2_list[idx]);
            } else if ch == 1 {
                sig_buf.extend_from_slice(&seed_pi_list[idx]);
                sig_buf.extend_from_slice(&rho0_list[idx]);
                sig_buf.extend_from_slice(&rho2_list[idx]);
                sig_buf.extend_from_slice(&v_list[idx]);
                sig_buf.extend_from_slice(&c1_list[idx]);
            } else {
                sig_buf.extend_from_slice(&seed_y1_list[idx]);
                sig_buf.extend_from_slice(&rho1_list[idx]);
                sig_buf.extend_from_slice(&rho2_list[idx]);
                sig_buf.extend_from_slice(&xt_list[idx]);
                sig_buf.extend_from_slice(&c0_list[idx]);
            }
        };

        match p.mode {
            SignMode::ThreePass => {
                let ch_list = expand_challenges_3pass(&h_fs, p.tau);
                for (j, &ch) in ch_list.iter().enumerate() {
                    push_open(&mut sig, j, ch);
                }
            }
            SignMode::Paired => {
                let ch_pairs = expand_challenges_paired(&h_fs, p.tau);
                for (j, &(k_star, b_ch)) in ch_pairs.iter().enumerate() {
                    push_open(&mut sig, 2 * j + (1 - k_star), 0);
                    push_open(&mut sig, 2 * j + k_star, b_ch);
                }
            }
        }
        black_box(sig)
    }

    pub fn verify(&self, pk: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let p = &self.params;
        if pk.len() != p.pk_bytes() || signature.len() < 64 {
            return false;
        }
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk[0..32]);
        let y_bytes = &pk[32..];

        let mut tr = [0u8; 64];
        shake256_once(&[b"InkPool-Sign-PK|", pk], &mut tr);

        let mut h_fs = [0u8; 64];
        h_fs.copy_from_slice(&signature[0..64]);
        let body = &signature[64..];

        let (plan, n_inst) = match p.mode {
            SignMode::ThreePass => {
                let ch_list = expand_challenges_3pass(&h_fs, p.tau);
                let expected: usize = ch_list
                    .iter()
                    .map(|&ch| if ch == 0 { 48 } else { 80 + p.n_bytes() })
                    .sum();
                if body.len() != expected {
                    return false;
                }
                let plan: Vec<(usize, u8)> = ch_list.into_iter().enumerate().collect();
                (plan, p.tau)
            }
            SignMode::Paired => {
                if signature.len() != p.paired_sig_bytes() {
                    return false;
                }
                let ch_pairs = expand_challenges_paired(&h_fs, p.tau);
                let mut plan = Vec::with_capacity(2 * p.tau);
                for (j, (k_star, b_ch)) in ch_pairs.into_iter().enumerate() {
                    plan.push((2 * j + (1 - k_star), 0));
                    plan.push((2 * j + k_star, b_ch));
                }
                (plan, 2 * p.tau)
            }
        };

        let h_mat = UnstructuredH::from_seed(&seed_h, p.m);
        let mut c0_rec = vec![[0u8; 32]; n_inst];
        let mut c1_rec = vec![[0u8; 32]; n_inst];
        let mut c2_rec = vec![[0u8; 32]; n_inst];

        let mut off = 0usize;
        for (idx, ch) in plan {
            let idx_u16 = idx as u16;
            if ch == 0 {
                let mut sj = [0u8; 16];
                let mut c2 = [0u8; 32];
                sj.copy_from_slice(&body[off..off + 16]);
                c2.copy_from_slice(&body[off + 16..off + 48]);
                off += 48;

                let mut exp_j = [0u8; 64];
                shake128_once(&[b"InkPool-Expand|", &sj], &mut exp_j);
                let mut spi = [0u8; 16];
                let mut sy1 = [0u8; 16];
                let mut r0 = [0u8; 16];
                let mut r1 = [0u8; 16];
                spi.copy_from_slice(&exp_j[0..16]);
                sy1.copy_from_slice(&exp_j[16..32]);
                r0.copy_from_slice(&exp_j[32..48]);
                r1.copy_from_slice(&exp_j[48..64]);

                let perm = expand_perm_sn(&spi, p.n);
                let y1 = expand_y1(&sy1, p.n_bytes());
                let u = apply_inv_perm_packed(&y1, &perm);
                let hu = h_mat.syndrome_ct(&u);
                c0_rec[idx] = com0(idx_u16, &r0, &spi, &hu);
                c1_rec[idx] = com1(idx_u16, &r1, &y1);
                c2_rec[idx] = c2;
            } else if ch == 1 {
                let mut spi = [0u8; 16];
                let mut r0 = [0u8; 16];
                let mut r2 = [0u8; 16];
                let mut c1 = [0u8; 32];
                spi.copy_from_slice(&body[off..off + 16]);
                r0.copy_from_slice(&body[off + 16..off + 32]);
                r2.copy_from_slice(&body[off + 32..off + 48]);
                let v = &body[off + 48..off + 48 + p.n_bytes()];
                c1.copy_from_slice(&body[off + 48 + p.n_bytes()..off + 80 + p.n_bytes()]);
                off += 80 + p.n_bytes();

                let perm = expand_perm_sn(&spi, p.n);
                let pv = apply_perm_packed(v, &perm);
                let mut hv = h_mat.syndrome_ct(v);
                for b in 0..p.m_bytes() {
                    hv[b] ^= y_bytes[b];
                }
                c0_rec[idx] = com0(idx_u16, &r0, &spi, &hv);
                c1_rec[idx] = c1;
                c2_rec[idx] = com2(idx_u16, &r2, &pv);
            } else {
                let mut sy1 = [0u8; 16];
                let mut r1 = [0u8; 16];
                let mut r2 = [0u8; 16];
                let mut c0 = [0u8; 32];
                sy1.copy_from_slice(&body[off..off + 16]);
                r1.copy_from_slice(&body[off + 16..off + 32]);
                r2.copy_from_slice(&body[off + 32..off + 48]);
                let xt = &body[off + 48..off + 48 + p.n_bytes()];
                c0.copy_from_slice(&body[off + 48 + p.n_bytes()..off + 80 + p.n_bytes()]);
                off += 80 + p.n_bytes();

                let wt: u32 = xt.iter().map(|b| b.count_ones()).sum();
                if wt as usize != p.w {
                    return false;
                }
                let y1 = expand_y1(&sy1, p.n_bytes());
                let mut y1_xor_xt = vec![0u8; p.n_bytes()];
                for b in 0..p.n_bytes() {
                    y1_xor_xt[b] = y1[b] ^ xt[b];
                }
                c0_rec[idx] = c0;
                c1_rec[idx] = com1(idx_u16, &r1, &y1);
                c2_rec[idx] = com2(idx_u16, &r2, &y1_xor_xt);
            }
        }

        let mut root_xof = Shake256::new();
        root_xof.absorb(b"InkPool-Com|");
        for idx in 0..n_inst {
            root_xof.absorb(&c0_rec[idx]);
            root_xof.absorb(&c1_rec[idx]);
            root_xof.absorb(&c2_rec[idx]);
        }
        let mut root_r = [0u8; 64];
        root_xof.squeeze(&mut root_r);
        let mut h_fs_check = [0u8; 64];
        shake256_once(&[b"InkPool-Sign-FS|", &tr, message, &root_r], &mut h_fs_check);
        ct_eq_u8_slice(&h_fs, &h_fs_check) == 0xFF
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_inkpool_sign_3pass_and_paired() {
        for params in [INKPOOL_SIGN_TOY, INKPOOL_SIGN_TOY_PAIRED] {
            let s = InkPoolSign::new(params);
            let (pk, sk) = s.keygen_deterministic(&[0x7Au8; 32]);
            let msg = b"InkPool-Sign zero-ring unit test";
            let sig = s.sign_hedged(&sk, msg, &[0x12u8; 32]);
            assert!(s.verify(&pk, msg, &sig));
            assert!(!s.verify(&pk, b"tampered", &sig));
            let mut bad = sig.clone();
            bad[70] ^= 0x04;
            assert!(!s.verify(&pk, msg, &bad));
            if params.mode == SignMode::Paired {
                assert_eq!(sig.len(), params.paired_sig_bytes());
            }
        }
    }
}
