//! Phase 5 Axis 5A (`axis5a_sign`): High-Speed Constant-Time Zero-Ring, Zero-Lattice,
//! Zero-Trapdoor, Zero-Abort Post-Quantum Signatures (`#![forbid(unsafe_code)]`, 0 external crates):
//!   - Engine A (`MergedBTreeVole`): Low-Leaf Turbo (`< 30 ms`: `MQ16-Turbo`, `MQ2-Turbo`, `MR4-Turbo`)
//!     + Deep-Subtree `tau = 6` FloorBreaker (`2,130 B < 2,132 B` Theorem P4-2B floor!).
//!   - Engine B (`TcithSubfieldQs`): Zero-`c_corr` / Zero-`u_chk` Subfield-Shamir TCitH over
//!     `GF(2^136) = GF(2^8)[Y] / (Y^17 + Y + 0x02)` (`TCitH-Turbo` `< 30 ms` & `TCitH-Compact` `2,238 B`).
//!   - Engine C (`KaryMergedVole`): Wide-Arity `k`-ary Single-Sponge GGM Seed Tree.
//!
//! 100% bit-exact parity with `phase5_horizon/analysis/axis5a_sig_design.py`.

use crate::btree_ggm::{
    count_complete_btree_cover, count_kary_steiner_cover, expand_kary_ggm_v5,
    extract_complete_btree_cover_and_punc_seeds, extract_kary_cover_v5, kary_radices,
    pack_fixed_btree_cover, reconstruct_kary_leaves_v5, stream_complete_btree_leaves,
    stream_complete_btree_verifier_leaves, unpack_fixed_btree_cover, Seed16, BTREE_V5_DOMAIN,
};
use crate::ct::{ct_barrier_u8, ct_bit_to_mask_u8, ct_eq_u8_slice};
use crate::gf_ct::{
    emb16_aes_ct, emb4_aes_ct, f16_mul_ct, f4_mul_ct, gf136_mul_bounded_ct, gf136_mul_ct,
    gf136_scale_aes_ct, gf136_sq_ct, tag_bits136_to_gf136_ct, Gf136, GF136_ZERO, OMEGA16_AES,
    OMEGA16_AES_2, OMEGA16_AES_3, ZETA4_AES,
};
use crate::keccak_simd::ShortPrefix4x;
use crate::shake256::{shake128_once, shake256_32, shake256_once, Shake256};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum V5EngineKind {
    MergedBTreeVole,
    TcithSubfieldQs,
    KaryMergedVole,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum V5WitnessMode {
    F2Mq,
    F16Mq,
    F4MinRank,
}

#[derive(Clone, Copy, Debug)]
pub struct Axis5ASignParams {
    name: &'static str,
    engine: V5EngineKind,
    mode: V5WitnessMode,
    m_dim: usize,
    n_dim: usize,
    r_rank: usize,
    k_par: usize,
    tau: usize,
    k_depths: [usize; 16], // active slice is &k_depths[..tau]
    t_open: usize,
    w_grind: usize,
    arity: usize,
}

impl Axis5ASignParams {
    #[inline]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    #[inline]
    pub const fn engine(&self) -> V5EngineKind {
        self.engine
    }

    #[inline]
    pub const fn mode(&self) -> V5WitnessMode {
        self.mode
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
    pub const fn r_rank(&self) -> usize {
        self.r_rank
    }

    #[inline]
    pub const fn k_par(&self) -> usize {
        self.k_par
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

    #[inline]
    pub const fn arity(&self) -> usize {
        self.arity
    }

    /// Validates all structural parameter invariants enforced at `Axis5ASign::new` construction.
    pub fn validate(&self) {
        assert!(self.tau >= 1 && self.tau <= 16, "tau must be in 1..=16");
        assert!(self.t_open >= 1, "t_open must be >= 1");
        assert!(self.w_grind <= 31, "w_grind must be <= 31");
        assert!(
            self.arity >= 2 && self.arity.is_power_of_two(),
            "arity must be a power of two >= 2"
        );
        for &k in self.k_slice() {
            assert!((1..=24).contains(&k), "each k_depth must be in 1..=24");
        }
        assert!(self.b_chal_bits() <= 136, "b_chal_bits must be <= 136");
        match self.mode {
            V5WitnessMode::F2Mq | V5WitnessMode::F16Mq => {
                assert!(self.m_dim >= 1 && self.n_dim >= 1, "MQ dimensions must be >= 1");
            }
            V5WitnessMode::F4MinRank => {
                assert!(
                    self.r_rank >= 1
                        && self.r_rank <= self.m_dim
                        && self.r_rank <= self.n_dim
                        && self.k_par >= 1
                        && self.k_par <= self.m_dim * self.n_dim,
                    "invalid F4MinRank dimensions"
                );
            }
        }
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
        let mut n_hi = 0usize;
        let mut hi_rank = 0usize;
        for (idx, &k) in self.k_slice().iter().enumerate() {
            if k == k_hi {
                if idx == rep_e {
                    hi_rank = n_hi;
                }
                n_hi += 1;
            }
        }
        n_lo * self.tau + (vat_d - n_lo) * n_hi + hi_rank
    }

    #[inline]
    pub fn pos_to_rep_vat(&self, pos: usize) -> (usize, usize) {
        let k_lo = self.k_lo();
        let k_hi = self.k_hi();
        let n_lo = 1usize << k_lo;
        let split_pos = n_lo * self.tau;
        if k_lo == k_hi || pos < split_pos {
            let (d, e) = crate::ct::u32_div_mod_small_nodiv(pos as u32, self.tau);
            return (e, d as usize);
        }
        let mut hi_reps = [0u8; 16];
        let mut n_hi = 0usize;
        for (idx, &k) in self.k_slice().iter().enumerate() {
            if k == k_hi {
                hi_reps[n_hi] = idx as u8;
                n_hi += 1;
            }
        }
        let rem_pos = (pos - split_pos) as u32;
        let (d_off, hi_rank) = crate::ct::u32_div_mod_small_nodiv(rem_pos, n_hi);
        (hi_reps[hi_rank] as usize, n_lo + d_off as usize)
    }

    pub fn kary_radices(&self) -> Vec<usize> {
        assert_eq!(self.engine, V5EngineKind::KaryMergedVole);
        let log_a = self.arity.trailing_zeros() as usize;
        assert_eq!(1usize << log_a, self.arity);
        let k0 = self.k_lo();
        assert_eq!(k0, self.k_hi());
        let (d_rep, rem) = crate::ct::u32_div_mod_small_nodiv(k0 as u32, log_a);
        assert_eq!(rem, 0);
        kary_radices(self.arity, d_rep as usize, self.tau)
    }

    #[inline]
    pub const fn wit_bits(&self) -> usize {
        match self.mode {
            V5WitnessMode::F2Mq => self.n_dim,
            V5WitnessMode::F16Mq => 4 * self.n_dim,
            V5WitnessMode::F4MinRank => {
                2 * (self.m_dim * self.r_rank + self.r_rank * (self.n_dim - self.r_rank))
            }
        }
    }

    #[inline]
    pub const fn wit_bytes(&self) -> usize {
        self.wit_bits().div_ceil(8)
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
        match self.mode {
            V5WitnessMode::F2Mq => self.m_dim,
            V5WitnessMode::F16Mq => 4 * self.m_dim,
            V5WitnessMode::F4MinRank => 2 * self.k_par,
        }
    }

    #[inline]
    pub const fn syn_bytes(&self) -> usize {
        self.syn_bits().div_ceil(8)
    }

    #[inline]
    pub const fn ell_vole(&self) -> usize {
        match self.engine {
            V5EngineKind::TcithSubfieldQs => self.wit_padded_bits(),
            // Phase 5.1 Theorem P5-5A.5: 144-bit H_chk (`18 B`) + 136-bit GF(2^136) QS (`17 B`) = 280 bits
            _ => self.wit_padded_bits() + 280,
        }
    }

    #[inline]
    pub const fn ell_bytes(&self) -> usize {
        match self.engine {
            V5EngineKind::TcithSubfieldQs => self.wit_bytes() + 17,
            _ => self.ell_vole() / 8,
        }
    }

    #[inline]
    pub const fn pk_bytes(&self) -> usize {
        32 + self.syn_bytes()
    }

    #[inline]
    pub const fn sk_bytes(&self) -> usize {
        96 + self.pk_bytes()
    }

    #[inline]
    pub const fn sig_bytes(&self) -> usize {
        match self.engine {
            V5EngineKind::TcithSubfieldQs => {
                16 + 4
                    + 32
                    + self.tau * self.wit_bytes()
                    + self.tau * 17
                    + self.t_open * 16
                    + self.tau * 32
            }
            _ => {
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
    }
}

// --- Toy Sets (All 3 Engines) ---
pub const INKPOOL_V5_MQ2_BTREE_TOY: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ2-BTree-Toy",
    engine: V5EngineKind::MergedBTreeVole,
    mode: V5WitnessMode::F2Mq,
    m_dim: 40,
    n_dim: 40,
    r_rank: 0,
    k_par: 40,
    tau: 6,
    k_depths: [5, 5, 5, 5, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 25,
    w_grind: 3,
    arity: 2,
};

pub const INKPOOL_V5_MQ2_TCITH_TOY: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ2-TCitH-Toy",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 40,
    n_dim: 40,
    r_rank: 0,
    k_par: 40,
    tau: 6,
    k_depths: [5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 25,
    w_grind: 3,
    arity: 2,
};

pub const INKPOOL_V5_MQ2_K4_TOY: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ2-K4-Toy",
    engine: V5EngineKind::KaryMergedVole,
    mode: V5WitnessMode::F2Mq,
    m_dim: 40,
    n_dim: 40,
    r_rank: 0,
    k_par: 40,
    tau: 6,
    k_depths: [4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 37,
    w_grind: 3,
    arity: 4,
};

// --- 128-Bit Surviving Production Sets ---
pub const INKPOOL_V5_MQ16_TURBO_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ16-Turbo-128",
    engine: V5EngineKind::MergedBTreeVole,
    mode: V5WitnessMode::F16Mq,
    m_dim: 52,
    n_dim: 52,
    r_rank: 0,
    k_par: 52,
    tau: 12,
    k_depths: [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0],
    t_open: 104,
    w_grind: 9,
    arity: 2,
};

pub const INKPOOL_V5_MQ2_TURBO_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ2-Turbo-128",
    engine: V5EngineKind::MergedBTreeVole,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 12,
    k_depths: [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0],
    t_open: 104,
    w_grind: 9,
    arity: 2,
};

pub const INKPOOL_V5_MR4_TURBO_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MR4-Turbo-128",
    engine: V5EngineKind::MergedBTreeVole,
    mode: V5WitnessMode::F4MinRank,
    m_dim: 25,
    n_dim: 25,
    r_rank: 3,
    k_par: 141,
    tau: 12,
    k_depths: [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0],
    t_open: 104,
    w_grind: 9,
    arity: 2,
};

pub const INKPOOL_V5_TCITH_TURBO_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-TCitH-Turbo-128",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F16Mq,
    m_dim: 52,
    n_dim: 52,
    r_rank: 0,
    k_par: 52,
    tau: 12,
    k_depths: [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 0, 0, 0, 0],
    t_open: 115,
    w_grind: 8,
    arity: 2,
};

pub const INKPOOL_V5_TCITH_COMPACT_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-TCitH-Compact-128",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 7,
    k_depths: [17, 17, 17, 17, 17, 17, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 106,
    w_grind: 16,
    arity: 2,
};

/// Phase 5.1 Strictly Unmerged `TCitH` `tau = 6` FloorBreaker (`PK = 53 B`, `Sig = 2,120 B < 2,130 B < 2,132 B`!).
pub const INKPOOL_V5_MQ2_FLOORBREAKER_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ2-FloorBreaker-128",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 6,
    k_depths: [19, 19, 19, 19, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 103,
    w_grind: 20,
    arity: 2,
};

/// Phase 7D Target A (`(7, 18, 98)`, `2,110 B`, `1,835,008` leaves, `w_grind = 9`).
pub const INKPOOL_V7_MQ2_7X18_2110: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v7-MQ2-7x18-2110",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 7,
    k_depths: [18, 18, 18, 18, 18, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 98,
    w_grind: 9,
    arity: 2,
};

/// Phase 7D Frontier (`(7, 19, 97)`, `2,094 B`, `3,670,016` leaves, `w_grind = 2`).
pub const INKPOOL_V7_MQ2_7X19_2094: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v7-MQ2-7x19-2094",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 7,
    k_depths: [19, 19, 19, 19, 19, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 97,
    w_grind: 2,
    arity: 2,
};

/// Phase 7D Target B (`(6, 20, 101)`, `2,088 B`, `6,291,456` leaves, `w_grind = 14`).
pub const INKPOOL_V7_MQ2_6X20_2088: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v7-MQ2-6x20-2088",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 6,
    k_depths: [20, 20, 20, 20, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 101,
    w_grind: 14,
    arity: 2,
};

/// Phase 7D Global `L <= 2^24` Optimum (`(6, 21, 99)`, `2,056 B`, `12,582,912` leaves, `w_grind = 8`).
pub const INKPOOL_V7_MQ2_6X21_2056: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v7-MQ2-6x21-2056",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 6,
    k_depths: [21, 21, 21, 21, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 99,
    w_grind: 8,
    arity: 2,
};

/// Phase 7D Hardened Merged (`(6, 19, 96)`, `MergedBTreeVole`, `2,116 B`, `3,145,728` leaves, `w_grind = 15`).
pub const INKPOOL_V7_MQ2_MERGED67_6X19_2116: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v7-MQ2-Merged67-6x19-2116",
    engine: V5EngineKind::MergedBTreeVole,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 6,
    k_depths: [19, 19, 19, 19, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 96,
    w_grind: 15,
    arity: 2,
};

/// Phase 7E NIST Cat-1 Hardened `F_4`-MinRank (`28x28, r=3, k=159`, `wit = 318b / 40B`, `PK = 72B`, `Sig = 3,000B`).
pub const INKPOOL_V7_MR4_CAT1_TURBO: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v7-MR4-Cat1-Turbo",
    engine: V5EngineKind::MergedBTreeVole,
    mode: V5WitnessMode::F4MinRank,
    m_dim: 28,
    n_dim: 28,
    r_rank: 3,
    k_par: 159,
    tau: 12,
    k_depths: [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0],
    t_open: 104,
    w_grind: 9,
    arity: 2,
};

/// Phase 8 Streaming Compact `(7, 19, 98)` (`PK = 53 B`, `Sig = 2,110 B`, `w_grind = 2`, `13.72M` trials).
pub const INKPOOL_V8_MQ2_7X19_T98: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v8-MQ2-7x19-T98",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 7,
    k_depths: [19, 19, 19, 19, 19, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 98,
    w_grind: 2,
    arity: 2,
};

/// Phase 8 Streaming Compact `(6, 21, 101)` (`PK = 53 B`, `Sig = 2,088 B`, `w_grind = 8`, `8.28M` trials).
pub const INKPOOL_V8_MQ2_6X21_T101: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v8-MQ2-6x21-T101",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168,
    n_dim: 168,
    r_rank: 0,
    k_par: 168,
    tau: 6,
    k_depths: [21, 21, 21, 21, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 101,
    w_grind: 8,
    arity: 2,
};

/// Phase 8 `192`-Variable `F_2-MQ` Compact `(6, 21, 101)` (`24 B` witness, `PK = 56 B`, `Sig = 2,106 B <= 2,115 B`, `8.28M` trials).
pub const INKPOOL_V8_MQ2_192VAR: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v8-MQ2-192var",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 192,
    n_dim: 192,
    r_rank: 0,
    k_par: 192,
    tau: 6,
    k_depths: [21, 21, 21, 21, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 101,
    w_grind: 8,
    arity: 2,
};

pub const INKPOOL_V7_TOY_TCITH_STREAM: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v7-Toy-TCitH-Stream",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 40,
    n_dim: 40,
    r_rank: 0,
    k_par: 40,
    tau: 4,
    k_depths: [10, 9, 9, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 20,
    w_grind: 2,
    arity: 2,
};

pub const INKPOOL_V7_TOY_MERGED_STREAM: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v7-Toy-Merged-Stream",
    engine: V5EngineKind::MergedBTreeVole,
    mode: V5WitnessMode::F2Mq,
    m_dim: 40,
    n_dim: 40,
    r_rank: 0,
    k_par: 40,
    tau: 4,
    k_depths: [10, 9, 9, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 20,
    w_grind: 2,
    arity: 2,
};

// ============================================================================
// Constant-Time Public-Matrix x Secret-Tag Linear Algebra (GF128 & GF136)
// ============================================================================

/// Constant-time PUBLIC packed binary matrix `h_packed (rows x cols)` times secret `tags[0..cols]` (`u128`).
/// Uses 8-bit PUBLIC byte-table indexing (256-entry L1-resident table -> `8x` speedup, `0` secret indexing!).
pub fn f2_mat_mul_tags128_public(
    h_packed: &[u8],
    rows: usize,
    row_stride_bytes: usize,
    cols: usize,
    tags: &[u128],
) -> Vec<u128> {
    assert_eq!(tags.len(), cols);
    let mut out = vec![0u128; rows];
    if rows == 0 || cols == 0 {
        return out;
    }

    let mut tab = [0u128; 256];
    let mut c = 0usize;
    while c + 8 <= cols {
        tab[0] = 0;
        for bit in 0..8 {
            let step = 1usize << bit;
            let tv = tags[c + bit];
            for prev in 0..step {
                tab[step + prev] = tab[prev] ^ tv;
            }
        }
        let byte_idx = c >> 3;
        for r in 0..rows {
            let b = h_packed[r * row_stride_bytes + byte_idx] as usize;
            out[r] ^= tab[b];
        }
        c += 8;
    }
    while c < cols {
        let tc = tags[c];
        let byte_idx = c >> 3;
        let bit_idx = c & 7;
        for r in 0..rows {
            if ((h_packed[r * row_stride_bytes + byte_idx] >> bit_idx) & 1) != 0 {
                out[r] ^= tc;
            }
        }
        c += 1;
    }
    out
}

/// Constant-time PUBLIC packed binary matrix `h_packed (rows x cols)` times `tags[0..cols]` (`Gf136`).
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

fn f16_mat_mul_chi136_public(
    mat_raw: &[u8],
    rows: usize,
    row_bytes: usize,
    cols: usize,
    chi: &[Gf136],
) -> Vec<Gf136> {
    assert_eq!(chi.len(), cols);
    let mut chi_tab = vec![[GF136_ZERO; 16]; cols];
    for c in 0..cols {
        let ck = chi[c];
        let c1 = gf136_scale_aes_ct(ck, OMEGA16_AES);
        let c2 = gf136_scale_aes_ct(ck, OMEGA16_AES_2);
        let c3 = gf136_scale_aes_ct(ck, OMEGA16_AES_3);
        let t = &mut chi_tab[c];
        t[0] = GF136_ZERO;
        t[1] = ck;
        t[2] = c1;
        t[3] = ck.xor(c1);
        t[4] = c2;
        t[5] = ck.xor(c2);
        t[6] = c1.xor(c2);
        t[7] = ck.xor(c1).xor(c2);
        t[8] = c3;
        t[9] = ck.xor(c3);
        t[10] = c1.xor(c3);
        t[11] = ck.xor(c1).xor(c3);
        t[12] = c2.xor(c3);
        t[13] = ck.xor(c2).xor(c3);
        t[14] = c1.xor(c2).xor(c3);
        t[15] = ck.xor(c1).xor(c2).xor(c3);
    }
    let mut out = vec![GF136_ZERO; rows];
    for r in 0..rows {
        let row = &mat_raw[r * row_bytes..(r + 1) * row_bytes];
        let mut acc = GF136_ZERO;
        for c in 0..cols {
            let b = row[c >> 1];
            let nib = if (c & 1) == 0 { b & 0x0F } else { (b >> 4) & 0x0F } as usize;
            acc = acc.xor(chi_tab[c][nib]);
        }
        out[r] = acc;
    }
    out
}

fn f4_at_mul_chi136_public(
    a_raw: &[u8],
    k_par: usize,
    row_bytes: usize,
    k_free: usize,
    chi: &[Gf136],
) -> Vec<Gf136> {
    let mut out = vec![GF136_ZERO; k_free];
    for r in 0..k_par {
        let ck = chi[r];
        let cz = gf136_scale_aes_ct(ck, ZETA4_AES);
        let lut = [GF136_ZERO, ck, cz, ck.xor(cz)];
        let row = &a_raw[r * row_bytes..(r + 1) * row_bytes];
        for (c, dst) in out.iter_mut().enumerate().take(k_free) {
            let b = row[c >> 2];
            let val = ((b >> (2 * (c & 3))) & 0x03) as usize;
            *dst = dst.xor(lut[val]);
        }
    }
    out
}

/// Exact rank over `F_4` (`x^2 + x + 1`, `0x7`) via strictly constant-time, fixed-schedule,
/// branchless, table-free Gaussian elimination (`APP-P5A-MR4-SIGN-CT-PIVOT` & `MED-P5A-MR4-WEAKKEY`).
/// - ZERO early pivot `break` / `continue` branches on secret entries
/// - ZERO secret-indexed table lookups (`F4_INV(a) = a ^ (a >> 1)` bitwise for `a in 0..4`)
/// - ZERO secret-dependent row swaps or elimination skips (fixed `0..cols` x `0..rows` schedule)
#[inline(never)]
pub fn rank_f4_matrix(mat: &[u8], rows: usize, cols: usize) -> usize {
    assert_eq!(mat.len(), rows * cols);
    let mut work: Vec<u8> = mat.iter().map(|&v| v & 3).collect();
    let mut used = vec![0u8; rows];
    let mut pivot_row = vec![0u8; cols];
    let mut rank = 0usize;

    for c in 0..cols {
        pivot_row.fill(0);
        let mut found = 0u8;
        for (r, used_r) in used.iter_mut().enumerate().take(rows) {
            let row_base = r * cols;
            let v = work[row_base + c] & 3;
            let nz = ct_barrier_u8(0u8.wrapping_sub((v & 1) | ((v >> 1) & 1)));
            let take = ct_barrier_u8(nz & (!*used_r) & (!found));
            *used_r |= take;
            found |= take;
            for (pj, &wj) in pivot_row.iter_mut().zip(&work[row_base..row_base + cols]) {
                *pj ^= wj & take;
            }
        }
        rank += (ct_barrier_u8(found) & 1) as usize;

        // Branchless `F_4` inverse: 0->0, 1->1, 2->3, 3->2 (`a ^ (a >> 1)`).
        // When `found == 0`, `pivot_row` is all-zero and `inv_p == 0`, making elimination a no-op.
        let piv_val = pivot_row[c] & 3;
        let inv_p = piv_val ^ (piv_val >> 1);
        for slot in &mut pivot_row {
            *slot = f4_mul_ct(*slot, inv_p);
        }

        for (r, &used_r) in used.iter().enumerate().take(rows) {
            let row_base = r * cols;
            let active = ct_barrier_u8((!used_r) & found);
            let fac = work[row_base + c] & active;
            for (wj, &pj) in work[row_base..row_base + cols].iter_mut().zip(&pivot_row) {
                *wj ^= f4_mul_ct(fac, pj);
            }
        }
    }
    rank
}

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

// ============================================================================
// Challenge-2 Grinding (supports arbitrary `b_chal_bits <= 256`, incl. 136b Merged/TCitH!)
// ============================================================================

struct GrindMatch {
    deltas: Vec<usize>,
    punctures: Vec<u32>,
    chal_gf136: Gf136,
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

fn check_grind_digest_v5(
    p: &Axis5ASignParams,
    dig: &[u8],
    kary_rads: Option<&[usize]>,
) -> Option<GrindMatch> {
    let pow_val = u32::from_le_bytes(dig[0..4].try_into().unwrap());
    if p.w_grind > 0 && (pow_val & ((1u32 << p.w_grind) - 1)) != 0 {
        return None;
    }
    let b_chal = p.b_chal_bits();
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
    if p.engine != V5EngineKind::TcithSubfieldQs && !any_nz {
        return None;
    }

    let cov_len = if let Some(rads) = kary_rads {
        count_kary_steiner_cover(&punctures, rads)
    } else {
        count_complete_btree_cover(p.total_leaves(), &punctures)
    };
    if cov_len > p.t_open {
        return None;
    }

    let mut chal17 = [0u8; 17];
    let copy_n = chal_slice.len().min(17);
    chal17[..copy_n].copy_from_slice(&chal_slice[..copy_n]);
    if b_chal < 136 {
        let full_b = b_chal >> 3;
        let rem_b = b_chal & 7;
        if rem_b != 0 {
            chal17[full_b] &= (1u8 << rem_b) - 1;
            for b in &mut chal17[(full_b + 1)..] {
                *b = 0;
            }
        } else {
            for b in &mut chal17[full_b..] {
                *b = 0;
            }
        }
    }
    let chal_gf136 = Gf136::from_bytes(&chal17);

    Some(GrindMatch {
        deltas,
        punctures,
        chal_gf136,
        cov_len,
    })
}

fn grind_pow_v5_4x_from(
    p: &Axis5ASignParams,
    param_tag: &[u8],
    c_2: &[u8; 32],
    kary_rads: Option<&[usize]>,
    start_nonce: u32,
) -> Option<(u32, GrindMatch)> {
    if start_nonce > u32::MAX - 3 {
        return None;
    }
    let n_bytes = 4 + p.b_chal_bits().div_ceil(8);
    let pref = ShortPrefix4x::<136>::new(&[b"InkPool-V5-Grind|", param_tag, c_2]);
    let mut dig = [0u8; 32];
    let w_mask = if p.w_grind == 0 { 0u32 } else { (1u32 << p.w_grind) - 1 };

    let mut nonce = start_nonce;
    loop {
        let st = pref.eval_u32_state_4x([nonce, nonce + 1, nonce + 2, nonce + 3]);
        for lane in 0..4 {
            if w_mask != 0 && ((st[0].0[lane] as u32) & w_mask) != 0 {
                continue;
            }
            ShortPrefix4x::<136>::extract_lane_bytes(&st, lane, &mut dig[..n_bytes]);
            if let Some(m) = check_grind_digest_v5(p, &dig[..n_bytes], kary_rads) {
                return Some((nonce + lane as u32, m));
            }
        }
        nonce = nonce.checked_add(4)?;
    }
}

fn grind_pow_v5_4x(
    p: &Axis5ASignParams,
    param_tag: &[u8],
    c_2: &[u8; 32],
    kary_rads: Option<&[usize]>,
) -> Option<(u32, GrindMatch)> {
    grind_pow_v5_4x_from(p, param_tag, c_2, kary_rads, 0)
}

struct SeqPosCursor {
    tau: usize,
    split_pos: usize,
    n_hi: usize,
    hi_reps: [u8; 16],
    pos: usize,
    rep_e: usize,
    vat_d: usize,
    sub_idx: usize,
}

impl SeqPosCursor {
    fn new(p: &Axis5ASignParams) -> Self {
        let k_lo = p.k_lo();
        let k_hi = p.k_hi();
        let n_lo = 1usize << k_lo;
        let split_pos = if k_lo == k_hi {
            usize::MAX
        } else {
            n_lo * p.tau
        };
        let mut hi_reps = [0u8; 16];
        let mut n_hi = 0usize;
        for (idx, &k) in p.k_slice().iter().enumerate() {
            if k == k_hi {
                hi_reps[n_hi] = idx as u8;
                n_hi += 1;
            }
        }
        Self {
            tau: p.tau,
            split_pos,
            n_hi,
            hi_reps,
            pos: 0,
            rep_e: 0,
            vat_d: 0,
            sub_idx: 0,
        }
    }

    #[inline(always)]
    fn next_rep_vat(&mut self) -> (usize, usize) {
        let out = (self.rep_e, self.vat_d);
        self.pos += 1;
        if self.pos < self.split_pos {
            self.rep_e += 1;
            if self.rep_e == self.tau {
                self.rep_e = 0;
                self.vat_d += 1;
            }
        } else if self.pos == self.split_pos {
            self.sub_idx = 0;
            self.rep_e = self.hi_reps[0] as usize;
            self.vat_d += 1;
        } else {
            self.sub_idx += 1;
            if self.sub_idx == self.n_hi {
                self.sub_idx = 0;
                self.vat_d += 1;
            }
            self.rep_e = self.hi_reps[self.sub_idx] as usize;
        }
        out
    }
}

/// Streaming carry-based `O(L)` binary aggregation (`2(N - 1)` vector XORs instead of `K*N/2`)
/// computing both `total = XOR_d m_d` and `acc[e, beta] = XOR_{d: bit_beta(d)=1} m_d` in strict
/// monotonic `d = 0..2^{k_e}-1` order across `tau` interleaved repetitions (`< 15 KiB` RAM).
pub struct CarryBinAgg {
    tau: usize,
    ell_b: usize,
    nw: usize,
    k_depths: [usize; 16],
    k_hi: usize,
    pending: Vec<u64>,
    acc: Vec<u64>,
    total: Vec<u64>,
}

impl CarryBinAgg {
    pub fn new(tau: usize, k_slice: &[usize], ell_b: usize) -> Self {
        assert!((1..=16).contains(&tau) && k_slice.len() == tau);
        let nw = ell_b.div_ceil(8).max(1);
        let k_hi = *k_slice.iter().max().unwrap();
        let mut k_depths = [0usize; 16];
        k_depths[..tau].copy_from_slice(k_slice);
        Self {
            tau,
            ell_b,
            nw,
            k_depths,
            k_hi,
            pending: vec![0u64; tau * k_hi * nw],
            acc: vec![0u64; tau * k_hi * nw],
            total: vec![0u64; tau * nw],
        }
    }

    #[inline]
    pub fn reset(&mut self) {
        self.pending.fill(0);
        self.acc.fill(0);
        self.total.fill(0);
    }

    #[inline(always)]
    fn load_words<const NW: usize>(ell_b: usize, leaf: &[u8]) -> [u64; NW] {
        let mut out = [0u64; NW];
        let full = ell_b >> 3;
        for (i, w) in out.iter_mut().enumerate().take(full) {
            let bo = 8 * i;
            *w = u64::from_le_bytes(leaf[bo..bo + 8].try_into().unwrap());
        }
        let tail = ell_b & 7;
        if tail != 0 {
            let mut buf = [0u8; 8];
            let bo = 8 * full;
            buf[..tail].copy_from_slice(&leaf[bo..bo + tail]);
            out[full] = u64::from_le_bytes(buf);
        }
        out
    }

    #[inline(always)]
    fn push_words<const NW: usize>(&mut self, e: usize, d: usize, mut cur: [u64; NW]) {
        let k_e = self.k_depths[e];
        let rep_base = e * self.k_hi * NW;
        let mut lvl = 0usize;
        let mut ds = d;
        while (ds & 1) != 0 && lvl < k_e {
            let slot = rep_base + lvl * NW;
            for (w, cw) in cur.iter_mut().enumerate().take(NW) {
                self.acc[slot + w] ^= *cw;
                *cw ^= self.pending[slot + w];
            }
            ds >>= 1;
            lvl += 1;
        }
        if lvl < k_e {
            let slot = rep_base + lvl * NW;
            self.pending[slot..slot + NW].copy_from_slice(&cur);
        } else {
            let tslot = e * NW;
            self.total[tslot..tslot + NW].copy_from_slice(&cur);
        }
    }

    fn push_dyn(&mut self, e: usize, d: usize, leaf: Option<&[u8]>) {
        let nw = self.nw;
        let mut cur = vec![0u64; nw];
        if let Some(bytes) = leaf {
            let full = self.ell_b >> 3;
            for (i, w) in cur.iter_mut().enumerate().take(full) {
                let bo = 8 * i;
                *w = u64::from_le_bytes(bytes[bo..bo + 8].try_into().unwrap());
            }
            let tail = self.ell_b & 7;
            if tail != 0 {
                let mut buf = [0u8; 8];
                let bo = 8 * full;
                buf[..tail].copy_from_slice(&bytes[bo..bo + tail]);
                cur[full] = u64::from_le_bytes(buf);
            }
        }
        let k_e = self.k_depths[e];
        let rep_base = e * self.k_hi * nw;
        let mut lvl = 0usize;
        let mut ds = d;
        while (ds & 1) != 0 && lvl < k_e {
            let slot = rep_base + lvl * nw;
            for (w, cw) in cur.iter_mut().enumerate().take(nw) {
                self.acc[slot + w] ^= *cw;
                *cw ^= self.pending[slot + w];
            }
            ds >>= 1;
            lvl += 1;
        }
        if lvl < k_e {
            let slot = rep_base + lvl * nw;
            self.pending[slot..slot + nw].copy_from_slice(&cur);
        } else {
            let tslot = e * nw;
            self.total[tslot..tslot + nw].copy_from_slice(&cur);
        }
    }

    #[inline(always)]
    pub fn push_leaf(&mut self, e: usize, d: usize, leaf: &[u8]) {
        let ell_b = self.ell_b;
        match self.nw {
            3 => {
                let w = Self::load_words::<3>(ell_b, leaf);
                self.push_words::<3>(e, d, w);
            }
            5 => {
                let w = Self::load_words::<5>(ell_b, leaf);
                self.push_words::<5>(e, d, w);
            }
            6 => {
                let w = Self::load_words::<6>(ell_b, leaf);
                self.push_words::<6>(e, d, w);
            }
            7 => {
                let w = Self::load_words::<7>(ell_b, leaf);
                self.push_words::<7>(e, d, w);
            }
            9 => {
                let w = Self::load_words::<9>(ell_b, leaf);
                self.push_words::<9>(e, d, w);
            }
            10 => {
                let w = Self::load_words::<10>(ell_b, leaf);
                self.push_words::<10>(e, d, w);
            }
            _ => self.push_dyn(e, d, Some(leaf)),
        }
    }

    #[inline(always)]
    pub fn push_zero(&mut self, e: usize, d: usize) {
        match self.nw {
            3 => self.push_words::<3>(e, d, [0u64; 3]),
            5 => self.push_words::<5>(e, d, [0u64; 5]),
            6 => self.push_words::<6>(e, d, [0u64; 6]),
            7 => self.push_words::<7>(e, d, [0u64; 7]),
            9 => self.push_words::<9>(e, d, [0u64; 9]),
            10 => self.push_words::<10>(e, d, [0u64; 10]),
            _ => self.push_dyn(e, d, None),
        }
    }

    /// Converts verifier `C_beta = XOR_{d != delta} d_beta * m_d` into
    /// `Q_beta = XOR_{d != delta} (d ^ delta)_beta * m_d` via `if delta_beta == 1 { acc ^= total }`.
    pub fn finalize_verifier(&mut self, deltas: &[usize]) {
        let nw = self.nw;
        for (e, &delta) in deltas.iter().enumerate().take(self.tau) {
            let k_e = self.k_depths[e];
            let tslot = e * nw;
            let rep_base = e * self.k_hi * nw;
            for beta in 0..k_e {
                if ((delta >> beta) & 1) != 0 {
                    let slot = rep_base + beta * nw;
                    for w in 0..nw {
                        self.acc[slot + w] ^= self.total[tslot + w];
                    }
                }
            }
        }
    }

    #[inline]
    fn write_words_bytes(&self, word_base: usize, dst: &mut [u8]) {
        debug_assert_eq!(dst.len(), self.ell_b);
        let full = self.ell_b >> 3;
        for i in 0..full {
            let bo = 8 * i;
            dst[bo..bo + 8].copy_from_slice(&self.words_slice()[word_base + i].to_le_bytes());
        }
        let tail = self.ell_b & 7;
        if tail != 0 {
            let bo = 8 * full;
            dst[bo..bo + tail].copy_from_slice(&self.words_slice()[word_base + full].to_le_bytes()[..tail]);
        }
    }

    #[inline(always)]
    fn words_slice(&self) -> &[u64] {
        &self.acc
    }

    #[inline]
    pub fn write_total_bytes(&self, e: usize, dst: &mut [u8]) {
        debug_assert_eq!(dst.len(), self.ell_b);
        let base = e * self.nw;
        let full = self.ell_b >> 3;
        for i in 0..full {
            let bo = 8 * i;
            dst[bo..bo + 8].copy_from_slice(&self.total[base + i].to_le_bytes());
        }
        let tail = self.ell_b & 7;
        if tail != 0 {
            let bo = 8 * full;
            dst[bo..bo + tail].copy_from_slice(&self.total[base + full].to_le_bytes()[..tail]);
        }
    }

    #[inline]
    pub fn write_col_bytes(&self, e: usize, beta: usize, dst: &mut [u8]) {
        let base = (e * self.k_hi + beta) * self.nw;
        self.write_words_bytes(base, dst);
    }
}

#[inline]
fn extract_tcith_rep_tags(
    agg: &CarryBinAgg,
    e: usize,
    k_e: usize,
    wb: usize,
    wbits: usize,
    tags: &mut [Gf136],
) -> Gf136 {
    let mut col_buf = vec![0u8; agg.ell_b];
    let mut qs_acc = GF136_ZERO;
    for beta in 0..k_e {
        agg.write_col_bytes(e, beta, &mut col_buf);
        let col = &col_buf[..wb];
        let bit_val = 1u128 << beta;
        for (w, slot) in tags.iter_mut().enumerate().take(wbits) {
            let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
            slot.lo |= bit.wrapping_neg() & bit_val;
        }
        let qs_b = Gf136::from_bytes(col_buf[wb..wb + 17].try_into().unwrap());
        qs_acc = qs_acc.xor(gf136_mul_bounded_ct::<3>(qs_b, Gf136::from_u32(1u32 << beta)));
    }
    qs_acc
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn flush_opened_leaves_1x(
    param_tag: &[u8],
    salt16: &[u8; 16],
    wb: usize,
    ell_b: usize,
    out_len: usize,
    spare_mask: u8,
    b_len: usize,
    b_idx: &[usize; 4],
    b_pos: &[usize; 4],
    b_rep: &[usize; 4],
    b_vat: &[usize; 4],
    seeds: &[[u8; 16]],
    seed_base: usize,
    o0: &mut [u8],
    chunk_coms: &mut [u8],
    agg: &mut CarryBinAgg,
) {
    for j in 0..b_len {
        let pos_le = (b_pos[j] as u32).to_le_bytes();
        shake128_once(
            &[
                b"InkPool-V5-Leaf|",
                param_tag,
                salt16,
                &pos_le,
                &seeds[b_pos[j] - seed_base],
            ],
            o0,
        );
        if spare_mask != 0xFF {
            o0[wb - 1] &= spare_mask;
        }
        agg.push_leaf(b_rep[j], b_vat[j], &o0[..ell_b]);
        let dst_off = 32 * b_idx[j];
        chunk_coms[dst_off..dst_off + 32].copy_from_slice(&o0[ell_b..out_len]);
    }
}

// ============================================================================
// Unified Axis 5A Signature Engine (`Axis5ASign`)
// ============================================================================

#[inline(always)]
fn gf136_mul_active_b(active_b: usize, a: Gf136, b: Gf136) -> Gf136 {
    match active_b {
        1 => gf136_mul_bounded_ct::<1>(a, b),
        2 => gf136_mul_bounded_ct::<2>(a, b),
        _ => gf136_mul_bounded_ct::<3>(a, b),
    }
}

fn squeeze_gf136_xof(xof: &mut Shake256, out: &mut [Gf136]) {
    let mut buf = [0u8; 17];
    for slot in out.iter_mut() {
        xof.squeeze(&mut buf);
        *slot = Gf136::from_bytes(&buf);
    }
}

pub struct Axis5ASign {
    params: Axis5ASignParams,
    param_tag: Vec<u8>,
}

impl Axis5ASign {
    pub fn new(params: Axis5ASignParams) -> Self {
        params.validate();
        let mut param_tag = Vec::with_capacity(params.name.len() + 1);
        param_tag.extend_from_slice(params.name.as_bytes());
        param_tag.push(b'|');
        Self { params, param_tag }
    }

    #[inline]
    pub const fn params(&self) -> &Axis5ASignParams {
        &self.params
    }

    /// Validated secret-key import boundary: verifies length, transcript hash `tr`, public syndrome
    /// consistency, and (for `F4MinRank`) exact full-rank `rank_f4_matrix(S) == r_rank` in constant time.
    /// Signing (`sign_with_rand` / `sign_merged`) assumes keys validated at keygen or import boundary
    /// and never invokes Gaussian elimination per signature (`APP-P5A-MR4-SIGN-CT-PIVOT`).
    pub fn validate_secret_key(&self, sk: &[u8]) -> bool {
        let p = &self.params;
        if sk.len() != p.sk_bytes() {
            return false;
        }
        let mut seed_w = [0u8; 32];
        seed_w.copy_from_slice(&sk[32..64]);
        let tr = &sk[64..96];
        let pk = &sk[96..];
        let expected_tr = shake256_32(&[b"InkPool-V5-PK|", &self.param_tag, pk]);
        let mut ok = ct_eq_u8_slice(tr, &expected_tr);
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk[0..32]);
        let y_stored = &pk[32..];
        let y_expected = match p.mode {
            V5WitnessMode::F2Mq => {
                let (xb, _) = self.sample_mq2_witness(&seed_w);
                self.eval_mq2_stream_ct(&seed_h, &xb)
            }
            V5WitnessMode::F16Mq => {
                let (fp, ll, rb) = self.expand_mq16(&seed_h);
                let (xe, _) = self.sample_mq16_witness(&seed_w);
                self.eval_mq16_ct(&fp, &ll, rb, &xe)
            }
            V5WitnessMode::F4MinRank => {
                let (ar, rb, kf) = self.expand_mr4_right_a(&seed_h);
                let (sm, cm, _) = self.sample_mr4_witness(&seed_w);
                let rk = rank_f4_matrix(&sm, p.m_dim, p.r_rank);
                let full_rk = crate::ct::ct_eq_u32(rk as u32, p.r_rank as u32) as u8;
                ok &= full_rk;
                self.eval_mr4_syndrome_ct(&ar, rb, kf, &sm, &cm)
            }
        };
        ok &= ct_eq_u8_slice(y_stored, &y_expected);
        ct_barrier_u8(ok) == 0xFF
    }

    // --- Witness & Public Key Evaluators ---
    fn mq2_row_xof(&self, seed_h: &[u8; 32]) -> Shake256 {
        let mut xof = Shake256::new();
        xof.absorb(b"InkPool-V5-MQ2F|");
        xof.absorb(&self.param_tag);
        xof.absorb(seed_h);
        xof
    }

    fn eval_mq2_stream_ct(&self, seed_h: &[u8; 32], x_bits: &[u8]) -> Vec<u8> {
        let p = &self.params;
        let row_bytes = p.m_dim.div_ceil(8);
        let mut xof = self.mq2_row_xof(seed_h);
        let mut row = vec![0u8; row_bytes];
        let mut y = vec![0u8; row_bytes];
        for i in 0..p.n_dim {
            let xi = x_bits[i];
            for &xj in &x_bits[(i + 1)..p.n_dim] {
                xof.squeeze(&mut row);
                let m_ij = ct_bit_to_mask_u8(xi & xj);
                for b in 0..row_bytes {
                    y[b] ^= row[b] & m_ij;
                }
            }
        }
        for &xi in x_bits.iter().take(p.n_dim) {
            xof.squeeze(&mut row);
            let m_i = ct_bit_to_mask_u8(xi);
            for b in 0..row_bytes {
                y[b] ^= row[b] & m_i;
            }
        }
        let rem = p.m_dim & 7;
        if rem != 0 {
            y[row_bytes - 1] &= (1u8 << rem) - 1;
        }
        y
    }

    fn build_f2_chi_nibble_tables(chi_all: &[Gf136], tau: usize, m: usize, rb: usize) -> Vec<[Gf136; 16]> {
        let n_nib = rb * 2;
        let mut tabs = vec![[GF136_ZERO; 16]; tau * n_nib];
        for e in 0..tau {
            let chi = &chi_all[e * m..(e + 1) * m];
            for byte_idx in 0..rb {
                for half in 0..2usize {
                    let bit_base = byte_idx * 8 + half * 4;
                    let tab = &mut tabs[e * n_nib + 2 * byte_idx + half];
                    for bit in 0..4usize {
                        let col = bit_base + bit;
                        let val = if col < m { chi[col] } else { GF136_ZERO };
                        let step = 1usize << bit;
                        for prev in 0..step {
                            tab[step + prev] = tab[prev].xor(val);
                        }
                    }
                }
            }
        }
        tabs
    }

    #[inline]
    fn eval_f2_row_nibble(row: &[u8], tab: &[[Gf136; 16]]) -> Gf136 {
        let mut acc = GF136_ZERO;
        for (byte_idx, &b_u8) in row.iter().enumerate() {
            let b = b_u8 as usize;
            acc = acc
                .xor(tab[2 * byte_idx][b & 0x0F])
                .xor(tab[2 * byte_idx + 1][b >> 4]);
        }
        acc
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

    fn expand_mq16(&self, seed_h: &[u8; 32]) -> (Vec<u8>, Vec<u8>, usize) {
        let p = &self.params;
        let n_pairs = (p.n_dim * (p.n_dim + 1)) / 2;
        let row_bytes = p.m_dim.div_ceil(2);
        let mut raw = vec![0u8; (n_pairs + p.n_dim) * row_bytes];
        shake256_once(&[b"InkPool-V5-MQ16F|", &self.param_tag, seed_h], &mut raw);
        let l_lin = raw.split_off(n_pairs * row_bytes);
        (raw, l_lin, row_bytes)
    }

    fn sample_mq16_witness(&self, seed_w: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let mut raw = vec![0u8; p.wit_bytes()];
        shake256_once(&[b"InkPool-V5-MQ16W|", &self.param_tag, seed_w], &mut raw);
        if (p.n_dim & 1) != 0 {
            raw[p.wit_bytes() - 1] &= 0x0F;
        }
        let mut elems = vec![0u8; p.n_dim];
        for i in 0..p.n_dim {
            let b = raw[i >> 1];
            elems[i] = if (i & 1) == 0 { b & 0x0F } else { (b >> 4) & 0x0F };
        }
        (elems, raw)
    }

    fn eval_mq16_ct(&self, f_pairs: &[u8], l_lin: &[u8], row_bytes: usize, x_elems: &[u8]) -> Vec<u8> {
        let p = &self.params;
        let mut y = vec![0u8; p.m_dim];
        let mut idx = 0usize;
        for i in 0..p.n_dim {
            let xi = x_elems[i];
            let l_row = &l_lin[i * row_bytes..(i + 1) * row_bytes];
            for k in 0..p.m_dim {
                let b = l_row[k >> 1];
                let lk = if (k & 1) == 0 { b & 0x0F } else { (b >> 4) & 0x0F };
                y[k] ^= f16_mul_ct(lk, xi);
            }
            for &xj in &x_elems[i..p.n_dim] {
                let xij = f16_mul_ct(xi, xj);
                let f_row = &f_pairs[idx * row_bytes..(idx + 1) * row_bytes];
                for k in 0..p.m_dim {
                    let b = f_row[k >> 1];
                    let fk = if (k & 1) == 0 { b & 0x0F } else { (b >> 4) & 0x0F };
                    y[k] ^= f16_mul_ct(fk, xij);
                }
                idx += 1;
            }
        }
        let mut out = vec![0u8; row_bytes];
        for k in 0..p.m_dim {
            if (k & 1) == 0 {
                out[k >> 1] |= y[k];
            } else {
                out[k >> 1] |= y[k] << 4;
            }
        }
        out
    }

    fn expand_mr4_right_a(&self, seed_h: &[u8; 32]) -> (Vec<u8>, usize, usize) {
        let p = &self.params;
        let k_free = p.m_dim * p.n_dim - p.k_par;
        let row_bytes = (2 * k_free).div_ceil(8);
        let mut raw = vec![0u8; p.k_par * row_bytes];
        shake256_once(&[b"InkPool-V5-MR4A|", &self.param_tag, seed_h], &mut raw);
        (raw, row_bytes, k_free)
    }

    fn sample_mr4_witness(&self, seed_w: &[u8; 32]) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
        let s_cnt = m * r;
        let cp_cnt = r * (n - r);
        let mut raw_s = vec![0u8; (2 * s_cnt).div_ceil(8)];
        let mut raw_cp = vec![0u8; (2 * cp_cnt).div_ceil(8)];
        shake256_once(&[b"InkPool-V5-MR4S|", &self.param_tag, seed_w], &mut raw_s);
        shake256_once(&[b"InkPool-V5-MR4C|", &self.param_tag, seed_w], &mut raw_cp);

        let mut s_mat = vec![0u8; s_cnt];
        for idx in 0..s_cnt {
            let b0 = (raw_s[(2 * idx) >> 3] >> ((2 * idx) & 7)) & 1;
            let b1 = (raw_s[(2 * idx + 1) >> 3] >> ((2 * idx + 1) & 7)) & 1;
            s_mat[idx] = b0 | (b1 << 1);
        }
        let mut cp_mat = vec![0u8; cp_cnt];
        for idx in 0..cp_cnt {
            let b0 = (raw_cp[(2 * idx) >> 3] >> ((2 * idx) & 7)) & 1;
            let b1 = (raw_cp[(2 * idx + 1) >> 3] >> ((2 * idx + 1) & 7)) & 1;
            cp_mat[idx] = b0 | (b1 << 1);
        }

        let mut w_bytes = vec![0u8; p.wit_bytes()];
        let mut bit_pos = 0usize;
        for &v in s_mat.iter().chain(cp_mat.iter()) {
            w_bytes[bit_pos >> 3] |= (v & 1) << (bit_pos & 7);
            bit_pos += 1;
            w_bytes[bit_pos >> 3] |= ((v >> 1) & 1) << (bit_pos & 7);
            bit_pos += 1;
        }
        (s_mat, cp_mat, w_bytes)
    }

    fn eval_mr4_syndrome_ct(
        &self,
        a_raw: &[u8],
        row_bytes: usize,
        k_free: usize,
        s_mat: &[u8],
        cp_mat: &[u8],
    ) -> Vec<u8> {
        let p = &self.params;
        let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
        let mut e_flat = vec![0u8; m * n];
        for i in 0..m {
            for a in 0..r {
                e_flat[i * n + a] = s_mat[i * r + a];
            }
            for j in 0..(n - r) {
                let mut acc = 0u8;
                for a in 0..r {
                    acc ^= f4_mul_ct(s_mat[i * r + a], cp_mat[a * (n - r) + j]);
                }
                e_flat[i * n + r + j] = acc;
            }
        }
        let mut y_bytes = vec![0u8; p.syn_bytes()];
        for row_i in 0..p.k_par {
            let mut acc = e_flat[row_i];
            let a_row = &a_raw[row_i * row_bytes..(row_i + 1) * row_bytes];
            for c_i in 0..k_free {
                let av = (a_row[c_i >> 2] >> (2 * (c_i & 3))) & 0x03;
                acc ^= f4_mul_ct(av, e_flat[p.k_par + c_i]);
            }
            y_bytes[(2 * row_i) >> 3] |= (acc & 1) << ((2 * row_i) & 7);
            y_bytes[(2 * row_i + 1) >> 3] |= ((acc >> 1) & 1) << ((2 * row_i + 1) & 7);
        }
        y_bytes
    }

    fn derive_full_rank_mr4_seed(&self, seed_w: &[u8; 32]) -> ([u8; 32], Vec<u8>, Vec<u8>) {
        let p = &self.params;
        let mut cur_seed = *seed_w;
        for _ in 0..128 {
            let (sm, cm, _) = self.sample_mr4_witness(&cur_seed);
            if rank_f4_matrix(&sm, p.m_dim, p.r_rank) == p.r_rank {
                return (cur_seed, sm, cm);
            }
            cur_seed = shake256_32(&[b"InkPool-V5-MR4ReSeed|", &self.param_tag, &cur_seed]);
        }
        panic!("MR4 full-rank witness derivation failed after 128 iterations");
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

        let y_bytes = match p.mode {
            V5WitnessMode::F2Mq => {
                let (xb, _) = self.sample_mq2_witness(&seed_w);
                self.eval_mq2_stream_ct(&seed_h, &xb)
            }
            V5WitnessMode::F16Mq => {
                let (fp, ll, rb) = self.expand_mq16(&seed_h);
                let (xe, _) = self.sample_mq16_witness(&seed_w);
                self.eval_mq16_ct(&fp, &ll, rb, &xe)
            }
            V5WitnessMode::F4MinRank => {
                let (ar, rb, kf) = self.expand_mr4_right_a(&seed_h);
                let (fr_seed, sm, cm) = self.derive_full_rank_mr4_seed(&seed_w);
                seed_w = fr_seed;
                self.eval_mr4_syndrome_ct(&ar, rb, kf, &sm, &cm)
            }
        };

        let mut pk = Vec::with_capacity(p.pk_bytes());
        pk.extend_from_slice(&seed_h);
        pk.extend_from_slice(&y_bytes);
        let tr = shake256_32(&[b"InkPool-V5-PK|", &self.param_tag, &pk]);

        let mut sk = Vec::with_capacity(p.sk_bytes());
        sk.extend_from_slice(&sk_master);
        sk.extend_from_slice(&seed_w);
        sk.extend_from_slice(&tr);
        sk.extend_from_slice(&pk);
        (pk, sk)
    }

    /// Standalone constant-time Merged-VOLE `GF(2^136)` QuickSilver core (Phase 5.1 Theorem P5-5A.5,
    /// also used by the 5,000-trial Dudect suite).
    pub fn quicksilver_merged_core_ct(
        &self,
        seed_h: &[u8; 32],
        seed_w: &[u8; 32],
        chi_eq: &[Gf136],
        v_wit_tags: &[Gf136],
        u_star: Gf136,
        v_star: Gf136,
    ) -> (Gf136, Gf136) {
        let p = &self.params;
        let mut a0_acc = v_star;
        let mut a1_acc = u_star;
        let active_b = p.b_chal_bits().div_ceil(8);
        let mul_tag = |a: Gf136, tag: Gf136| -> Gf136 {
            if active_b <= 4 {
                gf136_mul_bounded_ct::<4>(a, tag)
            } else if active_b <= 15 {
                gf136_mul_bounded_ct::<15>(a, tag)
            } else {
                gf136_mul_ct(a, tag)
            }
        };

        match p.mode {
            V5WitnessMode::F2Mq => {
                let (x_bits, _) = self.sample_mq2_witness(seed_w);
                let n = p.n_dim;
                let rb = p.m_dim.div_ceil(8);
                let tabs = Self::build_f2_chi_nibble_tables(chi_eq, 1, p.m_dim, rb);
                let mut xof = self.mq2_row_xof(seed_h);
                let mut row = vec![0u8; rb];
                for i in 0..n {
                    let mut r_i = GF136_ZERO;
                    let mut vr_i = GF136_ZERO;
                    for j in (i + 1)..n {
                        xof.squeeze(&mut row);
                        let wij = Self::eval_f2_row_nibble(&row, &tabs);
                        let mj = ct_bit_to_mask_u8(x_bits[j]);
                        r_i = r_i.xor(wij.and_mask_u8(mj));
                        vr_i = vr_i.xor(mul_tag(wij, v_wit_tags[j]));
                    }
                    let vi = v_wit_tags[i];
                    let mi = ct_bit_to_mask_u8(x_bits[i]);
                    a0_acc = a0_acc.xor(mul_tag(vr_i, vi));
                    a1_acc = a1_acc.xor(mul_tag(r_i, vi)).xor(vr_i.and_mask_u8(mi));
                }
                for &vi in v_wit_tags.iter().take(n) {
                    xof.squeeze(&mut row);
                    let lw_i = Self::eval_f2_row_nibble(&row, &tabs);
                    a1_acc = a1_acc.xor(mul_tag(lw_i, vi));
                }
            }
            V5WitnessMode::F16Mq => {
                let (f_pairs, l_lin, rb) = self.expand_mq16(seed_h);
                let (x_elems, _) = self.sample_mq16_witness(seed_w);
                let x_aes: Vec<u8> = x_elems.iter().map(|&v| emb16_aes_ct(v)).collect();
                let n = p.n_dim;
                let n_pairs = (n * (n + 1)) / 2;
                let w_pairs = f16_mat_mul_chi136_public(&f_pairs, n_pairs, rb, p.m_dim, chi_eq);
                let l_w = f16_mat_mul_chi136_public(&l_lin, n, rb, p.m_dim, chi_eq);
                let mut v_elem = vec![GF136_ZERO; n];
                for i in 0..n {
                    v_elem[i] = v_wit_tags[4 * i]
                        .xor(gf136_scale_aes_ct(v_wit_tags[4 * i + 1], OMEGA16_AES))
                        .xor(gf136_scale_aes_ct(v_wit_tags[4 * i + 2], OMEGA16_AES_2))
                        .xor(gf136_scale_aes_ct(v_wit_tags[4 * i + 3], OMEGA16_AES_3));
                }
                let mut idx = 0usize;
                for i in 0..n {
                    let wii = w_pairs[idx];
                    idx += 1;
                    let vi = v_elem[i];
                    let v_sq = mul_tag(vi, vi);
                    a0_acc = a0_acc.xor(gf136_mul_ct(wii, v_sq));
                    let mut r_i = GF136_ZERO;
                    let mut vr_i = GF136_ZERO;
                    for j in (i + 1)..n {
                        let wij = w_pairs[idx];
                        idx += 1;
                        r_i = r_i.xor(gf136_scale_aes_ct(wij, x_aes[j]));
                        vr_i = vr_i.xor(mul_tag(wij, v_elem[j]));
                    }
                    a0_acc = a0_acc.xor(mul_tag(vr_i, vi));
                    a1_acc = a1_acc
                        .xor(mul_tag(r_i, vi))
                        .xor(gf136_scale_aes_ct(vr_i, x_aes[i]))
                        .xor(mul_tag(l_w[i], vi));
                }
            }
            V5WitnessMode::F4MinRank => {
                let (a_raw, rb, k_free) = self.expand_mr4_right_a(seed_h);
                let (s_mat, cp_mat, _) = self.sample_mr4_witness(seed_w);
                let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
                let mut w_flat = Vec::with_capacity(m * n);
                w_flat.extend_from_slice(chi_eq);
                w_flat.extend_from_slice(&f4_at_mul_chi136_public(&a_raw, p.k_par, rb, k_free, chi_eq));

                let mut v_s = vec![GF136_ZERO; m * r];
                for idx in 0..(m * r) {
                    v_s[idx] = v_wit_tags[2 * idx]
                        .xor(gf136_scale_aes_ct(v_wit_tags[2 * idx + 1], ZETA4_AES));
                }
                let cp_base = 2 * m * r;
                let mut v_cp = vec![GF136_ZERO; r * (n - r)];
                for idx in 0..(r * (n - r)) {
                    v_cp[idx] = v_wit_tags[cp_base + 2 * idx]
                        .xor(gf136_scale_aes_ct(v_wit_tags[cp_base + 2 * idx + 1], ZETA4_AES));
                }
                for i in 0..m {
                    let w_row = i * n;
                    for a in 0..r {
                        let mut r_ia = GF136_ZERO;
                        let mut vr_ia = GF136_ZERO;
                        for j in 0..(n - r) {
                            let wij = w_flat[w_row + r + j];
                            let cp_aes = emb4_aes_ct(cp_mat[a * (n - r) + j]);
                            r_ia = r_ia.xor(gf136_scale_aes_ct(wij, cp_aes));
                            vr_ia = vr_ia.xor(mul_tag(wij, v_cp[a * (n - r) + j]));
                        }
                        let vs_ia = v_s[i * r + a];
                        let s_aes = emb4_aes_ct(s_mat[i * r + a]);
                        a0_acc = a0_acc.xor(mul_tag(vr_ia, vs_ia));
                        a1_acc = a1_acc
                            .xor(mul_tag(r_ia, vs_ia))
                            .xor(gf136_scale_aes_ct(vr_ia, s_aes))
                            .xor(mul_tag(w_flat[w_row + a], vs_ia));
                    }
                }
            }
        }
        (a0_acc, a1_acc)
    }

    /// Standalone constant-time TCitH `GF(2^136)` QuickSilver core (for 5,000-trial Dudect auditing).
    pub fn quicksilver_tcith_core_ct(
        &self,
        seed_h: &[u8; 32],
        seed_w: &[u8; 32],
        chi_all: &[Gf136],
        v_wit_all: &[Gf136],
        u_star_all: &[Gf136],
        v_star_all: &[Gf136],
    ) -> (Vec<Gf136>, Vec<Gf136>) {
        let p = &self.params;
        let (n, m, wbits) = (p.n_dim, p.m_dim, p.wit_bits());
        let mut a0_all = vec![GF136_ZERO; p.tau];
        let mut a1_all = vec![GF136_ZERO; p.tau];
        let active_b = p.k_hi().div_ceil(8);

        match p.mode {
            V5WitnessMode::F2Mq => {
                let (x_bits, _) = self.sample_mq2_witness(seed_w);
                let rb = m.div_ceil(8);
                let n_nib = rb * 2;
                let mut row = vec![0u8; rb];
                let mut e0 = 0usize;
                while e0 < p.tau {
                    let batch = (p.tau - e0).min(3);
                    let tabs = Self::build_f2_chi_nibble_tables(
                        &chi_all[e0 * m..(e0 + batch) * m],
                        batch,
                        m,
                        rb,
                    );
                    let mut a0_b = [GF136_ZERO; 3];
                    let mut a1_b = [GF136_ZERO; 3];
                    a0_b[..batch].copy_from_slice(&v_star_all[e0..(e0 + batch)]);
                    a1_b[..batch].copy_from_slice(&u_star_all[e0..(e0 + batch)]);
                    let mut xof = self.mq2_row_xof(seed_h);
                    for i in 0..n {
                        let mut r_b = [GF136_ZERO; 3];
                        let mut vr_b = [GF136_ZERO; 3];
                        for j in (i + 1)..n {
                            xof.squeeze(&mut row);
                            let mj = ct_bit_to_mask_u8(x_bits[j]);
                            for r in 0..batch {
                                let wij = Self::eval_f2_row_nibble(&row, &tabs[r * n_nib..(r + 1) * n_nib]);
                                r_b[r] = r_b[r].xor(wij.and_mask_u8(mj));
                                vr_b[r] = vr_b[r].xor(gf136_mul_active_b(
                                    active_b,
                                    wij,
                                    v_wit_all[(e0 + r) * wbits + j],
                                ));
                            }
                        }
                        let mi = ct_bit_to_mask_u8(x_bits[i]);
                        for r in 0..batch {
                            let vi = v_wit_all[(e0 + r) * wbits + i];
                            a0_b[r] = a0_b[r].xor(gf136_mul_active_b(active_b, vr_b[r], vi));
                            a1_b[r] = a1_b[r]
                                .xor(gf136_mul_active_b(active_b, r_b[r], vi))
                                .xor(vr_b[r].and_mask_u8(mi));
                        }
                    }
                    for i in 0..n {
                        xof.squeeze(&mut row);
                        for r in 0..batch {
                            let lw_i = Self::eval_f2_row_nibble(&row, &tabs[r * n_nib..(r + 1) * n_nib]);
                            let vi = v_wit_all[(e0 + r) * wbits + i];
                            a1_b[r] = a1_b[r].xor(gf136_mul_active_b(active_b, lw_i, vi));
                        }
                    }
                    a0_all[e0..(e0 + batch)].copy_from_slice(&a0_b[..batch]);
                    a1_all[e0..(e0 + batch)].copy_from_slice(&a1_b[..batch]);
                    e0 += batch;
                }
            }
            V5WitnessMode::F16Mq => {
                let (f_pairs, l_lin, rb) = self.expand_mq16(seed_h);
                let (x_elems, _) = self.sample_mq16_witness(seed_w);
                let x_aes: Vec<u8> = x_elems.iter().map(|&v| emb16_aes_ct(v)).collect();
                let n_pairs = (n * (n + 1)) / 2;

                for e in 0..p.tau {
                    let chi_e = &chi_all[e * m..(e + 1) * m];
                    let ve = &v_wit_all[e * wbits..(e + 1) * wbits];
                    let w_pairs = f16_mat_mul_chi136_public(&f_pairs, n_pairs, rb, m, chi_e);
                    let l_w = f16_mat_mul_chi136_public(&l_lin, n, rb, m, chi_e);

                    let mut v_elem = vec![GF136_ZERO; n];
                    for i in 0..n {
                        v_elem[i] = ve[4 * i]
                            .xor(gf136_scale_aes_ct(ve[4 * i + 1], OMEGA16_AES))
                            .xor(gf136_scale_aes_ct(ve[4 * i + 2], OMEGA16_AES_2))
                            .xor(gf136_scale_aes_ct(ve[4 * i + 3], OMEGA16_AES_3));
                    }

                    let mut a0 = v_star_all[e];
                    let mut a1 = u_star_all[e];
                    let mut idx = 0usize;
                    for i in 0..n {
                        let wii = w_pairs[idx];
                        idx += 1;
                        let vi = v_elem[i];
                        let (v_sq, t_diag) = match active_b {
                            1 => {
                                let sq = gf136_mul_bounded_ct::<1>(vi, vi);
                                (sq, gf136_mul_bounded_ct::<1>(wii, sq))
                            }
                            2 => {
                                let sq = gf136_mul_bounded_ct::<2>(vi, vi);
                                (sq, gf136_mul_bounded_ct::<3>(wii, sq))
                            }
                            _ => {
                                let sq = gf136_mul_bounded_ct::<3>(vi, vi);
                                (sq, gf136_mul_bounded_ct::<5>(wii, sq))
                            }
                        };
                        let _ = v_sq;
                        a0 = a0.xor(t_diag);

                        let mut r_i = GF136_ZERO;
                        let mut vr_i = GF136_ZERO;
                        for j in (i + 1)..n {
                            let wij = w_pairs[idx];
                            idx += 1;
                            r_i = r_i.xor(gf136_scale_aes_ct(wij, x_aes[j]));
                            let wvj = match active_b {
                                1 => gf136_mul_bounded_ct::<1>(wij, v_elem[j]),
                                2 => gf136_mul_bounded_ct::<2>(wij, v_elem[j]),
                                _ => gf136_mul_bounded_ct::<3>(wij, v_elem[j]),
                            };
                            vr_i = vr_i.xor(wvj);
                        }
                        let (t_off, t_vr, t_lv) = match active_b {
                            1 => (
                                gf136_mul_bounded_ct::<1>(vr_i, vi),
                                gf136_mul_bounded_ct::<1>(r_i, vi),
                                gf136_mul_bounded_ct::<1>(l_w[i], vi),
                            ),
                            2 => (
                                gf136_mul_bounded_ct::<2>(vr_i, vi),
                                gf136_mul_bounded_ct::<2>(r_i, vi),
                                gf136_mul_bounded_ct::<2>(l_w[i], vi),
                            ),
                            _ => (
                                gf136_mul_bounded_ct::<3>(vr_i, vi),
                                gf136_mul_bounded_ct::<3>(r_i, vi),
                                gf136_mul_bounded_ct::<3>(l_w[i], vi),
                            ),
                        };
                        a0 = a0.xor(t_off);
                        a1 = a1
                            .xor(t_vr)
                            .xor(gf136_scale_aes_ct(vr_i, x_aes[i]))
                            .xor(t_lv);
                    }
                    a0_all[e] = a0;
                    a1_all[e] = a1;
                }
            }
            V5WitnessMode::F4MinRank => panic!("TCitH supports F2Mq and F16Mq"),
        }
        (a0_all, a1_all)
    }

    pub fn sign_with_rand(&self, sk: &[u8], message: &[u8], opt_rand: &[u8]) -> Vec<u8> {
        let p = &self.params;
        assert_eq!(sk.len(), p.sk_bytes());
        let sk_master = &sk[0..32];
        let mut seed_w = [0u8; 32];
        seed_w.copy_from_slice(&sk[32..64]);
        let tr = &sk[64..96];
        let pk = &sk[96..];
        let mut seed_h = [0u8; 32];
        seed_h.copy_from_slice(&pk[0..32]);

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
        let mut root_seed = [0u8; 16];
        salt16.copy_from_slice(&rho[0..16]);
        root_seed.copy_from_slice(&rho[16..32]);

        if p.engine == V5EngineKind::TcithSubfieldQs {
            self.sign_tcith(&seed_h, &seed_w, tr, message, &salt16, &root_seed)
        } else {
            self.sign_merged(&seed_h, &seed_w, tr, message, &salt16, &root_seed)
        }
    }

    fn sign_tcith(
        &self,
        seed_h: &[u8; 32],
        seed_w: &[u8; 32],
        tr: &[u8],
        message: &[u8],
        salt16: &[u8; 16],
        root_seed: &Seed16,
    ) -> Vec<u8> {
        self.sign_tcith_with_initial_start_nonce(seed_h, seed_w, tr, message, salt16, root_seed, 0)
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_tcith_with_initial_start_nonce(
        &self,
        seed_h: &[u8; 32],
        seed_w: &[u8; 32],
        tr: &[u8],
        message: &[u8],
        salt16: &[u8; 16],
        root_seed: &Seed16,
        initial_start_nonce: u32,
    ) -> Vec<u8> {
        let p = &self.params;
        let wb = p.wit_bytes();
        let wbits = p.wit_bits();
        let ell_b = p.ell_bytes(); // wb + 17
        let out_len = ell_b + 32;
        let n_leaves = p.total_leaves();

        let w_bytes = match p.mode {
            V5WitnessMode::F2Mq => self.sample_mq2_witness(seed_w).1,
            V5WitnessMode::F16Mq => self.sample_mq16_witness(seed_w).1,
            V5WitnessMode::F4MinRank => panic!("TCitH supports F2Mq and F16Mq"),
        };

        let spare_mask = if p.pad_zero_bits() > 0 {
            (1u8 << (wbits & 7)) - 1
        } else {
            0xFFu8
        };

        let mut agg = CarryBinAgg::new(p.tau, p.k_slice(), ell_b);
        let mut o0 = vec![0u8; out_len];
        let mut o1 = vec![0u8; out_len];
        let mut o2 = vec![0u8; out_len];
        let mut o3 = vec![0u8; out_len];
        let mut tot_buf = vec![0u8; ell_b];

        let mut cur_salt = *salt16;
        let mut attempt = 0u32;
        loop {
            agg.reset();

            let mut com_xof = Shake256::new();
            com_xof.absorb(b"InkPool-V5-Com|");
            com_xof.absorb(&self.param_tag);
            let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-V5-Leaf|", &self.param_tag, &cur_salt]);
            let mut pos_cursor = SeqPosCursor::new(p);

            let mut chunk_coms = [0u8; 256 * 32];
            stream_complete_btree_leaves(
                BTREE_V5_DOMAIN,
                &cur_salt,
                0,
                root_seed,
                n_leaves,
                |pos_start, seeds| {
                    let mut com_off = 0usize;
                    let mut idx = 0usize;
                    while idx + 4 <= seeds.len() {
                        let p0 = (pos_start + idx) as u32;
                        leaf_pref.eval_u32_seed16_4x(
                            [p0, p0 + 1, p0 + 2, p0 + 3],
                            [
                                &seeds[idx],
                                &seeds[idx + 1],
                                &seeds[idx + 2],
                                &seeds[idx + 3],
                            ],
                            [&mut o0, &mut o1, &mut o2, &mut o3],
                        );
                        if spare_mask != 0xFF {
                            o0[wb - 1] &= spare_mask;
                            o1[wb - 1] &= spare_mask;
                            o2[wb - 1] &= spare_mask;
                            o3[wb - 1] &= spare_mask;
                        }
                        for ob in [&o0, &o1, &o2, &o3] {
                            let (e, d) = pos_cursor.next_rep_vat();
                            agg.push_leaf(e, d, &ob[..ell_b]);
                            chunk_coms[com_off..com_off + 32].copy_from_slice(&ob[ell_b..out_len]);
                            com_off += 32;
                        }
                        idx += 4;
                    }
                    while idx < seeds.len() {
                        let pi = pos_start + idx;
                        let pos_le = (pi as u32).to_le_bytes();
                        shake128_once(
                            &[b"InkPool-V5-Leaf|", &self.param_tag, &cur_salt, &pos_le, &seeds[idx]],
                            &mut o0,
                        );
                        if spare_mask != 0xFF {
                            o0[wb - 1] &= spare_mask;
                        }
                        let (e, d) = pos_cursor.next_rep_vat();
                        agg.push_leaf(e, d, &o0[..ell_b]);
                        chunk_coms[com_off..com_off + 32].copy_from_slice(&o0[ell_b..out_len]);
                        com_off += 32;
                        idx += 1;
                    }
                    com_xof.absorb(&chunk_coms[..com_off]);
                },
            );

            let mut h_com = [0u8; 32];
            com_xof.squeeze(&mut h_com);

            let mut d_all_bytes = vec![0u8; p.tau * wb];
            let mut v_wit_all = vec![GF136_ZERO; p.tau * wbits];
            let mut u_star_all = vec![GF136_ZERO; p.tau];
            let mut v_star_all = vec![GF136_ZERO; p.tau];

            for (e, &k_e) in p.k_slice().iter().enumerate() {
                agg.write_total_bytes(e, &mut tot_buf);
                for b in 0..wb {
                    d_all_bytes[e * wb + b] = w_bytes[b] ^ tot_buf[b];
                }
                u_star_all[e] = Gf136::from_bytes(tot_buf[wb..ell_b].try_into().unwrap());
                v_star_all[e] = extract_tcith_rep_tags(
                    &agg,
                    e,
                    k_e,
                    wb,
                    wbits,
                    &mut v_wit_all[e * wbits..(e + 1) * wbits],
                );
            }

            let h_1 = shake256_32(&[
                b"InkPool-V5-TCitH-Ch1|",
                &self.param_tag,
                tr,
                message,
                &cur_salt,
                &h_com,
                &d_all_bytes,
            ]);

            let mut chi_xof = Shake256::new();
            chi_xof.absorb(b"InkPool-V5-TCitH-Chi|");
            chi_xof.absorb(&self.param_tag);
            chi_xof.absorb(&h_1);
            let mut chi_all = vec![GF136_ZERO; p.tau * p.m_dim];
            squeeze_gf136_xof(&mut chi_xof, &mut chi_all);

            let (a0_all, a1_all) =
                self.quicksilver_tcith_core_ct(seed_h, seed_w, &chi_all, &v_wit_all, &u_star_all, &v_star_all);

            let mut a0_bytes = Vec::with_capacity(p.tau * 17);
            let mut a1_bytes = Vec::with_capacity(p.tau * 17);
            for e in 0..p.tau {
                a0_bytes.extend_from_slice(&a0_all[e].to_bytes());
                a1_bytes.extend_from_slice(&a1_all[e].to_bytes());
            }

            let h_v = shake256_32(&[b"InkPool-V5-TCitH-Hv|", &self.param_tag, &a0_bytes]);
            let c_2 = shake256_32(&[
                b"InkPool-V5-TCitH-Ch2|",
                &self.param_tag,
                &h_1,
                &a1_bytes,
                &h_v,
            ]);

            let grind_res = if attempt == 0 && initial_start_nonce != 0 {
                grind_pow_v5_4x_from(p, &self.param_tag, &c_2, None, initial_start_nonce)
            } else {
                grind_pow_v5_4x(p, &self.param_tag, &c_2, None)
            };
            let Some((nonce, gm)) = grind_res else {
                attempt = attempt.wrapping_add(1);
                let prev_salt = cur_salt;
                shake256_once(
                    &[
                        b"InkPool-V5-SaltRetry|",
                        &self.param_tag,
                        &prev_salt,
                        &attempt.to_le_bytes(),
                    ],
                    &mut cur_salt,
                );
                continue;
            };

            let (cover, punc_leaf_seeds) = extract_complete_btree_cover_and_punc_seeds(
                BTREE_V5_DOMAIN,
                &cur_salt,
                0,
                root_seed,
                n_leaves,
                &gm.punctures,
            );
            let cover_bytes = pack_fixed_btree_cover(&cover, p.t_open);

            let mut sig = Vec::with_capacity(p.sig_bytes());
            sig.extend_from_slice(&cur_salt);
            sig.extend_from_slice(&nonce.to_le_bytes());
            sig.extend_from_slice(&c_2);
            sig.extend_from_slice(&d_all_bytes);
            sig.extend_from_slice(&a1_bytes);
            sig.extend_from_slice(&cover_bytes);
            for (&pos_p, p_seed) in gm.punctures.iter().zip(punc_leaf_seeds.iter()) {
                let pos_le = pos_p.to_le_bytes();
                shake128_once(
                    &[b"InkPool-V5-Leaf|", &self.param_tag, &cur_salt, &pos_le, p_seed],
                    &mut o0,
                );
                sig.extend_from_slice(&o0[ell_b..out_len]);
            }
            debug_assert_eq!(sig.len(), p.sig_bytes());
            return sig;
        }
    }

    fn sign_merged(
        &self,
        seed_h: &[u8; 32],
        seed_w: &[u8; 32],
        tr: &[u8],
        message: &[u8],
        salt16: &[u8; 16],
        root_seed: &Seed16,
    ) -> Vec<u8> {
        self.sign_merged_with_initial_start_nonce(seed_h, seed_w, tr, message, salt16, root_seed, 0)
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_merged_with_initial_start_nonce(
        &self,
        seed_h: &[u8; 32],
        seed_w: &[u8; 32],
        tr: &[u8],
        message: &[u8],
        salt16: &[u8; 16],
        root_seed: &Seed16,
        initial_start_nonce: u32,
    ) -> Vec<u8> {
        let p = &self.params;
        let wb = p.wit_bytes();
        let wbits = p.wit_bits();
        let ell_b = p.ell_bytes();
        let ell_v = p.ell_vole();
        let out_len = ell_b + 32;
        let n_leaves = p.total_leaves();

        // Validated keys already guarantee `rank(S) == r_rank` at keygen / `validate_secret_key`;
        // do NOT invoke Gaussian elimination on the per-signature path (`APP-P5A-MR4-SIGN-CT-PIVOT`).
        let w_bytes = match p.mode {
            V5WitnessMode::F2Mq => self.sample_mq2_witness(seed_w).1,
            V5WitnessMode::F16Mq => self.sample_mq16_witness(seed_w).1,
            V5WitnessMode::F4MinRank => self.sample_mr4_witness(seed_w).2,
        };

        let kary_rads = if p.engine == V5EngineKind::KaryMergedVole {
            Some(p.kary_radices())
        } else {
            None
        };
        let mut rep_bit_base = [0usize; 16];
        for e in 1..p.tau {
            rep_bit_base[e] = rep_bit_base[e - 1] + p.k_depths[e - 1];
        }
        let spare_mask = if p.pad_zero_bits() > 0 {
            (1u8 << (wbits & 7)) - 1
        } else {
            0xFFu8
        };
        let b_chal = p.b_chal_bits();
        let wp = p.wit_padded_bits();
        let main_len = wp + 136;
        let main_bytes = main_len / 8;
        let n_eq_chi = match p.mode {
            V5WitnessMode::F2Mq | V5WitnessMode::F16Mq => p.m_dim,
            V5WitnessMode::F4MinRank => p.k_par,
        };

        let mut agg = CarryBinAgg::new(p.tau, p.k_slice(), ell_b);
        let mut u_rounds = vec![0u8; p.tau * ell_b];
        let mut v_cols_bytes = vec![0u8; 136 * ell_b];
        let mut o0 = vec![0u8; out_len];
        let mut o1 = vec![0u8; out_len];
        let mut o2 = vec![0u8; out_len];
        let mut o3 = vec![0u8; out_len];

        let mut cur_salt = *salt16;
        let mut attempt = 0u32;
        loop {
            agg.reset();

            let mut com_xof = Shake256::new();
            com_xof.absorb(b"InkPool-V5-Com|");
            com_xof.absorb(&self.param_tag);
            let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-V5-Leaf|", &self.param_tag, &cur_salt]);
            let mut pos_cursor = SeqPosCursor::new(p);

            let klevels_opt = if let Some(ref rads) = kary_rads {
                let klevels = expand_kary_ggm_v5(&cur_salt, root_seed, rads);
                {
                    let raw_leaves: &[Seed16] = klevels.last().unwrap();
                    let mut pos = 0usize;
                    while pos + 4 <= n_leaves {
                        let p0 = pos as u32;
                        leaf_pref.eval_u32_seed16_4x(
                            [p0, p0 + 1, p0 + 2, p0 + 3],
                            [
                                &raw_leaves[pos],
                                &raw_leaves[pos + 1],
                                &raw_leaves[pos + 2],
                                &raw_leaves[pos + 3],
                            ],
                            [&mut o0, &mut o1, &mut o2, &mut o3],
                        );
                        if spare_mask != 0xFF {
                            o0[wb - 1] &= spare_mask;
                            o1[wb - 1] &= spare_mask;
                            o2[wb - 1] &= spare_mask;
                            o3[wb - 1] &= spare_mask;
                        }
                        for ob in [&o0, &o1, &o2, &o3] {
                            let (e, d) = pos_cursor.next_rep_vat();
                            agg.push_leaf(e, d, &ob[..ell_b]);
                            com_xof.absorb(&ob[ell_b..out_len]);
                        }
                        pos += 4;
                    }
                    while pos < n_leaves {
                        let pos_le = (pos as u32).to_le_bytes();
                        shake128_once(
                            &[b"InkPool-V5-Leaf|", &self.param_tag, &cur_salt, &pos_le, &raw_leaves[pos]],
                            &mut o0,
                        );
                        if spare_mask != 0xFF {
                            o0[wb - 1] &= spare_mask;
                        }
                        let (e, d) = pos_cursor.next_rep_vat();
                        agg.push_leaf(e, d, &o0[..ell_b]);
                        com_xof.absorb(&o0[ell_b..out_len]);
                        pos += 1;
                    }
                }
                Some(klevels)
            } else {
                let mut chunk_coms = [0u8; 256 * 32];
                stream_complete_btree_leaves(
                    BTREE_V5_DOMAIN,
                    &cur_salt,
                    0,
                    root_seed,
                    n_leaves,
                    |pos_start, seeds| {
                        let mut com_off = 0usize;
                        let mut idx = 0usize;
                        while idx + 4 <= seeds.len() {
                            let p0 = (pos_start + idx) as u32;
                            leaf_pref.eval_u32_seed16_4x(
                                [p0, p0 + 1, p0 + 2, p0 + 3],
                                [
                                    &seeds[idx],
                                    &seeds[idx + 1],
                                    &seeds[idx + 2],
                                    &seeds[idx + 3],
                                ],
                                [&mut o0, &mut o1, &mut o2, &mut o3],
                            );
                            if spare_mask != 0xFF {
                                o0[wb - 1] &= spare_mask;
                                o1[wb - 1] &= spare_mask;
                                o2[wb - 1] &= spare_mask;
                                o3[wb - 1] &= spare_mask;
                            }
                            for ob in [&o0, &o1, &o2, &o3] {
                                let (e, d) = pos_cursor.next_rep_vat();
                                agg.push_leaf(e, d, &ob[..ell_b]);
                                chunk_coms[com_off..com_off + 32].copy_from_slice(&ob[ell_b..out_len]);
                                com_off += 32;
                            }
                            idx += 4;
                        }
                        while idx < seeds.len() {
                            let pi = pos_start + idx;
                            let pos_le = (pi as u32).to_le_bytes();
                            shake128_once(
                                &[b"InkPool-V5-Leaf|", &self.param_tag, &cur_salt, &pos_le, &seeds[idx]],
                                &mut o0,
                            );
                            if spare_mask != 0xFF {
                                o0[wb - 1] &= spare_mask;
                            }
                            let (e, d) = pos_cursor.next_rep_vat();
                            agg.push_leaf(e, d, &o0[..ell_b]);
                            chunk_coms[com_off..com_off + 32].copy_from_slice(&o0[ell_b..out_len]);
                            com_off += 32;
                            idx += 1;
                        }
                        com_xof.absorb(&chunk_coms[..com_off]);
                    },
                );
                None
            };

            for (e, &k_e) in p.k_slice().iter().enumerate() {
                agg.write_total_bytes(e, &mut u_rounds[e * ell_b..(e + 1) * ell_b]);
                let b_base = rep_bit_base[e];
                for beta in 0..k_e {
                    agg.write_col_bytes(
                        e,
                        beta,
                        &mut v_cols_bytes[(b_base + beta) * ell_b..(b_base + beta + 1) * ell_b],
                    );
                }
            }

            let mut h_com = [0u8; 32];
            com_xof.squeeze(&mut h_com);

            let mut v_tags = vec![GF136_ZERO; ell_v];
            for bit_col in 0..b_chal {
                let col = &v_cols_bytes[bit_col * ell_b..(bit_col + 1) * ell_b];
                if bit_col < 128 {
                    let bit_sh = 1u128 << bit_col;
                    for (w, dst) in v_tags.iter_mut().enumerate() {
                        let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
                        dst.lo |= bit * bit_sh;
                    }
                } else {
                    let top_sh = 1u8 << (bit_col - 128);
                    for (w, dst) in v_tags.iter_mut().enumerate() {
                        let bit = (col[w >> 3] >> (w & 7)) & 1;
                        dst.top |= bit * top_sh;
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
                &cur_salt,
                &h_com,
                &d_0,
                &c_corrs,
            ]);

            let mut h_chk_raw = vec![0u8; 144 * main_bytes];
            shake128_once(&[b"InkPool-V5-Hchk|", &self.param_tag, &h_1], &mut h_chk_raw);

            let mut chi_raw = vec![0u8; n_eq_chi * 17];
            shake256_once(&[b"InkPool-V5-Chi|", &self.param_tag, &h_1], &mut chi_raw);
            let chi_eq: Vec<Gf136> = (0..n_eq_chi)
                .map(|i| Gf136::from_bytes(chi_raw[17 * i..17 * (i + 1)].try_into().unwrap()))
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
            for (r, dst) in v_tilde_chk.iter_mut().enumerate() {
                *dst = dst.xor(v_tags[wp + r]);
            }

            let u_star = Gf136::from_bytes(u0[wb + 18..wb + 35].try_into().unwrap());
            let v_star = tag_bits136_to_gf136_ct(&v_tags[wp + 144..wp + 280]);

            let (a0_acc, a1_acc) =
                self.quicksilver_merged_core_ct(seed_h, seed_w, &chi_eq, &v_tags[..wbits], u_star, v_star);
            let a0_bytes = a0_acc.to_bytes();
            let a1_bytes = a1_acc.to_bytes();

            let mut v_chk_bytes = [0u8; 144 * 17];
            for (r, &vt) in v_tilde_chk.iter().enumerate() {
                v_chk_bytes[17 * r..17 * (r + 1)].copy_from_slice(&vt.to_bytes());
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

            let grind_res = if attempt == 0 && initial_start_nonce != 0 {
                grind_pow_v5_4x_from(p, &self.param_tag, &c_2, kary_rads.as_deref(), initial_start_nonce)
            } else {
                grind_pow_v5_4x(p, &self.param_tag, &c_2, kary_rads.as_deref())
            };
            let Some((nonce, gm)) = grind_res else {
                attempt = attempt.wrapping_add(1);
                let prev_salt = cur_salt;
                shake256_once(
                    &[
                        b"InkPool-V5-SaltRetry|",
                        &self.param_tag,
                        &prev_salt,
                        &attempt.to_le_bytes(),
                    ],
                    &mut cur_salt,
                );
                continue;
            };

            let (cover, punc_leaf_seeds) = if let Some(ref lv) = klevels_opt {
                let cov = extract_kary_cover_v5(lv, &gm.punctures, kary_rads.as_ref().unwrap());
                let raw_last = lv.last().unwrap();
                let pseeds: Vec<Seed16> = gm.punctures.iter().map(|&pp| raw_last[pp as usize]).collect();
                (cov, pseeds)
            } else {
                extract_complete_btree_cover_and_punc_seeds(
                    BTREE_V5_DOMAIN,
                    &cur_salt,
                    0,
                    root_seed,
                    n_leaves,
                    &gm.punctures,
                )
            };
            let cover_bytes = pack_fixed_btree_cover(&cover, p.t_open);

            let mut sig = Vec::with_capacity(p.sig_bytes());
            sig.extend_from_slice(&cur_salt);
            sig.extend_from_slice(&nonce.to_le_bytes());
            sig.extend_from_slice(&c_2);
            sig.extend_from_slice(&d_0);
            sig.extend_from_slice(&u_tilde);
            sig.extend_from_slice(&a1_bytes);
            sig.extend_from_slice(&c_corrs);
            sig.extend_from_slice(&cover_bytes);
            for (&pos_p, p_seed) in gm.punctures.iter().zip(punc_leaf_seeds.iter()) {
                let pos_le = pos_p.to_le_bytes();
                shake128_once(
                    &[b"InkPool-V5-Leaf|", &self.param_tag, &cur_salt, &pos_le, p_seed],
                    &mut o0,
                );
                sig.extend_from_slice(&o0[ell_b..out_len]);
            }
            debug_assert_eq!(sig.len(), p.sig_bytes());
            return sig;
        }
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
        let tr = shake256_32(&[b"InkPool-V5-PK|", &self.param_tag, pk]);
        if p.engine == V5EngineKind::TcithSubfieldQs {
            self.verify_tcith(&seed_h, y_raw, &tr, message, signature)
        } else {
            self.verify_merged(&seed_h, y_raw, &tr, message, signature)
        }
    }

    fn verify_tcith(
        &self,
        seed_h: &[u8; 32],
        y_raw: &[u8],
        tr: &[u8; 32],
        message: &[u8],
        signature: &[u8],
    ) -> bool {
        let p = &self.params;
        let (n, m, wb, wbits) = (p.n_dim, p.m_dim, p.wit_bytes(), p.wit_bits());
        let mut off = 0usize;
        let mut salt16 = [0u8; 16];
        salt16.copy_from_slice(&signature[off..off + 16]);
        off += 16;
        let nonce = u32::from_le_bytes(signature[off..off + 4].try_into().unwrap());
        off += 4;
        let mut c_2 = [0u8; 32];
        c_2.copy_from_slice(&signature[off..off + 32]);
        off += 32;
        let d_all_bytes = &signature[off..off + p.tau * wb];
        off += p.tau * wb;
        let a1_bytes = &signature[off..off + p.tau * 17];
        off += p.tau * 17;
        let cover_raw = &signature[off..off + p.t_open * 16];
        off += p.t_open * 16;
        let unopened_coms = &signature[off..];

        if p.pad_zero_bits() > 0 {
            let spare_mask = !((1u8 << (wbits & 7)) - 1);
            for e in 0..p.tau {
                if (d_all_bytes[(e + 1) * wb - 1] & spare_mask) != 0 {
                    return false;
                }
            }
        }

        let n_grind_bytes = 4 + p.b_chal_bits().div_ceil(8);
        let mut dig = [0u8; 32];
        shake256_once(
            &[b"InkPool-V5-Grind|", &self.param_tag, &c_2, &nonce.to_le_bytes()],
            &mut dig[..n_grind_bytes],
        );
        let Some(gm) = check_grind_digest_v5(p, &dig[..n_grind_bytes], None) else {
            return false;
        };
        let Some(cover) = unpack_fixed_btree_cover(cover_raw, gm.cov_len, p.t_open) else {
            return false;
        };
        let n_leaves = p.total_leaves();
        let ell_b = p.ell_bytes();
        let out_len = ell_b + 32;
        let mut punc_pos_idx = [(0u32, 0usize); 16];
        for (e, &pos_p) in gm.punctures.iter().enumerate() {
            punc_pos_idx[e] = (pos_p, e);
        }
        let punc_slice = &punc_pos_idx[..p.tau];
        let mut pos_cursor = SeqPosCursor::new(p);
        let k_hi = p.k_hi();
        let mut agg = CarryBinAgg::new(p.tau, p.k_slice(), ell_b);

        // Chunk-stream opened leaves (<=256 leaves per subtree chunk, < 200 KiB peak RAM!)
        let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-V5-Leaf|", &self.param_tag, &salt16]);
        let spare_mask = if p.pad_zero_bits() > 0 {
            (1u8 << (wbits & 7)) - 1
        } else {
            0xFFu8
        };
        let mut com_xof = Shake256::new();
        com_xof.absorb(b"InkPool-V5-Com|");
        com_xof.absorb(&self.param_tag);

        const CHUNK: usize = 256;
        let mut chunk_coms = [0u8; CHUNK * 32];
        let mut o0 = vec![0u8; out_len];
        let mut o1 = vec![0u8; out_len];
        let mut o2 = vec![0u8; out_len];
        let mut o3 = vec![0u8; out_len];
        let mut b_idx = [0usize; 4];
        let mut b_pos = [0usize; 4];
        let mut b_rep = [0usize; 4];
        let mut b_vat = [0usize; 4];

        let stream_ok = stream_complete_btree_verifier_leaves(
            BTREE_V5_DOMAIN,
            &salt16,
            0,
            n_leaves,
            &gm.punctures,
            &cover,
            |pos_start, seeds, punc_flags| {
                let mut b_len = 0usize;
                for i in 0..seeds.len() {
                    let pos = pos_start + i;
                    let (e, d) = pos_cursor.next_rep_vat();
                    if punc_flags[i] {
                        if b_len > 0 {
                            flush_opened_leaves_1x(
                                &self.param_tag,
                                &salt16,
                                wb,
                                ell_b,
                                out_len,
                                spare_mask,
                                b_len,
                                &b_idx,
                                &b_pos,
                                &b_rep,
                                &b_vat,
                                seeds,
                                pos_start,
                                &mut o0,
                                &mut chunk_coms,
                                &mut agg,
                            );
                            b_len = 0;
                        }
                        let e_idx = punc_slice
                            .iter()
                            .find(|&&(pp, _)| pp == pos as u32)
                            .expect("punctured leaf must match gm.punctures")
                            .1;
                        chunk_coms[32 * i..32 * (i + 1)]
                            .copy_from_slice(&unopened_coms[32 * e_idx..32 * (e_idx + 1)]);
                        agg.push_zero(e, d);
                        continue;
                    }
                    b_idx[b_len] = i;
                    b_pos[b_len] = pos;
                    b_rep[b_len] = e;
                    b_vat[b_len] = d;
                    b_len += 1;
                    if b_len == 4 {
                        leaf_pref.eval_u32_seed16_4x(
                            [b_pos[0] as u32, b_pos[1] as u32, b_pos[2] as u32, b_pos[3] as u32],
                            [
                                &seeds[b_idx[0]],
                                &seeds[b_idx[1]],
                                &seeds[b_idx[2]],
                                &seeds[b_idx[3]],
                            ],
                            [&mut o0, &mut o1, &mut o2, &mut o3],
                        );
                        if spare_mask != 0xFF {
                            o0[wb - 1] &= spare_mask;
                            o1[wb - 1] &= spare_mask;
                            o2[wb - 1] &= spare_mask;
                            o3[wb - 1] &= spare_mask;
                        }
                        for (j, ob) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                            agg.push_leaf(b_rep[j], b_vat[j], &ob[..ell_b]);
                            let coff = 32 * b_idx[j];
                            chunk_coms[coff..coff + 32].copy_from_slice(&ob[ell_b..out_len]);
                        }
                        b_len = 0;
                    }
                }
                if b_len > 0 {
                    flush_opened_leaves_1x(
                        &self.param_tag,
                        &salt16,
                        wb,
                        ell_b,
                        out_len,
                        spare_mask,
                        b_len,
                        &b_idx,
                        &b_pos,
                        &b_rep,
                        &b_vat,
                        seeds,
                        pos_start,
                        &mut o0,
                        &mut chunk_coms,
                        &mut agg,
                    );
                }
                com_xof.absorb(&chunk_coms[..32 * seeds.len()]);
            },
        );
        if stream_ok.is_none() {
            return false;
        }
        agg.finalize_verifier(&gm.deltas);

        let mut h_com = [0u8; 32];
        com_xof.squeeze(&mut h_com);

        let h_1 = shake256_32(&[
            b"InkPool-V5-TCitH-Ch1|",
            &self.param_tag,
            tr,
            message,
            &salt16,
            &h_com,
            d_all_bytes,
        ]);
        let a1_all: Vec<Gf136> = a1_bytes
            .chunks_exact(17)
            .map(|c| Gf136::from_bytes(c.try_into().unwrap()))
            .collect();

        let mut chi_xof = Shake256::new();
        chi_xof.absorb(b"InkPool-V5-TCitH-Chi|");
        chi_xof.absorb(&self.param_tag);
        chi_xof.absorb(&h_1);

        let active_b = k_hi.div_ceil(8);
        let mut a0_hat_bytes = Vec::with_capacity(p.tau * 17);
        if p.mode == V5WitnessMode::F2Mq {
            let rb = m.div_ceil(8);
            let n_nib = rb * 2;
            let mut q_batch = vec![GF136_ZERO; 2 * wbits];
            let mut chi_batch = vec![GF136_ZERO; 2 * m];
            let mut row = vec![0u8; rb];
            let k_slice = p.k_slice();
            let mut e0 = 0usize;
            while e0 < p.tau {
                let batch = (p.tau - e0).min(2);
                q_batch[..batch * wbits].fill(GF136_ZERO);
                let mut z_e_b = [GF136_ZERO; 2];
                let mut z_e_sq_b = [GF136_ZERO; 2];
                let mut q_star_b = [GF136_ZERO; 2];
                for r in 0..batch {
                    let e = e0 + r;
                    let k_e = k_slice[e];
                    squeeze_gf136_xof(&mut chi_xof, &mut chi_batch[r * m..(r + 1) * m]);
                    let z_e = Gf136::from_u32(gm.deltas[e] as u32);
                    z_e_b[r] = z_e;
                    z_e_sq_b[r] = gf136_mul_active_b(active_b, z_e, z_e);
                    let q_e = &mut q_batch[r * wbits..(r + 1) * wbits];
                    q_star_b[r] = extract_tcith_rep_tags(&agg, e, k_e, wb, wbits, q_e);
                    let d_e = &d_all_bytes[e * wb..(e + 1) * wb];
                    for (w, q_slot) in q_e.iter_mut().enumerate() {
                        if ((d_e[w >> 3] >> (w & 7)) & 1) != 0 {
                            *q_slot = q_slot.xor(z_e);
                        }
                    }
                }

                let tabs = Self::build_f2_chi_nibble_tables(&chi_batch[..batch * m], batch, m, rb);
                let mut xof = self.mq2_row_xof(seed_h);
                let mut q_sum_b = [GF136_ZERO; 2];
                let mut l_sum_b = [GF136_ZERO; 2];
                for i in 0..n {
                    let mut qr_b = [GF136_ZERO; 2];
                    for j in (i + 1)..n {
                        xof.squeeze(&mut row);
                        for r in 0..batch {
                            let wij = Self::eval_f2_row_nibble(&row, &tabs[r * n_nib..(r + 1) * n_nib]);
                            qr_b[r] = qr_b[r].xor(gf136_mul_active_b(
                                active_b,
                                wij,
                                q_batch[r * wbits + j],
                            ));
                        }
                    }
                    for r in 0..batch {
                        q_sum_b[r] = q_sum_b[r].xor(gf136_mul_active_b(
                            active_b,
                            qr_b[r],
                            q_batch[r * wbits + i],
                        ));
                    }
                }
                for i in 0..n {
                    xof.squeeze(&mut row);
                    for r in 0..batch {
                        let lw_i = Self::eval_f2_row_nibble(&row, &tabs[r * n_nib..(r + 1) * n_nib]);
                        l_sum_b[r] = l_sum_b[r].xor(gf136_mul_active_b(
                            active_b,
                            lw_i,
                            q_batch[r * wbits + i],
                        ));
                    }
                }

                for r in 0..batch {
                    let e = e0 + r;
                    let chi_e = &chi_batch[r * m..(r + 1) * m];
                    let mut y_chi = GF136_ZERO;
                    for (k, &ck) in chi_e.iter().enumerate() {
                        if ((y_raw[k >> 3] >> (k & 7)) & 1) != 0 {
                            y_chi = y_chi.xor(ck);
                        }
                    }
                    let z_lin = gf136_mul_active_b(active_b, l_sum_b[r], z_e_b[r]);
                    let z_a1 = gf136_mul_active_b(active_b, a1_all[e], z_e_b[r]);
                    let z2_y = match active_b {
                        1 => gf136_mul_bounded_ct::<1>(y_chi, z_e_sq_b[r]),
                        2 => gf136_mul_bounded_ct::<3>(y_chi, z_e_sq_b[r]),
                        _ => gf136_mul_bounded_ct::<5>(y_chi, z_e_sq_b[r]),
                    };
                    let a0_hat = q_star_b[r].xor(q_sum_b[r]).xor(z_lin).xor(z2_y).xor(z_a1);
                    a0_hat_bytes.extend_from_slice(&a0_hat.to_bytes());
                }
                e0 += batch;
            }
        } else {
        let mut chi_all = vec![GF136_ZERO; p.tau * m];
        squeeze_gf136_xof(&mut chi_xof, &mut chi_all);
        let (f_pairs, l_lin, rb) = match p.mode {
            V5WitnessMode::F2Mq => unreachable!(),
            V5WitnessMode::F16Mq => self.expand_mq16(seed_h),
            V5WitnessMode::F4MinRank => return false,
        };

        for (e, &k_e) in p.k_slice().iter().enumerate() {
            let z_e = Gf136::from_u32(gm.deltas[e] as u32);
            let z_e_sq = match active_b {
                1 => gf136_mul_bounded_ct::<1>(z_e, z_e),
                2 => gf136_mul_bounded_ct::<2>(z_e, z_e),
                _ => gf136_mul_bounded_ct::<3>(z_e, z_e),
            };
            let mut q_e = vec![GF136_ZERO; wbits];
            let q_star_e = extract_tcith_rep_tags(&agg, e, k_e, wb, wbits, &mut q_e);
            let d_e = &d_all_bytes[e * wb..(e + 1) * wb];
            for w in 0..wbits {
                if ((d_e[w >> 3] >> (w & 7)) & 1) != 0 {
                    q_e[w] = q_e[w].xor(z_e);
                }
            }

            let chi_e = &chi_all[e * m..(e + 1) * m];
            let (quad_sum, lin_sum, y_chi) = match p.mode {
                V5WitnessMode::F2Mq => unreachable!(),
                V5WitnessMode::F16Mq => {
                    let n_pairs = (n * (n + 1)) / 2;
                    let w_pairs = f16_mat_mul_chi136_public(&f_pairs, n_pairs, rb, m, chi_e);
                    let l_w = f16_mat_mul_chi136_public(&l_lin, n, rb, m, chi_e);
                    let mut q_elem = vec![GF136_ZERO; n];
                    for i in 0..n {
                        q_elem[i] = q_e[4 * i]
                            .xor(gf136_scale_aes_ct(q_e[4 * i + 1], OMEGA16_AES))
                            .xor(gf136_scale_aes_ct(q_e[4 * i + 2], OMEGA16_AES_2))
                            .xor(gf136_scale_aes_ct(q_e[4 * i + 3], OMEGA16_AES_3));
                    }
                    let mut q_sum = GF136_ZERO;
                    let mut l_sum = GF136_ZERO;
                    let mut idx = 0usize;
                    for i in 0..n {
                        let wii = w_pairs[idx];
                        idx += 1;
                        let qi = q_elem[i];
                        let t_diag = match active_b {
                            1 => gf136_mul_bounded_ct::<1>(wii, gf136_mul_bounded_ct::<1>(qi, qi)),
                            2 => gf136_mul_bounded_ct::<3>(wii, gf136_mul_bounded_ct::<2>(qi, qi)),
                            _ => gf136_mul_bounded_ct::<5>(wii, gf136_mul_bounded_ct::<3>(qi, qi)),
                        };
                        q_sum = q_sum.xor(t_diag);
                        let mut qr_i = GF136_ZERO;
                        for &qj in q_elem.iter().take(n).skip(i + 1) {
                            let wqj = match active_b {
                                1 => gf136_mul_bounded_ct::<1>(w_pairs[idx], qj),
                                2 => gf136_mul_bounded_ct::<2>(w_pairs[idx], qj),
                                _ => gf136_mul_bounded_ct::<3>(w_pairs[idx], qj),
                            };
                            qr_i = qr_i.xor(wqj);
                            idx += 1;
                        }
                        let (to, tl) = match active_b {
                            1 => (
                                gf136_mul_bounded_ct::<1>(qr_i, qi),
                                gf136_mul_bounded_ct::<1>(l_w[i], qi),
                            ),
                            2 => (
                                gf136_mul_bounded_ct::<2>(qr_i, qi),
                                gf136_mul_bounded_ct::<2>(l_w[i], qi),
                            ),
                            _ => (
                                gf136_mul_bounded_ct::<3>(qr_i, qi),
                                gf136_mul_bounded_ct::<3>(l_w[i], qi),
                            ),
                        };
                        q_sum = q_sum.xor(to);
                        l_sum = l_sum.xor(tl);
                    }
                    let mut yc = GF136_ZERO;
                    for k in 0..m {
                        let yb = y_raw[k >> 1];
                        let yv = if (k & 1) == 0 { yb & 0x0F } else { (yb >> 4) & 0x0F };
                        if yv != 0 {
                            yc = yc.xor(gf136_scale_aes_ct(chi_e[k], emb16_aes_ct(yv)));
                        }
                    }
                    (q_sum, l_sum, yc)
                }
                V5WitnessMode::F4MinRank => unreachable!(),
            };

            let (z_lin, z2_y, z_a1) = match active_b {
                1 => (
                    gf136_mul_bounded_ct::<1>(lin_sum, z_e),
                    gf136_mul_bounded_ct::<1>(y_chi, z_e_sq),
                    gf136_mul_bounded_ct::<1>(a1_all[e], z_e),
                ),
                2 => (
                    gf136_mul_bounded_ct::<2>(lin_sum, z_e),
                    gf136_mul_bounded_ct::<3>(y_chi, z_e_sq),
                    gf136_mul_bounded_ct::<2>(a1_all[e], z_e),
                ),
                _ => (
                    gf136_mul_bounded_ct::<3>(lin_sum, z_e),
                    gf136_mul_bounded_ct::<5>(y_chi, z_e_sq),
                    gf136_mul_bounded_ct::<3>(a1_all[e], z_e),
                ),
            };
            let a0_hat = q_star_e.xor(quad_sum).xor(z_lin).xor(z2_y).xor(z_a1);
            a0_hat_bytes.extend_from_slice(&a0_hat.to_bytes());
        }
        }

        let h_v_hat = shake256_32(&[b"InkPool-V5-TCitH-Hv|", &self.param_tag, &a0_hat_bytes]);
        let c_2_hat = shake256_32(&[
            b"InkPool-V5-TCitH-Ch2|",
            &self.param_tag,
            &h_1,
            a1_bytes,
            &h_v_hat,
        ]);
        ct_eq_u8_slice(&c_2, &c_2_hat) == 0xFF
    }

    fn verify_merged(
        &self,
        seed_h: &[u8; 32],
        y_raw: &[u8],
        tr: &[u8; 32],
        message: &[u8],
        signature: &[u8],
    ) -> bool {
        let p = &self.params;
        let wb = p.wit_bytes();
        let wbits = p.wit_bits();
        let ell_b = p.ell_bytes();
        let ell_v = p.ell_vole();
        let mut off = 0usize;
        let mut salt16 = [0u8; 16];
        salt16.copy_from_slice(&signature[off..off + 16]);
        off += 16;
        let nonce = u32::from_le_bytes(signature[off..off + 4].try_into().unwrap());
        off += 4;
        let mut c_2 = [0u8; 32];
        c_2.copy_from_slice(&signature[off..off + 32]);
        off += 32;
        let d_0 = &signature[off..off + wb];
        off += wb;
        let u_tilde = &signature[off..off + 18];
        off += 18;
        let a1_bytes = &signature[off..off + 17];
        off += 17;
        let c_corrs_len = (p.tau - 1) * ell_b;
        let c_corrs = &signature[off..off + c_corrs_len];
        off += c_corrs_len;
        let cover_raw = &signature[off..off + p.t_open * 16];
        off += p.t_open * 16;
        let unopened_coms = &signature[off..];

        // Deterministic canonical zero spare-bit check on `d_0` and every `c_e`
        if p.pad_zero_bits() > 0 {
            let hi_mask = !((1u8 << (wbits & 7)) - 1);
            if (d_0[wb - 1] & hi_mask) != 0 {
                return false;
            }
            for e_idx in 0..(p.tau - 1) {
                if (c_corrs[e_idx * ell_b + wb - 1] & hi_mask) != 0 {
                    return false;
                }
            }
        }

        let kary_rads = if p.engine == V5EngineKind::KaryMergedVole {
            Some(p.kary_radices())
        } else {
            None
        };
        let n_grind_bytes = 4 + p.b_chal_bits().div_ceil(8);
        let mut dig = [0u8; 32];
        shake256_once(
            &[b"InkPool-V5-Grind|", &self.param_tag, &c_2, &nonce.to_le_bytes()],
            &mut dig[..n_grind_bytes],
        );
        let Some(gm) = check_grind_digest_v5(p, &dig[..n_grind_bytes], kary_rads.as_deref()) else {
            return false;
        };
        let Some(cover) = unpack_fixed_btree_cover(cover_raw, gm.cov_len, p.t_open) else {
            return false;
        };
        let n_leaves = p.total_leaves();
        let out_len = ell_b + 32;
        let mut punc_pos_idx = [(0u32, 0usize); 16];
        for (e, &pos_p) in gm.punctures.iter().enumerate() {
            punc_pos_idx[e] = (pos_p, e);
        }
        let punc_slice = &punc_pos_idx[..p.tau];
        let mut pos_cursor = SeqPosCursor::new(p);
        let mut rep_bit_base = [0usize; 16];
        for e in 1..p.tau {
            rep_bit_base[e] = rep_bit_base[e - 1] + p.k_depths[e - 1];
        }

        let mut q_cols_bytes = vec![0u8; 136 * ell_b];
        let leaf_pref = ShortPrefix4x::<168>::new(&[b"InkPool-V5-Leaf|", &self.param_tag, &salt16]);
        let spare_mask = if p.pad_zero_bits() > 0 {
            (1u8 << (wbits & 7)) - 1
        } else {
            0xFFu8
        };
        let mut com_xof = Shake256::new();
        com_xof.absorb(b"InkPool-V5-Com|");
        com_xof.absorb(&self.param_tag);

        const CHUNK: usize = 256;
        let mut chunk_coms = [0u8; CHUNK * 32];
        let mut o0 = vec![0u8; out_len];
        let mut o1 = vec![0u8; out_len];
        let mut o2 = vec![0u8; out_len];
        let mut o3 = vec![0u8; out_len];
        let mut b_idx = [0usize; 4];
        let mut b_pos = [0usize; 4];
        let mut b_rep = [0usize; 4];
        let mut b_vat = [0usize; 4];

        let mut agg = CarryBinAgg::new(p.tau, p.k_slice(), ell_b);
        if let Some(ref rads) = kary_rads {
            let Some(rec_leaves) = reconstruct_kary_leaves_v5(&salt16, &gm.punctures, rads, &cover) else {
                return false;
            };
            let mut base = 0usize;
            while base < n_leaves {
                let end = (base + CHUNK).min(n_leaves);
                let mut b_len = 0usize;
                for pos in base..end {
                    let (e, d) = pos_cursor.next_rep_vat();
                    if let Some(&(_, e_idx)) = punc_slice.iter().find(|&&(pp, _)| pp == pos as u32) {
                        if b_len > 0 {
                            flush_opened_leaves_1x(
                                &self.param_tag,
                                &salt16,
                                wb,
                                ell_b,
                                out_len,
                                spare_mask,
                                b_len,
                                &b_idx,
                                &b_pos,
                                &b_rep,
                                &b_vat,
                                &rec_leaves,
                                0,
                                &mut o0,
                                &mut chunk_coms,
                                &mut agg,
                            );
                            b_len = 0;
                        }
                        let coff = 32 * (pos - base);
                        chunk_coms[coff..coff + 32]
                            .copy_from_slice(&unopened_coms[32 * e_idx..32 * (e_idx + 1)]);
                        agg.push_zero(e, d);
                        continue;
                    }
                    b_idx[b_len] = pos - base;
                    b_pos[b_len] = pos;
                    b_rep[b_len] = e;
                    b_vat[b_len] = d;
                    b_len += 1;
                    if b_len == 4 {
                        leaf_pref.eval_u32_seed16_4x(
                            [b_pos[0] as u32, b_pos[1] as u32, b_pos[2] as u32, b_pos[3] as u32],
                            [
                                &rec_leaves[b_pos[0]],
                                &rec_leaves[b_pos[1]],
                                &rec_leaves[b_pos[2]],
                                &rec_leaves[b_pos[3]],
                            ],
                            [&mut o0, &mut o1, &mut o2, &mut o3],
                        );
                        if spare_mask != 0xFF {
                            o0[wb - 1] &= spare_mask;
                            o1[wb - 1] &= spare_mask;
                            o2[wb - 1] &= spare_mask;
                            o3[wb - 1] &= spare_mask;
                        }
                        for (j, ob) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                            agg.push_leaf(b_rep[j], b_vat[j], &ob[..ell_b]);
                            let coff = 32 * b_idx[j];
                            chunk_coms[coff..coff + 32].copy_from_slice(&ob[ell_b..out_len]);
                        }
                        b_len = 0;
                    }
                }
                if b_len > 0 {
                    flush_opened_leaves_1x(
                        &self.param_tag,
                        &salt16,
                        wb,
                        ell_b,
                        out_len,
                        spare_mask,
                        b_len,
                        &b_idx,
                        &b_pos,
                        &b_rep,
                        &b_vat,
                        &rec_leaves,
                        0,
                        &mut o0,
                        &mut chunk_coms,
                        &mut agg,
                    );
                }
                com_xof.absorb(&chunk_coms[..32 * (end - base)]);
                base = end;
            }
        } else {
            let stream_ok = stream_complete_btree_verifier_leaves(
                BTREE_V5_DOMAIN,
                &salt16,
                0,
                n_leaves,
                &gm.punctures,
                &cover,
                |pos_start, seeds, punc_flags| {
                    let mut b_len = 0usize;
                    for i in 0..seeds.len() {
                        let pos = pos_start + i;
                        let (e, d) = pos_cursor.next_rep_vat();
                        if punc_flags[i] {
                            if b_len > 0 {
                                flush_opened_leaves_1x(
                                    &self.param_tag,
                                    &salt16,
                                    wb,
                                    ell_b,
                                    out_len,
                                    spare_mask,
                                    b_len,
                                    &b_idx,
                                    &b_pos,
                                    &b_rep,
                                    &b_vat,
                                    seeds,
                                    pos_start,
                                    &mut o0,
                                    &mut chunk_coms,
                                    &mut agg,
                                );
                                b_len = 0;
                            }
                            let e_idx = punc_slice
                                .iter()
                                .find(|&&(pp, _)| pp == pos as u32)
                                .expect("punctured leaf must match gm.punctures")
                                .1;
                            chunk_coms[32 * i..32 * (i + 1)]
                                .copy_from_slice(&unopened_coms[32 * e_idx..32 * (e_idx + 1)]);
                            agg.push_zero(e, d);
                            continue;
                        }
                        b_idx[b_len] = i;
                        b_pos[b_len] = pos;
                        b_rep[b_len] = e;
                        b_vat[b_len] = d;
                        b_len += 1;
                        if b_len == 4 {
                            leaf_pref.eval_u32_seed16_4x(
                                [b_pos[0] as u32, b_pos[1] as u32, b_pos[2] as u32, b_pos[3] as u32],
                                [
                                    &seeds[b_idx[0]],
                                    &seeds[b_idx[1]],
                                    &seeds[b_idx[2]],
                                    &seeds[b_idx[3]],
                                ],
                                [&mut o0, &mut o1, &mut o2, &mut o3],
                            );
                            if spare_mask != 0xFF {
                                o0[wb - 1] &= spare_mask;
                                o1[wb - 1] &= spare_mask;
                                o2[wb - 1] &= spare_mask;
                                o3[wb - 1] &= spare_mask;
                            }
                            for (j, ob) in [&o0, &o1, &o2, &o3].into_iter().enumerate() {
                                agg.push_leaf(b_rep[j], b_vat[j], &ob[..ell_b]);
                                let coff = 32 * b_idx[j];
                                chunk_coms[coff..coff + 32].copy_from_slice(&ob[ell_b..out_len]);
                            }
                            b_len = 0;
                        }
                    }
                    if b_len > 0 {
                        flush_opened_leaves_1x(
                            &self.param_tag,
                            &salt16,
                            wb,
                            ell_b,
                            out_len,
                            spare_mask,
                            b_len,
                            &b_idx,
                            &b_pos,
                            &b_rep,
                            &b_vat,
                            seeds,
                            pos_start,
                            &mut o0,
                            &mut chunk_coms,
                            &mut agg,
                        );
                    }
                    com_xof.absorb(&chunk_coms[..32 * seeds.len()]);
                },
            );
            if stream_ok.is_none() {
                return false;
            }
        }
        agg.finalize_verifier(&gm.deltas);
        for (e, &k_e) in p.k_slice().iter().enumerate() {
            let b_base = rep_bit_base[e];
            for beta in 0..k_e {
                agg.write_col_bytes(
                    e,
                    beta,
                    &mut q_cols_bytes[(b_base + beta) * ell_b..(b_base + beta + 1) * ell_b],
                );
            }
        }

        for e in 1..p.tau {
            let c_e = &c_corrs[(e - 1) * ell_b..e * ell_b];
            let hidden_d = gm.deltas[e];
            let b_base = rep_bit_base[e];
            for beta in 0..p.k_depths[e] {
                if ((hidden_d >> beta) & 1) != 0 {
                    let dst = &mut q_cols_bytes[(b_base + beta) * ell_b..(b_base + beta + 1) * ell_b];
                    for b in 0..ell_b {
                        dst[b] ^= c_e[b];
                    }
                }
            }
        }

        let mut h_com = [0u8; 32];
        com_xof.squeeze(&mut h_com);

        let mut q_raw = vec![GF136_ZERO; ell_v];
        let b_chal = p.b_chal_bits();
        for bit_col in 0..b_chal {
            let col = &q_cols_bytes[bit_col * ell_b..(bit_col + 1) * ell_b];
            if bit_col < 128 {
                let bit_sh = 1u128 << bit_col;
                for (w, dst) in q_raw.iter_mut().enumerate() {
                    let bit = ((col[w >> 3] >> (w & 7)) & 1) as u128;
                    dst.lo |= bit * bit_sh;
                }
            } else {
                let top_sh = 1u8 << (bit_col - 128);
                for (w, dst) in q_raw.iter_mut().enumerate() {
                    let bit = (col[w >> 3] >> (w & 7)) & 1;
                    dst.top |= bit * top_sh;
                }
            }
        }

        let h_1 = shake256_32(&[
            b"InkPool-V5-Ch1|",
            &self.param_tag,
            tr,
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

        let n_eq_chi = match p.mode {
            V5WitnessMode::F2Mq | V5WitnessMode::F16Mq => p.m_dim,
            V5WitnessMode::F4MinRank => p.k_par,
        };
        let mut chi_raw = vec![0u8; n_eq_chi * 17];
        shake256_once(&[b"InkPool-V5-Chi|", &self.param_tag, &h_1], &mut chi_raw);
        let chi_eq: Vec<Gf136> = (0..n_eq_chi)
            .map(|i| Gf136::from_bytes(chi_raw[17 * i..17 * (i + 1)].try_into().unwrap()))
            .collect();

        let z_d = gm.chal_gf136;
        let z_d_sq = gf136_sq_ct(z_d);
        let mut q_main = Vec::with_capacity(main_len);
        q_main.extend_from_slice(&q_raw[..wp]);
        q_main.extend_from_slice(&q_raw[wp + 144..wp + 280]);
        let mut v_tilde_chk = f2_mat_mul_gf136_public(&h_chk_raw, 144, main_bytes, main_len, &q_main);
        for (r, dst) in v_tilde_chk.iter_mut().enumerate() {
            let ut_bit = (u_tilde[r >> 3] >> (r & 7)) & 1;
            *dst = dst.xor(q_raw[wp + r]);
            if ut_bit != 0 {
                *dst = dst.xor(z_d);
            }
        }

        let mut q_e = vec![GF136_ZERO; wbits];
        for (j, dst) in q_e.iter_mut().enumerate() {
            let d0_b = (d_0[j >> 3] >> (j & 7)) & 1;
            *dst = if d0_b != 0 { q_raw[j].xor(z_d) } else { q_raw[j] };
        }
        let q_star = tag_bits136_to_gf136_ct(&q_raw[wp + 144..wp + 280]);
        let active_b = b_chal.div_ceil(8);
        let mul_tag = |a: Gf136, tag: Gf136| -> Gf136 {
            if active_b <= 4 {
                gf136_mul_bounded_ct::<4>(a, tag)
            } else if active_b <= 15 {
                gf136_mul_bounded_ct::<15>(a, tag)
            } else {
                gf136_mul_ct(a, tag)
            }
        };

        let (quad_sum, lin_sum, y_chi) = match p.mode {
            V5WitnessMode::F2Mq => {
                let n = p.n_dim;
                let rb = p.m_dim.div_ceil(8);
                let tabs = Self::build_f2_chi_nibble_tables(&chi_eq, 1, p.m_dim, rb);
                let mut xof = self.mq2_row_xof(seed_h);
                let mut row = vec![0u8; rb];
                let mut q_sum = GF136_ZERO;
                let mut l_sum = GF136_ZERO;
                for i in 0..n {
                    let mut qr_i = GF136_ZERO;
                    for &qj in q_e.iter().take(n).skip(i + 1) {
                        xof.squeeze(&mut row);
                        let wij = Self::eval_f2_row_nibble(&row, &tabs);
                        qr_i = qr_i.xor(mul_tag(wij, qj));
                    }
                    q_sum = q_sum.xor(mul_tag(qr_i, q_e[i]));
                }
                for &qi in q_e.iter().take(n) {
                    xof.squeeze(&mut row);
                    let lw_i = Self::eval_f2_row_nibble(&row, &tabs);
                    l_sum = l_sum.xor(mul_tag(lw_i, qi));
                }
                let mut yc = GF136_ZERO;
                for (k, &ck) in chi_eq.iter().enumerate() {
                    if ((y_raw[k >> 3] >> (k & 7)) & 1) != 0 {
                        yc = yc.xor(ck);
                    }
                }
                (q_sum, l_sum, yc)
            }
            V5WitnessMode::F16Mq => {
                let (f_pairs, l_lin, rb) = self.expand_mq16(seed_h);
                let n = p.n_dim;
                let n_pairs = (n * (n + 1)) / 2;
                let w_pairs = f16_mat_mul_chi136_public(&f_pairs, n_pairs, rb, p.m_dim, &chi_eq);
                let l_w = f16_mat_mul_chi136_public(&l_lin, n, rb, p.m_dim, &chi_eq);
                let mut q_elem = vec![GF136_ZERO; n];
                for i in 0..n {
                    q_elem[i] = q_e[4 * i]
                        .xor(gf136_scale_aes_ct(q_e[4 * i + 1], OMEGA16_AES))
                        .xor(gf136_scale_aes_ct(q_e[4 * i + 2], OMEGA16_AES_2))
                        .xor(gf136_scale_aes_ct(q_e[4 * i + 3], OMEGA16_AES_3));
                }
                let mut idx = 0usize;
                let mut q_sum = GF136_ZERO;
                let mut l_sum = GF136_ZERO;
                for i in 0..n {
                    let qi = q_elem[i];
                    let q_sq = mul_tag(qi, qi);
                    q_sum = q_sum.xor(gf136_mul_ct(w_pairs[idx], q_sq));
                    idx += 1;
                    let mut qr_i = GF136_ZERO;
                    for &qj in q_elem.iter().take(n).skip(i + 1) {
                        qr_i = qr_i.xor(mul_tag(w_pairs[idx], qj));
                        idx += 1;
                    }
                    q_sum = q_sum.xor(mul_tag(qr_i, qi));
                    l_sum = l_sum.xor(mul_tag(l_w[i], qi));
                }
                let mut yc = GF136_ZERO;
                for (k, &ck) in chi_eq.iter().enumerate() {
                    let yb = y_raw[k >> 1];
                    let yv = if (k & 1) == 0 { yb & 0x0F } else { (yb >> 4) & 0x0F };
                    if yv != 0 {
                        yc = yc.xor(gf136_scale_aes_ct(ck, emb16_aes_ct(yv)));
                    }
                }
                (q_sum, l_sum, yc)
            }
            V5WitnessMode::F4MinRank => {
                let (a_raw, rb, k_free) = self.expand_mr4_right_a(seed_h);
                let (m, n, r) = (p.m_dim, p.n_dim, p.r_rank);
                let mut w_flat = Vec::with_capacity(m * n);
                w_flat.extend_from_slice(&chi_eq);
                w_flat.extend_from_slice(&f4_at_mul_chi136_public(&a_raw, p.k_par, rb, k_free, &chi_eq));

                let mut q_s = vec![GF136_ZERO; m * r];
                for idx in 0..(m * r) {
                    q_s[idx] = q_e[2 * idx].xor(gf136_scale_aes_ct(q_e[2 * idx + 1], ZETA4_AES));
                }
                let cp_base = 2 * m * r;
                let mut q_cp = vec![GF136_ZERO; r * (n - r)];
                for idx in 0..(r * (n - r)) {
                    q_cp[idx] = q_e[cp_base + 2 * idx]
                        .xor(gf136_scale_aes_ct(q_e[cp_base + 2 * idx + 1], ZETA4_AES));
                }
                let mut q_sum = GF136_ZERO;
                let mut l_sum = GF136_ZERO;
                for i in 0..m {
                    let w_row = i * n;
                    for a in 0..r {
                        let mut qr_ia = GF136_ZERO;
                        for j in 0..(n - r) {
                            qr_ia = qr_ia.xor(mul_tag(w_flat[w_row + r + j], q_cp[a * (n - r) + j]));
                        }
                        let qs_ia = q_s[i * r + a];
                        q_sum = q_sum.xor(mul_tag(qr_ia, qs_ia));
                        l_sum = l_sum.xor(mul_tag(w_flat[w_row + a], qs_ia));
                    }
                }
                let mut yc = GF136_ZERO;
                for (k, &ck) in chi_eq.iter().enumerate() {
                    let b0 = (y_raw[(2 * k) >> 3] >> ((2 * k) & 7)) & 1;
                    let b1 = (y_raw[(2 * k + 1) >> 3] >> ((2 * k + 1) & 7)) & 1;
                    let yv = b0 | (b1 << 1);
                    if yv != 0 {
                        yc = yc.xor(gf136_scale_aes_ct(ck, emb4_aes_ct(yv)));
                    }
                }
                (q_sum, l_sum, yc)
            }
        };

        let a1_gf = Gf136::from_bytes(a1_bytes.try_into().unwrap());
        let q_eval = q_star
            .xor(quad_sum)
            .xor(mul_tag(lin_sum, z_d))
            .xor(gf136_mul_ct(y_chi, z_d_sq));
        let a0_hat = q_eval.xor(mul_tag(a1_gf, z_d));

        let mut v_chk_bytes = [0u8; 144 * 17];
        for (r, &vt) in v_tilde_chk.iter().enumerate() {
            v_chk_bytes[17 * r..17 * (r + 1)].copy_from_slice(&vt.to_bytes());
        }
        let h_v_hat = shake256_32(&[
            b"InkPool-V5-Hv|",
            &self.param_tag,
            &v_chk_bytes,
            &a0_hat.to_bytes(),
        ]);
        let c_2_hat = shake256_32(&[
            b"InkPool-V5-Ch2|",
            &self.param_tag,
            &h_1,
            u_tilde,
            a1_bytes,
            &h_v_hat,
        ]);
        ct_eq_u8_slice(&c_2, &c_2_hat) == 0xFF
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_axis5a_all_three_toy_engines_and_turbo_sets() {
        for sp in [
            INKPOOL_V5_MQ2_BTREE_TOY,
            INKPOOL_V5_MQ2_TCITH_TOY,
            INKPOOL_V5_MQ2_K4_TOY,
            INKPOOL_V5_MQ16_TURBO_128,
            INKPOOL_V5_MQ2_TURBO_128,
            INKPOOL_V5_MR4_TURBO_128,
            INKPOOL_V5_TCITH_TURBO_128,
        ] {
            let sg = Axis5ASign::new(sp);
            let (pk, sk) = sg.keygen_with_seed(b"rs-v5-unit-kg");
            assert_eq!(pk.len(), sp.pk_bytes());
            assert_eq!(sk.len(), sp.sk_bytes());
            let sig = sg.sign_with_rand(&sk, b"phase5-axis5a-unit-msg", b"rs-v5-opt");
            assert_eq!(sig.len(), sp.sig_bytes());
            assert!(sg.verify(&pk, b"phase5-axis5a-unit-msg", &sig), "Verify failed on {}", sp.name);
            assert!(!sg.verify(&pk, b"phase5-axis5a-unit-msg!", &sig));
            let mut bad = sig.clone();
            bad[35] ^= 1;
            assert!(!sg.verify(&pk, b"phase5-axis5a-unit-msg", &bad));
            assert!(sg.validate_secret_key(&sk), "validate_secret_key failed on {}", sp.name);
        }
    }

    #[test]
    fn test_pos_to_rep_vat_matches_leaf_pos_and_seq_cursor() {
        for sp in [
            INKPOOL_V5_MQ2_BTREE_TOY,
            INKPOOL_V5_MQ2_TCITH_TOY,
            INKPOOL_V5_MQ2_K4_TOY,
        ] {
            let n_leaves = sp.total_leaves();
            let mut seen = vec![false; n_leaves];
            for (e, &k_e) in sp.k_slice().iter().enumerate() {
                for d in 0..(1usize << k_e) {
                    let pos = sp.leaf_pos(e, d);
                    assert!(!seen[pos]);
                    seen[pos] = true;
                    assert_eq!(sp.pos_to_rep_vat(pos), (e, d));
                }
            }
            assert!(seen.into_iter().all(|v| v));

            let mut cur = SeqPosCursor::new(&sp);
            for pos in 0..n_leaves {
                assert_eq!(cur.next_rep_vat(), sp.pos_to_rep_vat(pos));
            }
        }
    }

    #[test]
    fn test_grind_pow_v5_4x_checked_add_exhaustion_and_salt16_retry() {
        let toy = INKPOOL_V5_MQ2_TCITH_TOY;
        assert!(grind_pow_v5_4x_from(&toy, b"test|", &[0x55u8; 32], None, u32::MAX - 2).is_none());

        // Use a dummy param with w_grind = 31 and start near u32::MAX - 7 so both 4-nonce batches fail -> None.
        let mut impossible = toy;
        impossible.w_grind = 31;
        impossible.t_open = 1;
        assert!(grind_pow_v5_4x_from(&impossible, b"test|", &[0x11u8; 32], None, u32::MAX - 7).is_none());

        // Force attempt 0 exhaustion in BOTH TCitH and Merged engines via initial_start_nonce = u32::MAX -> salt16 retry!
        for sp in [
            INKPOOL_V5_MQ2_TCITH_TOY,
            INKPOOL_V5_MQ2_BTREE_TOY,
            INKPOOL_V5_MQ2_K4_TOY,
        ] {
            let sg = Axis5ASign::new(sp);
            let (pk, sk) = sg.keygen_with_seed(b"salt-retry-kg");
            let seed_h: [u8; 32] = pk[0..32].try_into().unwrap();
            let mut seed_w = [0u8; 32];
            seed_w.copy_from_slice(&sk[32..64]);
            let tr = &sk[64..96];
            let orig_salt = [0x99u8; 16];
            let root_seed = [0x33u8; 16];
            let sig = if sp.engine == V5EngineKind::TcithSubfieldQs {
                sg.sign_tcith_with_initial_start_nonce(
                    &seed_h,
                    &seed_w,
                    tr,
                    b"retry-msg",
                    &orig_salt,
                    &root_seed,
                    u32::MAX,
                )
            } else {
                sg.sign_merged_with_initial_start_nonce(
                    &seed_h,
                    &seed_w,
                    tr,
                    b"retry-msg",
                    &orig_salt,
                    &root_seed,
                    u32::MAX,
                )
            };
            assert_ne!(&sig[0..16], &orig_salt, "salt16 retry must re-seed salt");
            assert!(sg.verify(&pk, b"retry-msg", &sig));
        }
    }

    #[test]
    fn test_phase7d_and_mr4_cat1_profiles_roundtrip_and_tamper() {
        assert_eq!(INKPOOL_V7_MQ2_7X18_2110.sig_bytes(), 2110);
        assert_eq!(INKPOOL_V7_MQ2_7X19_2094.sig_bytes(), 2094);
        assert_eq!(INKPOOL_V7_MQ2_6X20_2088.sig_bytes(), 2088);
        assert_eq!(INKPOOL_V7_MQ2_6X21_2056.sig_bytes(), 2056);
        assert_eq!(INKPOOL_V7_MQ2_MERGED67_6X19_2116.sig_bytes(), 2116);
        assert_eq!(INKPOOL_V7_MR4_CAT1_TURBO.wit_bits(), 318);
        assert_eq!(INKPOOL_V7_MR4_CAT1_TURBO.wit_bytes(), 40);
        assert_eq!(INKPOOL_V7_MR4_CAT1_TURBO.pad_zero_bits(), 2);
        assert_eq!(INKPOOL_V7_MR4_CAT1_TURBO.pk_bytes(), 72);
        assert_eq!(INKPOOL_V7_MR4_CAT1_TURBO.sk_bytes(), 168);
        assert_eq!(INKPOOL_V7_MR4_CAT1_TURBO.sig_bytes(), 3000);

        // Live round-trip + tamper checks on fast Wave 2 signatures & MR4-v7-Cat1 (plus 7x18 streaming).
        for sp in [
            INKPOOL_V7_MR4_CAT1_TURBO,
            INKPOOL_V7_MQ2_7X18_2110,
        ] {
            let sg = Axis5ASign::new(sp);
            let (pk, sk) = sg.keygen_with_seed(b"v7-unit-kg");
            assert_eq!(pk.len(), sp.pk_bytes());
            assert_eq!(sk.len(), sp.sk_bytes());
            assert!(sg.validate_secret_key(&sk));
            let sig = sg.sign_with_rand(&sk, b"v7-unit-msg", b"v7-unit-opt");
            assert_eq!(sig.len(), sp.sig_bytes());
            assert!(sg.verify(&pk, b"v7-unit-msg", &sig), "verify failed on {}", sp.name);
            assert!(!sg.verify(&pk, b"v7-unit-msg!", &sig));
            let mut bad = sig.clone();
            bad[sig.len() - 1] ^= 1;
            assert!(!sg.verify(&pk, b"v7-unit-msg", &bad));
            if sp.pad_zero_bits() > 0 {
                let rem_w = sp.wit_bits() & 7;
                for bit in rem_w..8 {
                    let mut bad_d = sig.clone();
                    bad_d[52 + sp.wit_bytes() - 1] ^= 1u8 << bit;
                    assert!(!sg.verify(&pk, b"v7-unit-msg", &bad_d));
                    if sp.engine() != V5EngineKind::TcithSubfieldQs && sp.tau() > 1 {
                        let mut bad_c = sig.clone();
                        bad_c[52 + sp.wit_bytes() + 35 + sp.wit_bytes() - 1] ^= 1u8 << bit;
                        assert!(!sg.verify(&pk, b"v7-unit-msg", &bad_c));
                    }
                }
            }
            let rem_syn = sp.syn_bits() & 7;
            if rem_syn != 0 {
                for bit in rem_syn..8 {
                    let mut bad_pk = pk.clone();
                    let last_i = bad_pk.len() - 1;
                    bad_pk[last_i] ^= 1u8 << bit;
                    assert!(!sg.verify(&bad_pk, b"v7-unit-msg", &sig));
                }
            }
        }
    }

    #[test]
    fn test_rank_f4_matrix_ct_matches_naive_across_shapes_and_ranks() {
        fn rank_f4_naive(mat: &[u8], rows: usize, cols: usize) -> usize {
            const INV: [u8; 4] = [0, 1, 3, 2];
            let mut w: Vec<u8> = mat.iter().map(|&v| v & 3).collect();
            let mut rk = 0usize;
            for c in 0..cols {
                let Some(pr) = (rk..rows).find(|&r| w[r * cols + c] != 0) else {
                    continue;
                };
                if pr != rk {
                    for j in 0..cols {
                        w.swap(rk * cols + j, pr * cols + j);
                    }
                }
                let inv = INV[w[rk * cols + c] as usize];
                for j in c..cols {
                    w[rk * cols + j] = f4_mul_ct(w[rk * cols + j], inv);
                }
                for r in 0..rows {
                    if r != rk && w[r * cols + c] != 0 {
                        let f = w[r * cols + c];
                        for j in c..cols {
                            let pv = w[rk * cols + j];
                            w[r * cols + j] ^= f4_mul_ct(f, pv);
                        }
                    }
                }
                rk += 1;
                if rk == rows {
                    break;
                }
            }
            rk
        }

        // Zero matrix, duplicate rows, rank-0/1/2/3 MR4 (25x3), wide (3x7), square (4x4)
        assert_eq!(rank_f4_matrix(&[0u8; 75], 25, 3), 0);
        let mut r2 = vec![0u8; 75];
        r2[0] = 1;
        r2[3 + 1] = 2;
        r2[6] = 3;
        r2[6 + 1] = 1;
        assert_eq!(rank_f4_matrix(&r2, 25, 3), 2);

        let mut rng = Shake256::new();
        rng.absorb(b"ct-rank-f4-exhaustive-test");
        for &(rows, cols) in &[(25, 3), (27, 3), (28, 3), (3, 7), (4, 4), (6, 4), (1, 5), (5, 1)] {
            let mut buf = vec![0u8; rows * cols];
            for trial in 0..40 {
                rng.squeeze(&mut buf);
                for b in &mut buf {
                    *b &= if trial % 5 == 0 { 1 } else { 3 };
                }
                if trial % 7 == 0 {
                    // Force zero first column to exercise missing-pivot columns
                    for r in 0..rows {
                        buf[r * cols] = 0;
                    }
                }
                assert_eq!(
                    rank_f4_matrix(&buf, rows, cols),
                    rank_f4_naive(&buf, rows, cols),
                    "CT rank_f4_matrix mismatch on {}x{} trial {}",
                    rows,
                    cols,
                    trial
                );
            }
        }
    }

    #[test]
    fn test_carry_bin_agg_matches_naive_ref_all_depths_and_punctures() {
        let mut xof = Shake256::new();
        xof.absorb(b"carry-bin-agg-bitexact-test");
        for &(tau, k_depths, ell_b) in &[
            (4usize, [10usize, 9, 9, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 22usize),
            (3, [7, 8, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 38),
            (2, [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 41),
            (2, [5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 56),
            (2, [4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 75),
            (2, [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 19),
        ] {
            let k_slice = &k_depths[..tau];
            let k_hi = *k_slice.iter().max().unwrap();
            let mut deltas = vec![0usize; tau];
            for (e, &k_e) in k_slice.iter().enumerate() {
                let mut b = [0u8; 4];
                xof.squeeze(&mut b);
                deltas[e] = (u32::from_le_bytes(b) as usize) & ((1usize << k_e) - 1);
            }
            let mut agg_s = CarryBinAgg::new(tau, k_slice, ell_b);
            let mut agg_v = CarryBinAgg::new(tau, k_slice, ell_b);
            let mut ref_tot = vec![0u8; tau * ell_b];
            let mut ref_s = vec![0u8; tau * k_hi * ell_b];
            let mut ref_v = vec![0u8; tau * k_hi * ell_b];
            let mut leaf = vec![0u8; ell_b];
            for (e, &k_e) in k_slice.iter().enumerate() {
                let n = 1usize << k_e;
                for d in 0..n {
                    xof.squeeze(&mut leaf);
                    agg_s.push_leaf(e, d, &leaf);
                    for b in 0..ell_b {
                        ref_tot[e * ell_b + b] ^= leaf[b];
                    }
                    for beta in 0..k_e {
                        if ((d >> beta) & 1) != 0 {
                            let dst = &mut ref_s[(e * k_hi + beta) * ell_b..(e * k_hi + beta + 1) * ell_b];
                            for b in 0..ell_b {
                                dst[b] ^= leaf[b];
                            }
                        }
                    }
                    if d == deltas[e] {
                        agg_v.push_zero(e, d);
                    } else {
                        agg_v.push_leaf(e, d, &leaf);
                        let wd = d ^ deltas[e];
                        for beta in 0..k_e {
                            if ((wd >> beta) & 1) != 0 {
                                let dst =
                                    &mut ref_v[(e * k_hi + beta) * ell_b..(e * k_hi + beta + 1) * ell_b];
                                for b in 0..ell_b {
                                    dst[b] ^= leaf[b];
                                }
                            }
                        }
                    }
                }
            }
            agg_v.finalize_verifier(&deltas);
            let mut got = vec![0u8; ell_b];
            for (e, &k_e) in k_slice.iter().enumerate() {
                agg_s.write_total_bytes(e, &mut got);
                assert_eq!(got, &ref_tot[e * ell_b..(e + 1) * ell_b]);
                for beta in 0..k_e {
                    agg_s.write_col_bytes(e, beta, &mut got);
                    assert_eq!(got, &ref_s[(e * k_hi + beta) * ell_b..(e * k_hi + beta + 1) * ell_b]);
                    agg_v.write_col_bytes(e, beta, &mut got);
                    assert_eq!(got, &ref_v[(e * k_hi + beta) * ell_b..(e * k_hi + beta + 1) * ell_b]);
                }
            }
        }
    }

    #[test]
    fn test_phase8_compact_and_192var_profiles_wire_sizes_and_roundtrip() {
        assert_eq!(INKPOOL_V8_MQ2_7X19_T98.pk_bytes(), 53);
        assert_eq!(INKPOOL_V8_MQ2_7X19_T98.sig_bytes(), 2110);
        assert_eq!(INKPOOL_V8_MQ2_6X21_T101.pk_bytes(), 53);
        assert_eq!(INKPOOL_V8_MQ2_6X21_T101.sig_bytes(), 2088);
        assert_eq!(INKPOOL_V8_MQ2_192VAR.wit_bytes(), 24);
        assert_eq!(INKPOOL_V8_MQ2_192VAR.pk_bytes(), 56);
        assert_eq!(INKPOOL_V8_MQ2_192VAR.sig_bytes(), 2106);
        assert!(INKPOOL_V8_MQ2_192VAR.sig_bytes() <= 2115);

        // Live streaming sign + verify + tamper rejection on 192-var compact profile
        let sg = Axis5ASign::new(INKPOOL_V8_MQ2_192VAR);
        let (pk, sk) = sg.keygen_with_seed(b"v8-192var-kg");
        assert!(sg.validate_secret_key(&sk));
        let sig = sg.sign_with_rand(&sk, b"v8-192var-msg", b"v8-192var-opt");
        assert_eq!(sig.len(), 2106);
        assert!(sg.verify(&pk, b"v8-192var-msg", &sig));
        assert!(!sg.verify(&pk, b"v8-192var-msg!", &sig));
        let mut bad = sig.clone();
        bad[sig.len() - 1] ^= 1;
        assert!(!sg.verify(&pk, b"v8-192var-msg", &bad));
        let mut bad_d = sig.clone();
        bad_d[52] ^= 1;
        assert!(!sg.verify(&pk, b"v8-192var-msg", &bad_d));
    }
}
