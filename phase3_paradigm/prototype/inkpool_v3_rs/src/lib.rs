#![forbid(unsafe_code)]

//! `inkpool_v3_rs` — Phase 3 Constant-Time, Zero-Dependency Pure Safe-Rust Crate
//! implementing:
//!   - `gf2m_ct`: Branchless, table-free SWAR carryless `F_{2^m}` arithmetic + Itoh-Tsujii CT inversion
//!   - `gabidulin_ct`: Constant-time public linearized Welch-Berlekamp Gabidulin MRD rank decoder (`DFR = 0`)
//!   - `btree_ggm`: Unified Multi-Punctured GGM Batch Tree (`BTree`) accelerated by `Keccak-4x`
//!   - `aliquot_rank_kem`: Axis Omega-1 (`Aliquot-Rank-KEM`)
//!   - `inkpool_rank_vole_sign`: Axis Omega-2 (`InkPool-Rank-VOLE-Sign`)
//!   - `colloid_vrf`: Axis Omega-3A (`Colloid-VRF`)
//!   - `threshold_inkpool`: Axis Omega-3B (`Threshold-InkPool-Sign`)

pub mod aliquot_rank_kem;
pub mod btree_ggm;
pub mod colloid_vrf;
pub mod ct;
pub mod dudect;
pub mod gabidulin_ct;
pub mod gf2m_ct;
pub mod inkpool_rank_vole_sign;
pub mod keccak4x;
pub mod shake256;
pub mod threshold_inkpool;
