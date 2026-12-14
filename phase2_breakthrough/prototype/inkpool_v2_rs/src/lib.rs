#![forbid(unsafe_code)]

//! `inkpool_v2_rs` — Phase 2 Zero-Unsafe, Zero-Dependency, Constant-Time Rust Crate
//! featuring Breakthrough 3A (`Keccak-4x` 4-way SWAR/SIMD FIPS-202), Constant-Time Binary GGM
//! Seed Trees, `Aliquot-v2-Expander-KEM`, `InkPool-Hypercube-Sign`, and `Colloid-v2-PRF`.

pub mod aliquot_v2_kem;
pub mod colloid_v2_prf;
pub mod ct;
pub mod dudect;
pub mod gf256_ct;
pub mod ggm_tree;
pub mod inkpool_hypercube_sign;
pub mod keccak4x;
pub mod shake256;
