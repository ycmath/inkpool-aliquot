#![forbid(unsafe_code)]

//! `inkpool_rs` — Zero-unsafe, zero-dependency, constant-time Rust implementation of
//! structure-free InkPool / Aliquot post-quantum cryptographic primitives.

pub mod aliquot_kem;
pub mod colloid_prf;
pub mod ct;
pub mod dudect;
pub mod inkpool_sign;
pub mod matrix_ct;
pub mod shake256;
