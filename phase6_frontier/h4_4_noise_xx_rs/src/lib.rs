//! Phase 6 `H2.4` (`Aliquot-v6-Dual-Cat1`) + `H4.4` (`#![no_std]` Post-Oracle `Noise_XX`)
//! Safe-Rust Cryptographic Library.
//!
//! Strict Crate Invariants & Explicit Scope:
//!   - `#![forbid(unsafe_code)]` (zero raw-pointer, FFI, or non-safe blocks anywhere)
//!   - `#![no_std]` + `extern crate alloc` (0 `std` imports anywhere in library core)
//!   - 0 external crate dependencies (`[dependencies]` completely empty)
//!   - 0 hardware `div`/`idiv` instructions in the compiled `#![no_std]` library release ASM TU
//!     (measured via `cargo rustc --release --lib -- --emit=asm -C llvm-args=-x86-asm-syntax=intel`;
//!     the separate `std` benchmark harness binary TU is excluded from the library TU count)
//!   - Zero cyclotomic/structured ideal lattices (the dual KEM combines an unstructured Matrix-LWR
//!     leg over `Z_q` and a Rank-Metric Gabidulin leg over `GF(2^m)`), zero trapdoors, zero
//!     rejection-sampling aborts, and exact `DFR = 0` on honest LWR/Rank inputs (rank-sampler
//!     total-panic-free bad-event union bound `<= 2^-139.195`).
//!   - Constant-time audit scope: `AliquotV6DualCat1Kem::decaps_ct` (including bit-sliced
//!     Gabidulin decoding and LWR decapsulation) is verified with `10,000` timed Dudect executions
//!     (`5,000` per Cat-1 profile = `2,500` two-class pairs each). `Mq2TurboSign::sign_with_rand`
//!     uses public transcript-dependent counter grinding and is outside the KEM `decaps_ct` Dudect
//!     harness.

#![forbid(unsafe_code)]
#![no_std]

extern crate alloc;

pub mod aliquot_dual_v6;
pub mod aliquot_lwr_v6;
pub mod aliquot_rank_v5;
pub mod btree_ggm;
pub mod ct;
pub mod gabidulin_bitsliced_ct;
pub mod gf_ct;
pub mod keccak_simd;
pub mod mq2_turbo;
pub mod noise_xx;
pub mod shake256;
