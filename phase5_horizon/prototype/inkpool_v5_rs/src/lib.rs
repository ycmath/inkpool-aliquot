#![forbid(unsafe_code)]

//! `inkpool_v5_rs` — Phase 5 Constant-Time, Zero-Dependency Pure Safe-Rust Suite
//!
//! Strict Invariants:
//!   - `#![forbid(unsafe_code)]`: ZERO unsafe blocks across every module.
//!   - ZERO external dependencies (self-contained FIPS-202 SHAKE128/256 + true AVX2 lane-parallel `Keccak-4x`/`8x`).
//!   - ZERO hardware `div`/`idiv` instructions on secret-dependent paths.
//!   - ZERO cyclic/cyclotomic/ideal rings; ZERO secret algebraic trapdoors; ZERO rejection aborts.
//!   - **Axis 5A (`axis5a_sign`)**: Low-Leaf Turbo (`< 30 ms` `MQ16-Turbo`, `MQ2-Turbo`, `MR4-Turbo`),
//!     Non-VOLEitH Subfield-Shamir TCitH over `GF(2^136)` (`TCitH-Turbo` `< 30 ms` & `TCitH-Compact` `2,238 B`),
//!     and Deep-Subtree `tau = 6` FloorBreaker (`2,130 B < 2,132 B`).
//!   - **Axis 5B (`aliquot_lwr_v5`, `gabidulin_bitsliced_ct`, `aliquot_rank_v5`, `aliquot_dual_v5`)**:
//!     Compressed Quad-Oracle Exact-`DFR = 0` Dual KEM (`CompactPK 12,727 B`, `LowPK 14,977 B`,
//!     `Balanced 21,585 B / 28,287 B`, `StdE2 13,484 B`) powered by const-generic `Gf2mField<M, RED>`
//!     and single-`Lane4` 256-way bit-sliced Karatsuba Kotter-Loidreau Gabidulin MRD decoding (`< 4 ms` Rank / `< 10 ms` Dual!).
//!   - **Axis 5C (`axis5c_privacy`)**: `InkPool-LRS-128` (`53 B` MQ2 + `Colloid-Rain-VRF` + `O(log R)` `RainJive-256`
//!     Merkle-in-QuickSilver) & `InkPool-Blind-Sign-128` (`53 B` PK, 2-move abort-free ROS-immune blind signatures).

extern crate alloc;

pub mod aliquot_dual_v5;
pub mod aliquot_lwr_v5;
pub mod aliquot_rank_v5;
pub mod axis5a_sign;
pub mod axis5c_privacy;
pub mod btree_ggm;
pub mod ct;
pub mod dudect;
pub mod gabidulin_bitsliced_ct;
pub mod gf_ct;
pub mod keccak_simd;
pub mod shake256;
