#![forbid(unsafe_code)]

//! `inkpool_v4_rs` — Phase 4 Constant-Time, Zero-Dependency Pure Safe-Rust Suite
//!
//! Strict Invariants:
//!   - `#![forbid(unsafe_code)]`: ZERO unsafe blocks across every module.
//!   - ZERO external dependencies (self-contained FIPS-202 SHAKE128/256 & 4-way `Keccak-4x`).
//!   - ZERO cyclic/cyclotomic/ideal rings; ZERO secret algebraic trapdoors; ZERO rejection aborts.
//!   - Leap 1A (`Aliquot-Rank-KEM-v4`): Constant-Time O(N^2) Kotter-Loidreau Linearized Welch-Berlekamp
//!     Gabidulin MRD decoder + bit-interleaving squaring + sparse-`poly_lo` SWAR Karatsuba `F_{2^173}`
//!     (accelerating Decaps from `8.56 s` to `< 25 ms` with exact `DFR = 0` & 100% Phase 3 wire parity!).
//!   - Leap 1B (`Aliquot-v4-Dual-ZeroDFR-KEM`): Quad-Oracle (`O_Abelian, O_SVP, O_CodeAlg, O_RankAlg`)
//!     exact `DFR = 0` combiner (`Aliquot-LWR` + Fast-CT `Aliquot-Rank-KEM`, `30,916 B` PK / `34,105 B` CT).
//!   - Leap 2 (`InkPool-v4-VOLE-Sign`): Sub-ML-DSA-44 zero-ring, zero-lattice signatures over `F_{2^128}`
//!     (`2,364 B` / `2,300 B` `F_2`-MQ, `2,404 B` `F_16`-MQ, `2,484 B` `F_4`-MinRank; `53-68 B` PK).

pub mod aliquot_dual_zerodfr_kem;
pub mod aliquot_lwr_ct;
pub mod aliquot_rank_kem_v4;
pub mod btree_ggm;
pub mod ct;
pub mod dudect;
pub mod gabidulin_fast_ct;
pub mod gf2m_ct;
pub mod inkpool_v4_sign;
pub mod keccak4x;
pub mod shake256;
