/-
  InkPool / Aliquot Phase 6 & Phase 7 — Track H4.4 / 7B / 7D Formal Verification Root Module
  Pure Lean 4.36.0 Core (`0` Mathlib dependencies, `0` `sorry`, `0` custom axioms,
  `0` `native_decide`).

  Submodules (40 modules total):
  Pillar 1 — Theorem P5-5A.1 Universal Signature Floor:
  - `InkPoolProofs.SteinerCertData` (+ `SteinerKDefs`, `SteinerFPDefs`, `SteinerV0A..E`,
    `SteinerVerify0..5`): Normal-form complete-heap Steiner DP & Chernoff tables (verified in
    the Lean kernel inside `TheoremP5_5A1`).
  - `InkPoolProofs.TheoremP5_5A1`: Theorem P5-5A.1 universal signature floor (`L ≤ 2^20` and
    `L ≤ 2^30`, `Merged` & `TCitH`), exact dyadic-interval DP certificate,
    and `Lemma P5-5A.3` `k`-ary GGM sibling efficiency inequality.
  - `InkPoolProofs.RandomSubtreePruning`: Random Subtree Pruning Universal Arbitrary-Partition
    Floor Theorem (`A_T ≤ m_H(τ) / (τ^τ · z^{T + τ - 1})` for `z = a/b ∈ [1/2, 1)`), 5 exact
    pruning checks, universal arbitrary-partition floors (`L ≤ 2^20 → ≥ 2,062 B` at `w ≥ 21`
    / `≥ 2,027 B` at `w ≥ 16`, cutting uniform gap to `80 B`; `L ≤ 2^24 → ≥ 1,976 B` /
    `≥ 1,946 B`), and `> 4.2328` bits unavoidable coloring loss on `17^8`.
  - `InkPoolProofs.UniformGridOptL20` (+ `SteinerInterleaved`, `SteinerSymHelpers`,
    `SteinerGrid13_14` [`w ≥ 21` handles `τ ≥ 14`, `w ≥ 16` handles `τ ≥ 15`],
    `SteinerGrid7`..`SteinerGrid12`): Unconstrained `1`-round uniform-grid
    (`L = tau · 2^K ≤ 2^20`) exact lower bounds proving `sigBytesTCitH ≥ 2,142 B` (`w ≥ 21`)
    and `≥ 2,107 B` (`w ≥ 16`), with tight witness `(tau = 7, K = 17, tOpen = 100)`.
  - `InkPoolProofs.UniformGridOptL24`: Machine-checked pruning exclusions + 5 exact Kronecker
    weight-DP exclusions (`(6,19,98)`, `(6,20,98)`, `(6,21,98)`, `(7,18,94)`, `(7,19,94)`) +
    constructive optimal witness `(tau = 6, K = 21, tOpen = 99)`, proving `≥ 2,056 B` (`w ≥ 21`)
    and `≥ 2,026 B` (`w ≥ 16`) across all admissible uniform interleaved grids up to `L ≤ 2^24`.

  Pillar 2 — Aliquot Deterministic Zero-DFR, Extension Degree & `U_2 L U_1` Grassmannian Bound:
  - `InkPoolProofs.AliquotZeroDFR`: Exact deterministic `DFR = 0` proofs for `Aliquot-LWR-v5`,
    `Aliquot-v6-Dual-Cat1` (`H2.4`), `Aliquot-Rank-v5` (`Bal`, `CompactPK`, `StdE2`),
    `Aliquot-Rank-v7-Bal-Lane4` (`m = 173, N = 168, K = 2, t = 83, 2K + 3t = 253`), and
    `Lemma 6.2` rank extension-degree lower bound (`m ≥ 149 ⟹ m ≥ 151`).
  - `InkPoolProofs.GrassmannU2LU1`: Full rank `rk(topRows d (U_2 L U_1)) = d`, analytic TV
    bound `Δ(D_d, U_d) ≤ 1 - ∏_{i=0}^{d-1}(1 - 2^{i-(m-d)}) < 2^{2d-m}`, exact coordinate
    bias `Pr[e_0 ∈ F] = (2^d - 1)/2^m + 2^{d - 2m}`, `m = 4, d = 2` kernel `decide`
    (`Pr[1 ∈ F] = 13/64`, `TV = 61/2240 ≤ 5/8`), and `m = 173` parameter certificates
    (`d ∈ {9, 8, 11}`, joint union bound `< 2^{-150.892}`, and 3-decimal boundary proofs).

  Pillar 3 — Nyberg S-Box & H3.4 Tensor One-Hot Orthogonality:
  - `InkPoolProofs.NybergAndTensor`: Total abort-free Nyberg S-Box gadget (`Lemma P5C-3`) over
    arbitrary and characteristic-2 fields, plus `H3.4` Tensor One-Hot Orthogonality Soundness
    eliminating the characteristic-2 odd-weight 3-sum XOR forgery trap.

  Pillar 4 — Implementation Bridges (4 Formal Bridges closing Phase 6.1 Option C):
  - `InkPoolProofs.Bridge1PrefixGuard`: Non-full-ring `1 ≤ R ≤ 32^4` 4D radix-32 lexicographic
    prefix-guard soundness, completeness, out-of-bounds rejection, and 4D padded-ring tensor
    contraction authenticity (`axis5c_privacy.rs`).
  - `InkPoolProofs.Bridge2VoleMaskHVZK`: `Lemma P5C-4` even-order `B_3` deanonymization leak
    derived from the 4D QuickSilver `X^3` polynomial coefficient, single-lane 3-VOLE upper-triangular
    affine bijection & witness hiding, and Phase 6.1 2-lane 256-bit 6-mask HVZK bijection,
    `V`-completeness, witness-hiding transcript bijection, and Stage-1 union bound (`axis5c_privacy.rs`).
  - `InkPoolProofs.Bridge3LwrMachineRefinement`: Signed fixed-width `Int32`/`UInt32`/`Int64`
    overflow-free machine-arithmetic refinement of `aliquot_lwr_v5.rs`, `aliquot_lwr_v6.rs`
    (including genuine `Int64` bitwise `&`/`>>`, `UInt32.toInt32`, left-folded `prefixDotI32`,
    and multi-block 4-way unrolled `axpy4_i32_row`), discharging `DFR = 0` (`16,367 < 16,384`).
  - `InkPoolProofs.Bridge4FrobOrder`, `InkPoolProofs.Bridge4GabidulinDecoder`, &
    `InkPoolProofs.Bridge4GF2Instances`: Bit-sliced `Lane4` 256-slot non-overlap & `lane4_shl2`
    spec, all-level even & odd Karatsuba + zero-padding exactness, pure-kernel `GF(2^{31}/0x9)` /
    `GF(2^{151}/0x9)` / `GF(2^{173}/0x125)` Frobenius order & Rabin prime-degree irreducibility
    certificates with constructive `[IsCharTwoField]` quotient-ring instances and `F2LinIndep`
    for `g_i = X^i`, first-principles Gabidulin MRD construction (`AliquotZeroDFR.IsMRDCode`),
    full Kötter–Loidreau loop invariant + finite-window tracked-`u` bit-sliced loop refinement
    + Frobenius normalization + Ore `q`-division exact recovery instantiated concretely on
    `GF(2^{151})` (`[150, 2]`, `Aliquot-v6-Dual-Cat1` `K = 1 ↪ [150, 2]`), `GF(2^{173})`
    (`[168, 2]`), and `GF(2^{31})` (`[30, 9]`), plus a live kernel-executed nonzero-error
    `GF(2^5)` stress witness (`gabidulin_bitsliced_ct.rs`).
  - `InkPoolProofs.Bridge4PackedLayer4A`, `InkPoolProofs.Bridge4PackedLayer4B`, &
    `InkPoolProofs.Bridge4PackedRefinement`: Full loop-level packed 4-word `Lane4` /
    `BitSliceVec` refinement of `GabidulinBitSlicedCt::decode_ct` into `klTruncDecode` —
    bit-plane homomorphisms (`bsXor`, `bsMaskSelect`, `bsShl2`), Karatsuba/schoolbook `bsMul`
    + `bsReduce` + `bsSq` (`bsSq151Fast_eq_bsSq`) + constant-time `GfWords` zero-check/select,
    strict 255-slot disjointness vs tight Rust 256-slot boundary (`2*K + 3*t < 256`), tightened
    `keep_mask` guard soundness (`2*K + 3*t < 255 ⟹ maxVn ≤ 253 ∧ keepMask[u_off + i] = false`),
    tracked `u`/`V`/`N` packed loop invariants, Frobenius normalization, Ore `q`-division, and
    end-to-end `DFR = 0` over `GF(2^{151})`, `GF(2^{173})` (`CompactPK` & `Rank-v7-Bal-Lane4`),
    `GF(2^{31})`, and live `GF(2^5)`.
-/

import InkPoolProofs.SteinerCertData
import InkPoolProofs.TheoremP5_5A1
import InkPoolProofs.RandomSubtreePruning
import InkPoolProofs.UniformGridOptL20
import InkPoolProofs.UniformGridOptL24
import InkPoolProofs.AliquotZeroDFR
import InkPoolProofs.GrassmannU2LU1
import InkPoolProofs.NybergAndTensor
import InkPoolProofs.Bridge1PrefixGuard
import InkPoolProofs.Bridge2VoleMaskHVZK
import InkPoolProofs.Bridge3LwrMachineRefinement
import InkPoolProofs.Bridge4FrobOrder
import InkPoolProofs.Bridge4GabidulinDecoder
import InkPoolProofs.Bridge4GF2Instances
import InkPoolProofs.Bridge4PackedRefinement
