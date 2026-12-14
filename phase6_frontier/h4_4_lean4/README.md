# `InkPoolProofs` — Track `H4.4` / Phase 7 Lean 4 Formal Verification Suite

Machine-checked formalization of the core mathematical theorems **and 4 mathematical/machine-model implementation bridges** underlying the **InkPool / Aliquot** zero-trapdoor post-quantum cryptographic stack (Phases 4–7), implemented in **pure Lean `4.36.0` core** (`40` modules, `37,248` lines, `160/160` audited declarations: `158` theorems + `2` field-instance constructions [`76` core + `84` bridge], `0` Mathlib dependencies, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, `0` `opaque`/`@[extern]`/`@[implemented_by]`/`unsafe`).

---

## 1. Toolchain & Checkout-Portable Reproducible Build

- **Pinned Lean Toolchain:** [`leanprover/lean4:v4.36.0`](lean-toolchain) (`Lean 4.36.0`; portable `--verify-only` checks pinned semver `4.36.0`, canonical `LF` SHA-256 digests of all `40` `.lean` modules, lexical hygiene gates, and exact `#print axioms` output across all `160` audited declarations without binding to host OS target triples or wall-clock timings).
- **Linux / macOS (`bash` / `zsh`, from repository root):**
  ```bash
  export PATH="$HOME/.elan/bin:$PATH"
  (cd phase6_frontier/h4_4_lean4 && lake build)
  python3 phase6_frontier/h4_4_lean4/verify_lean4_suite.py --verify-only
  ```
- **Windows (`PowerShell`, from repository root):**
  ```powershell
  $env:PATH = "$env:USERPROFILE\.elan\bin;" + $env:PATH
  Push-Location phase6_frontier\h4_4_lean4; lake build; Pop-Location
  python -B phase6_frontier\h4_4_lean4\verify_lean4_suite.py --verify-only
  ```
  *(Pass `--cold-build` to run `lake clean && lake build` from scratch and regenerate [`results/phase6_h4_4_lean4_verification.json`](../../results/phase6_h4_4_lean4_verification.json); `verify_lean4_suite.py` verifies all `40` modules and `160` audited declarations.)*

---

## 2. Module & Theorem Map

### 2.1 [`InkPoolProofs/TheoremP5_5A1.lean`](InkPoolProofs/TheoremP5_5A1.lean) (+ [`SteinerCertData.lean`](InkPoolProofs/SteinerCertData.lean), [`SteinerKDefs.lean`](InkPoolProofs/SteinerKDefs.lean), [`SteinerFPDefs.lean`](InkPoolProofs/SteinerFPDefs.lean), [`SteinerV0A.lean`](InkPoolProofs/SteinerV0A.lean)–[`SteinerV0E.lean`](InkPoolProofs/SteinerV0E.lean), [`SteinerVerify0.lean`](InkPoolProofs/SteinerVerify0.lean)–[`SteinerVerify5.lean`](InkPoolProofs/SteinerVerify5.lean))
Formalizes the complete-binary-heap GGM Steiner-cover model (`32 B` CRHF leaf commitments, `32 B` `c_2`, `16 B` GGM seeds, `16 B` salt, `4 B` PoW counter, `W_grind ≤ 2^25`), the exact dyadic-interval DP certificate (verified via Kronecker `2^288` polynomial convolution + `z = 2/5` fixed-point `2^80` Chernoff envelopes), and `Lemma P5-5A.3`:

| Lean Theorem | Cryptographic Statement |
| :--- | :--- |
| `two_pow_pred_ge_self` / `two_pow_pred_gt_self` | **`Lemma P5-5A.3` (Exponential):** $\forall k \ge 2,\; k \le 2^{k-1}$ and $\forall k \ge 3,\; k < 2^{k-1}$ (strict global optimality of binary arity $k=2$). |
| `lemma_p5_5a3_integer_log2` | **`Lemma P5-5A.3` (Integer `log₂`):** $\forall k \ge 2,\; \lfloor\log_2 k\rfloor \le k - 1$ and $16\lfloor\log_2 k\rfloor \le 16(k - 1)$. |
| `lemma_p5_5a3_rational_cross_mul` | **`Lemma P5-5A.3` (Rational Cross-Multiplied):** $\forall k \ge 2,\; 2^a \le k^b \implies 16 a \le 16 b (k - 1)$ ($\rho(k) = 16(k-1)/\log_2 k \ge 16$). |
| `treeDP_eq_steinerSubsetCount` | Structural-induction proof that `treeDP t m c` equals the exact combinatorial count of `m`-punctured leaf subsets of `t` with GGM Steiner cover size `c`. |
| `kz20_and_grinding_imply_steinerThreshold` | Cancels $|\mathcal{C}|$ and $2^{w_{\text{grind}}}$ from $|\mathcal{C}|\cdot 2^{w_{\text{grind}}} \ge r_{\text{bad}}\cdot 2^{128}$ and $W_{\text{grind}} \le 2^{25}$ to yield $M_{L,\tau}(T_{\text{open}}) \ge r_{\text{bad}}\cdot 2^{103}$. |
| `kLimb_mul_conv` & `topOctave_4way_sound` | Proves exact Kronecker `2^288` polynomial convolution soundness and certifies all `30` recurrence levels (`certP_0..30`, `certU_0..29`, `certFP_0..30`, `certFU_0..29`) plus all `23` (`L ≤ 2^20`) + `33` (`L ≤ 2^30`) dyadic intervals via pure kernel `decide`. |
| `theorem_p5_5a1_universal_floor_L20` | **Universal Floor (`1 ≤ L ≤ 2^20`, `∀ τ ≥ 1`):** `w = 0 → ≥ 1,820 B` (`TCitH`) / `1,828 B` (`Merged`); `w ≥ 16 → ≥ 1,948 B` / `1,956 B`; `w ≥ 21 → ≥ 1,988 B` / `1,991 B`. |
| `theorem_p5_5a1_universal_floor_L30` | **Universal Floor (`1 ≤ L ≤ 2^30`, `∀ τ ≥ 1`):** `w = 0 → ≥ 1,786 B` / `1,796 B`; `w ≥ 16 → ≥ 1,881 B > 1,843 B (1.8 KiB) > 1,800 B` / `1,892 B`; `w ≥ 21 → ≥ 1,906 B` / `1,917 B`. |
| `corollary_p5_5a5_merged67_floor_L20` | **`Theorem P5-5A.5` (`67 B/rep` Merged-VOLEitH):** Inherits `≥ 1,828 / 1,956 / 1,991 B` on `1 ≤ L ≤ 2^20`. |

### 2.1b [`InkPoolProofs/RandomSubtreePruning.lean`](InkPoolProofs/RandomSubtreePruning.lean)
Formalizes the Random Subtree Pruning Universal Arbitrary-Partition Floor Theorem (`1/2 ≤ z = a/b < 1`, finite integer-weighted survival operator over `unionInternal = steinerCover + maskWeight - 1` internal vertices) and universal arbitrary-partition signature byte floors + unavoidable coloring loss on `17^8`:

| Lean Theorem | Cryptographic Statement |
| :--- | :--- |
| `unionInternal_eq_steinerCover_add`, `small_tau_count_le`, `pruning_inequality_universal`, `pruning_inequality_half` | Proves the finite integer-weighted pruning inequality `A_T * τ^τ * a^{T+τ-1} * b^{H τ} ≤ momentR a b H τ * b^{T+τ-1}` for all height-`≤ H` trees and arbitrary `τ`-partitions, plus the `z = 1/2` analytic form and AM-GM small-`τ` bound. |
| `arbitrary_partition_floor_L20_w21`, `arbitrary_partition_floor_L20_w16`, `arb_vs_uniform_L20_gap_80B` | **Universal Arbitrary-Partition Floor (`L ≤ 2^20`):** `≥ 2,062 B` (`w ≥ 21`, cutting the `154 B` gap to `2,142 B` down to `80 B`) and `≥ 2,027 B` (`w ≥ 16`). |
| `arbitrary_partition_floor_L24_w21`, `arbitrary_partition_floor_L24_w16` | **Universal Arbitrary-Partition Floor (`L ≤ 2^24`):** `≥ 1,976 B` (`w ≥ 21`) and `≥ 1,946 B` (`w ≥ 16`). |
| `perfectTree20_m8_T86_exact` & `unavoidable_coloring_loss_17_8` | Certifies `M_{2^20, 8}(86) = 2744470056250970054305056175292416` and proves strictly `> 4.2328` bits (`5291/1250`) unavoidable coloring loss on `17^8` across all 8-colorings. |

### 2.1c [`InkPoolProofs/UniformGridOptL20.lean`](InkPoolProofs/UniformGridOptL20.lean) & [`InkPoolProofs/UniformGridOptL24.lean`](InkPoolProofs/UniformGridOptL24.lean) (+ [`SteinerInterleaved.lean`](InkPoolProofs/SteinerInterleaved.lean), [`SteinerSymHelpers.lean`](InkPoolProofs/SteinerSymHelpers.lean), [`SteinerGrid13_14.lean`](InkPoolProofs/SteinerGrid13_14.lean), [`SteinerGrid7.lean`](InkPoolProofs/SteinerGrid7.lean)–[`SteinerGrid12.lean`](InkPoolProofs/SteinerGrid12.lean))
Formalizes unconstrained 1-round uniform-grid (`L = τ · 2^K`) interleaved GGM trees via pure-kernel branch-and-bound + symmetry-reduced `Z_5` DP (`L ≤ 2^20`, where `SteinerGrid13_14` documents `w = 21` handles `τ ≥ 14` and `w = 16` handles `τ ≥ 15`) and pruning + 5-case residual Kronecker DP (`L ≤ 2^24`, `0` `native_decide`):

| Lean Theorem | Cryptographic Statement |
| :--- | :--- |
| `repTreeDP_eq_repSubsetCount` & `interleavedCumCount_le_steinerCumCount` | Proves `repTreeDP` exact combinatorial subset counting and proves interleaved `K`-block cover counts are bounded above by ($\le$) unordered Steiner subset counts (explaining why interleaved signature sizes $\ge$ universal floor). |
| `uniform_grid_opt_L20_w21`, `uniform_grid_opt_L20_w16`, `uniform_grid_opt_L20_witness` | **Unconstrained Uniform-Grid Lower Bound (`L = τ · 2^K ≤ 2^20`):** Proves `sigBytesTCitH ≥ 2,142 B` (`w ≥ 21`) and `≥ 2,107 B` (`w ≥ 16`), achieved at `(τ = 7, K = 17, t_open = 100)`. |
| `uniform_grid_opt_L24_5pruning_checks`, `uniform_grid_opt_L24_5dp_checks`, `uniform_grid_opt_L24_w21`, `uniform_grid_opt_L24_w16`, `uniform_grid_opt_L24_witness` | **Uniform-Grid Lower Bound (`L = τ · 2^K ≤ 2^24`):** Combines 5 exact pruning checks + 5 exact Kronecker DP exclusions (`(6,19,98)`, `(6,20,98)`, `(6,21,98)`, `(7,18,94)`, `(7,19,94)`) with witness `(τ = 6, K = 21, t_open = 99)`, proving `≥ 2,056 B` (`w ≥ 21`) and `≥ 2,026 B` (`w ≥ 16`). |

### 2.2 [`InkPoolProofs/AliquotZeroDFR.lean`](InkPoolProofs/AliquotZeroDFR.lean) & [`InkPoolProofs/GrassmannU2LU1.lean`](InkPoolProofs/GrassmannU2LU1.lean)
Formalizes exact deterministic `DFR = 0` decryption for both LWR (`Aliquot-LWR-v5` & `Aliquot-v6-Dual-Cat1` `H2.4`) and Rank (`Aliquot-Rank-v5`, `Aliquot-Rank-v7-Bal-Lane4` + `Lemma 6.2`):

| Lean Theorem | Cryptographic Statement |
| :--- | :--- |
| `holder_l1_linf_bound` | Discrete $\ell_1$–$\ell_\infty$ Hölder inequality $|\langle x, e\rangle| \le B \cdot \|x\|_1$ over $\mathbb{Z}^n$. |
| `aliquot_lwr_worst_case_numeric` & `aliquot_lwr_total_error_bound` | Proves $|\Delta_{\text{tot}}| \le 2(s-1)(2\cdot 548) + 2q/p_v - 1 = 16{,}367 < 16{,}384 = 2q/16$ (`margin = 17 > 0`) for all $\|s\|_1, \|r\|_1 \le 548$. |
| `decodeNibble4q_exact_all_16` | Nearest-point decoding in $\mathbb{Z}_{4q}$ recovers all 16 nibble values $m \in \{0..15\}$ across every error $\Delta \in [-16367, +16367]$. |
| `aliquot_lwr_end_to_end_exact_dfr_zero` | **Full End-to-End Matrix-LWR `DFR = 0` Theorem:** $\mathrm{Decaps}(\mathrm{KeyGen}(A, S), \mathrm{Encaps}(\mathsf{pk}, R, M))_{i,j} = M_{i,j}$ for all `(n, nA, nB)`, all `A`, all `‖S_j‖_1, ‖R_i‖_1 ≤ 548`, and all nibbles `M`. |
| `aliquot_rank_v5_error_subspace_bound` | Proves $\dim_{\mathbb{F}_2}(F_A F_B + F_2) \le d_A d_B + d_2$ for all `R E_A + E_1 X + E_2` over any $\mathbb{F}_2$-bilinear algebra. |
| `gabidulin_unique_decoding_zero_dfr` | Unique deterministic MRD / Gabidulin decoding (`c_1 + e_1 = c_2 + e_2 → c_1 = c_2 ∧ e_1 = e_2`) whenever $r_{\text{err}} \le \lfloor (N - K)/2 \rfloor$. |
| `aliquot_rank_v5_all_profiles_verified` & `aliquot_rank_v7_bal_lane4_verified` | Certifies `Bal: 74 ≤ 74`, `CompactPK: 83 ≤ 83`, `StdE2: 80 ≤ 83`, `V6-Cat1: 74 ≤ 74`, and `Aliquot-Rank-v7-Bal-Lane4` (`m = 173, n = 44, k = 51, d_A = 9, d_B = 8, d_2 = 11, L_A = 8, L_B = 21, N = 168, K = 2, t = 83`, `2K + 3t = 253 < 255`), plus `N ≤ m`, `n < k`, and `L_A ≤ d_2`. |
| `opus_lemma_6_2_extension_degree_floor` | **`Lemma 6.2`:** Proves $m \ge 2(d_A d_B + d_2) + 1 \ge 149$, and under prime $m$ (`IsPrimeNat m`) with $N = 10 L_B$ or $K_{\text{gab}} \ge 2$, proves $m \ge 151$. |
| `u2lu1_fullRank`, `grassmann_u2lu1_tv_bound`, `grassmann_u2lu1_pr_e0`, `grassmann_u2lu1_pr_e0_excess` | **`U_2 L U_1` Grassmannian Bound (`GrassmannU2LU1`):** Proves unconditional full rank `d`, analytic TV bound `Δ(D_d, U_d) ≤ 1 - ∏_{i=0}^{d-1}(1 - 2^{i-(m-d)}) < 2^{2d-m}`, and exact `Pr[e_0 ∈ F] = (2^d - 1)/2^m + 2^{d - 2m} > (2^d - 1)/(2^m - 1)`. |
| `u2lu1_pr_e0_m4_d2`, `u2lu1_tv_m4_d2_analytic`, `u2lu1_m4_d2_exhaustive_decide` | Small instance `m = 4, d = 2`: `|Gr(2,4)| = 35`, kernel `decide` (`Trie256`) summary `(35, 262144, 53248, 499712)`, `Pr[1 ∈ F] = 13/64`, exact `TV = 61/2240 ≤ 5/8`. |
| `grassmann_m173_d9_tv_bound`, `d8`, `d11`, `joint`, `prose_3dec_reverse_bounds` | Production `m = 173` TV certificates: `< 2^{-155.0028}` (`d=9`), `< 2^{-157.0056}` (`d=8`), `< 2^{-151.0007}` (`d=11`), joint union bound `< 2^{-150.892}`, and boundary proofs explaining why Weierstrass strictly exceeds `2^{-155.003}`, `2^{-157.006}`, `2^{-151.001}`. |

### 2.3 [`InkPoolProofs/NybergAndTensor.lean`](InkPoolProofs/NybergAndTensor.lean)
Formalizes Axis 5C and Phase 6 `H3.4` (`InkPool-LRS-Tensor-128`) algebraic soundness:

| Lean Theorem | Cryptographic Statement |
| :--- | :--- |
| `nyberg_sbox_gadget_any_field` | **`Lemma P5C-3` (Arbitrary Field $F$):** $X Y + z - 1 = 0 \land X z = 0 \land Y z = 0 \iff (X = 0 \land Y = 0 \land z = 1) \lor (X \neq 0 \land Y = X^{-1} \land z = 0)$. |
| `nyberg_sbox_gadget_char2` & `nyberg_sbox_unique_witness_char2` | **`Lemma P5C-3` (Characteristic 2):** $X Y + z + 1 = 0 \land X z = 0 \land Y z = 0 \iff (X = 0 \land Y = 0 \land z = 1) \lor (X \neq 0 \land Y = X^{-1} \land z = 0)$, with $\exists!\,(Y, z)$ for every $X$. |
| `h34_onehot_orthogonality_soundness_char2` | **`H3.4` One-Hot Soundness (`char(F) = 2`):** $\sum_a e_a = 1 \land (\forall a < b,\; e_a e_b = 0) \land (\forall a,\; e_a^2 = e_a) \implies \exists!\, i,\; e_i = 1 \land (\forall j \neq i,\; e_j = 0)$. |
| `char2_odd_weight3_forgery_impossible` & `char2_without_orthogonality_weight3_trap` | Proves weight-3 `(1, 1, 1)` satisfies $\sum e_a = 1 \land e_a^2 = e_a$ in char 2 without orthogonality, and is **100% impossible** once $e_a e_b = 0$ ($a < b$) is enforced. |
| `h34_rank4_tensor_selector_unique` | Lifts one-hot soundness to the 4D tensor $(\mathrm{Fin}\, 32)^4$ ($R = 2^{20} = 1{,}048{,}576$ ring keys). |

### 2.4 Pillar 4 — Implementation Bridges (`84` Audited Declarations Across `Bridge1..Bridge4`: `83` Theorems + `1` Field Instance)

#### Bridge 1: [`InkPoolProofs/Bridge1PrefixGuard.lean`](InkPoolProofs/Bridge1PrefixGuard.lean) (`6` Audited Theorems)
Formalizes the concrete 4D radix-32 non-full-ring ($1 \le R \le 32^4 = 1{,}048{,}576$) lexicographic prefix-guard circuit implemented in [`axis5c_privacy_design.py`](../../phase5_horizon/analysis/axis5c_privacy_design.py) and [`axis5c_privacy.rs`](../../phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs):

| Lean Theorem | Cryptographic / Implementation Statement |
| :--- | :--- |
| `radix32_digits_bitmask_eq_rust` | Proves bit-exact equality between Rust's `(r >> 5*d) & 31` bitmask extraction and arithmetic radix-32 digits `digit0..digit3`. |
| `lex_prefix_4d_radix32_iff` | Exact 4-level radix-32 lexicographic equivalence for $i_0 + 32 i_1 + 32^2 i_2 + 32^3 i_3 < R$. |
| `h34_nonfull_ring_prefix_guard_iff` | Proves `PrefixGuardCircuitR e₀ e₁ e₂ e₃ R ↔ ringIndex32 i₀ i₁ i₂ i₃ < R` for every one-hot tuple and every $1 \le R \le 32^4$. |
| `h34_nonfull_ring_tensor_end_to_end_soundness`, `h34_nonfull_ring_completeness_and_oob_rejection`, & `h34_nonfull_ring_tensor_contraction_eq_pk` | Combines char-2 one-hot orthogonality with `PrefixGuardCircuitR`: proves unique in-range signer extraction (`< R`), honest completeness for all `idx < R`, total OOB rejection for all `R ≤ idx < 32^4`, and exact field-valued padded-ring 4D tensor contraction `tensorContract4D e₀ e₁ e₂ e₃ (paddedRingTensor ringPK) = ringPK idx`. |

#### Bridge 2: [`InkPoolProofs/Bridge2VoleMaskHVZK.lean`](InkPoolProofs/Bridge2VoleMaskHVZK.lean) (`9` Audited Theorems)
Formalizes `Lemma P5C-4` (single-lane 3-VOLE-mask Degree-4 QuickSilver mask bijection + Phase 6.1 two-lane $\mathbb{F}_{2^{128}} \times \mathbb{F}_{2^{128}}$ 6-mask batching extension across two independently weighted $\mathbb{F}_{2^{128}}$ lanes) matching [`axis5c_privacy_design.py`](../../phase5_horizon/analysis/axis5c_privacy_design.py) and [`axis5c_privacy.rs`](../../phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs):

| Lean Theorem | Cryptographic / Implementation Statement |
| :--- | :--- |
| `even_order_b3_deanonymization_leak` & `even_order_b3_poly_coeff3_leak` | Derives `tensorFiberSumB3` directly from the `X^3` coefficient of the 4D QuickSilver polynomial, proving unmasked `B₃` cancels $4 \cdot \Delta \cdot \mathrm{PK}_\pi = 0$ in characteristic 2 and collapses to a Verifier-computable fiber sum. |
| `deg4_qs_single_lane_verifier_completeness` | Verifies exact degree-4 QuickSilver polynomial identity `A₀_hat = A₀` for all characteristic-2 fields. |
| `deg4_qs_3vole_bijection_U` & `deg4_qs_3vole_bijection_V` | Proves both `(U*₁, U*₂, U*₃) ↦ (A₁, A₂, A₃)` (for all `Δ`) and `(V*₁, V*₂, V*₃) ↦ (A₁, A₂, A₃)` (for all `Δ ≠ 0`) are exact two-sided-invertible bijections. |
| `deg4_qs_perfect_hvzk_witness_hiding` | Explicit single-lane witness-hiding transcript bijection between any two compatible witness tuples `(B₀..B₃)` and `(B'₀..B'₃)`. |
| `deg4_qs_two_lane_6mask_hvzk_bijection`, `deg4_qs_two_lane_perfect_hvzk_witness_hiding`, & `h34_stage1_two_lane_union_bound_verified` | Lifts completeness (`U` & `V`), `U`/`V` bijections, and an explicit 6-mask witness-hiding transcript bijection `(F³ × F³) → (F³ × F³)` to two independently weighted $\mathbb{F}_{2^{128}}$ lanes ($F \times F$, shared $\Delta$, independent lane weights and masks) and certifies the Stage-1 arithmetic union-bound inequalities (`251.19 b` / `249.96 b ≥ 128 b`). |

#### Bridge 3: [`InkPoolProofs/Bridge3LwrMachineRefinement.lean`](InkPoolProofs/Bridge3LwrMachineRefinement.lean) (`11` Audited Theorems)
Formalizes concrete signed fixed-width `Int32`/`UInt32` and `Int64` machine-arithmetic refinement of [`aliquot_lwr_v5.rs`](../../phase5_horizon/prototype/inkpool_v5_rs/src/aliquot_lwr_v5.rs), [`aliquot_lwr_v6.rs`](../h4_4_noise_xx_rs/src/aliquot_lwr_v6.rs), and [`axis5b_kem_design.py`](../../phase5_horizon/analysis/axis5b_kem_design.py) (`s = 8` production parameters) into `AliquotZeroDFR.aliquot_lwr_end_to_end_exact_dfr_zero`:

| Lean Theorem | Cryptographic / Implementation Statement |
| :--- | :--- |
| `int32_toUInt32_and_mask_eq_emod`, `uint32_sub_and_mask_eq_emod`, `int64_and_mask_eq_emod`, & `int64_nonneg_shiftRight_eq_ediv` | Proves two's-complement `((x as u32) & (2^k - 1))`, wrapping `UInt32` subtraction, and concrete `Int64` bitwise `&&&` and `>>>` refine exact Euclidean `Int.emod` / `Int.ediv` for signed inputs. |
| `prefixDotI32_no_overflow_and_eq`, `axpy4_i32_block_no_overflow`, & `axpy4_i32_loop_no_overflow_and_eq` | Proves every left-folded sequential prefix sum, every 4-row block, and the full multi-block 4-way unrolled `axpy4_i32_row` loop stay strictly within signed `Int32` bounds with zero overflow (`max |acc| ≤ 71,826,908`). |
| `aliquot_lwr_production_i32_i64_bounds_numeric` | Certifies all production headroom & `DFR = 0` bounds (`71,826,908 < 2^{31}`, `143,649,980 < 2^{31}`, `16,367 < 16,384`) with `0` axioms. |
| `aliquot_lwr_rust_i32_u32_refines_zero_dfr` & `aliquot_lwr_i64_refines_zero_dfr` | **End-to-End Machine Refinement:** Concrete `Int32`/`UInt32` (with explicit `InI32Range` overflow-freedom & `v6` `axpy4` parity) and bitwise `Int64` `KeyGen`/`Encaps`/`Decaps` match `AliquotZeroDFR` entry-for-entry and recover every nibble `M ∈ {0..15}` with `DFR = 0`. |
| `aliquot_v6_cat1_tail_padding_zero_rust` | Proves that for any `(n_A, n_B)` geometry (`(4, 8)` LowPK, `(6, 6)` Balanced, `(8, 8)` P5), zero-padded message nibble positions (`M i j = 0` premise) decrypt via the concrete `Int32`/`UInt32` pipeline to exact `0` (`DFR = 0`). |

#### Bridge 4: [`InkPoolProofs/Bridge4FrobOrder.lean`](InkPoolProofs/Bridge4FrobOrder.lean), [`InkPoolProofs/Bridge4GabidulinDecoder.lean`](InkPoolProofs/Bridge4GabidulinDecoder.lean), [`InkPoolProofs/Bridge4GF2Instances.lean`](InkPoolProofs/Bridge4GF2Instances.lean), [`InkPoolProofs/Bridge4PackedLayer4A.lean`](InkPoolProofs/Bridge4PackedLayer4A.lean), [`InkPoolProofs/Bridge4PackedLayer4B.lean`](InkPoolProofs/Bridge4PackedLayer4B.lean), & [`InkPoolProofs/Bridge4PackedRefinement.lean`](InkPoolProofs/Bridge4PackedRefinement.lean) (`58` Audited Declarations: `57` Theorems + `1` Field Instance)
Formalizes the mathematical Kötter–Loidreau Gabidulin decoder, finite-window (`klTruncDecode`) truncation, concrete irreducible quotient-field `[IsCharTwoField]` instances (`GF(2^{151})` `[150, 2], t = 74`, `GF(2^{173})` `[168, 2], t = 83`, and `GF(2^{31})` `[30, 9], t = 10`), **plus the complete loop-level packed 4-word bit-sliced refinement** connecting [`gabidulin_bitsliced_ct.rs`](../h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs) `Lane4`/`BitSliceVec`/`GfWords` operations directly into `klTruncDecode` and concrete `DFR = 0` recovery:

| Lean Theorem | Cryptographic / Implementation Statement |
| :--- | :--- |
| `lane4_interleaved_slot_disjointness` & `lane4_all_production_profiles_disjoint` | Proves strict 256-slot non-overlap whenever `2*k_g + 3*t < 256`, certified for `[150, 2], t = 74` (`226 < 256`), `[168, 2], t = 83` (`253 < 256`), and `[30, 9], t = 10` (`48 < 256`). |
| `lane4Shl2_getBit_spec` | Proves bit-exact cross-word `+2` shift semantics of `lane4_shl2` across all `s ∈ Fin 256` on 4-word `UInt64` `Lane4` values. |
| `f2PolyMul_zero_pad`, `karatsuba_split_exact_f2`, & `karatsuba_split_general_exact_f2` | Proves zero-padding (`151→160`, `173→192`) and both even-split and odd-split (`M = 31`) characteristic-2 Karatsuba recombination equal schoolbook `𝔽₂[X]` multiplication across all levels. |
| `gf2_31_frobenius_order_verified`, `gf2_151_frobenius_order_verified`, `gf2_173_frobenius_order_verified` | Pure-kernel (`decide`, `0 native_decide`) Frobenius order `X^{2^m} ≡ X` and inverse-shift certificates for `GF(2^{31})/0x9`, `GF(2^{151})/0x9`, and `GF(2^{173})/0x125`. |
| `instIsCharTwoFieldGF2Mod`, `gfBasis_f2LinIndep`, `gfMod_frobPow_deg_eq_self`, `rabin_prime_deg_irreducible`, & `polyF{31,151,173}_irreducible` | Constructs canonical `𝔽₂[X]` + Euclidean division + constructive Bézout GCD + concrete quotient field `GF2Mod f`, proves Rabin's prime-degree irreducibility theorem, certifies irreducibility of all three production moduli (`GF2_31`, `GF2_151`, `GF2_173`) without `native_decide`, and proves `F2LinIndep` for the canonical basis `g_i = X^i`. |
| `linPoly_zero_of_indep_roots` & `gabidulinCode_isMRDCode` | Proves the Ore linearized-polynomial root-space bound via explicit downward factorization (`quotTau`) and **discharges `AliquotZeroDFR.IsMRDCode N K (GabidulinCode g K)` from first principles** (`0` custom axioms). |
| `kl_run_invariant`, `kl_win_key_equation_and_nonzero`, `klTruncRun_win_eq_klRun_win`, `frobNormalize_sound`, `oreQDivBacksub_exact` | Proves the 2-generator Kötter–Loidreau loop invariant, exact equivalence of the finite-window (`v_len = t+1, n_len = K+t`) tracked-`u` loop (`klTruncRun`) to `klRun` on field-valued vectors, key-equation uniqueness (`N_win = V_win ∘ M ∧ V_win ≠ 0`), `t`-pass Frobenius left-shift normalization (`V'[t] ≠ 0`), and exact Ore `q`-division back-substitution (`M̂ = M`). |
| `gabidulin_kl_decoder_mrd_bridge_zero_dfr`, `aliquot_v6_cat1_k1_in_150_2_subcode_bridge`, `gf2_{151,173,31}_gabidulin_*_concrete_mrd_bridge`, `klTruncDecodeExec_eq_klTruncDecode`, & `gf2_5_nonzero_error_live_decode_verified` | **Concrete Production-Field MRD Recovery & Live Execution Witness:** Discharges every abstract MRD hypothesis concretely over `GF2_151` (`N = 150, K = 2, t = 74` + `Aliquot-v6-Dual-Cat1` `K = 1 ↪ [150, 2]`), `GF2_173` (`[168, 2], t = 83`), and `GF2_31` (`[30, 9], t = 10`) for field-valued `klDecode` and `klTruncDecode`, proves `klTruncDecodeExec = klTruncDecode`, and kernel-executes (`decide`) nonzero-error decoding on `GF2_5` (`[5, 2], t = 1`). |
| `getSlot_bsXor`, `getSlot_bsMaskSelect`, `getSlot_bsSelectVec`, `getSlot_bsShl2` | **Layer 4A Bit-Plane Homomorphisms (`Lane4` / `BitSliceVec`):** Proves `getSlot` and `getSlotMod` commute with bit-sliced XOR, constant-time bitmask select, masked selection, and `lane4_shl2`. |
| `getSlotMod_bsMulMod`, `getSlotMod_bsSq`, `bsSq151Fast_eq_bsSq`, `gfWordsCtNz_iff`, `gfWordsCtSelect_eq` | **Layer 4B Bit-Sliced Arithmetic & Constant-Time `GfWords`:** Proves Karatsuba/schoolbook multiplication + reduction (`bsReduce`), Frobenius squaring (`bsSq`), fast `GF(2^{151})` squaring equivalence (`bsSq151Fast_eq_bsSq`), and constant-time nonzero/select word predicates refine `GF2Mod` field arithmetic across all 256 slots. |
| `lane4_strict_slot_disjointness`, `lane4_rust_tight_slot_bound`, `lane4_keepMask_boundary_255_sharp`, `lane4_keepMask_guard_255_sound` | **Layer 4C 256-Slot Disjointness & Tightened `keepMask` Guard:** Proves strict `2*K + 3*t < 255` disjointness (`maxVn ≤ 253` and `keepMask` never retains `u_off + i` so `dst.and(keepMask)` zeroes slot `u_off + i`), tight `2*K + 3*t < 256` Rust invariant for `actPrevMask` / `u_rem_mask`, and exhibits the exact `K = 3, t = 83` (`255`) boundary counterexample. |
| `packedInit_clean_and_refines`, `packedStep_clean_and_refines`, `packedRun_clean_and_refines`, `packedSelectWin_refines`, `packedFrobNormalize_refines`, `oreQDivBacksubPacked_eq`, `packedDecode_eq_klTruncDecode` | **Layer 4C Full Packed-State Decoder Simulation:** Proves initialization, masked Kötter–Loidreau loop step, full `K + 2*t`-step run, constant-time window selection, Frobenius normalization, and Ore `q`-division over packed `BitSliceVec` / `GfWords` registers refine `klTruncDecode` identically (`0` slot contamination). |
| `packedDecode{151,151Fast,173,31}_exact_zero_dfr`, `packedDecode151_cat1_k1_subcode_zero_dfr`, `packedDecode173_rank_v7_bal_lane4_zero_dfr`, `packedDecode_gf2_5_live_verified` | **End-to-End Packed-Decoder `DFR = 0` Bridges:** Discharges `DFR = 0` directly for the packed 4-word `decode_ct` model across `GF2_151` (`[150, 2], t = 74`, standard + `bsSq151Fast` + `Cat1 K = 1`), `GF2_173` (`[168, 2], t = 83` for `CompactPK` + `Aliquot-Rank-v7-Bal-Lane4`), `GF2_31` (`[30, 9], t = 10`), and live kernel execution on `GF2_5` (`[5, 2], t = 1`). |

---

## 3. Trusted Computing Base (TCB) & Explicit Scope Boundaries

To keep the formal claims strictly aligned with what the Lean 4 kernel verifies:

1. **Bridge 4 Remaining TCB Boundary (Rust MIR / LLVM Lowering):**
   - The full loop-level packed 4-word refinement connecting `Lane4`/`BitSliceVec`/`GfWords` operations (`bsXor`, `bsMaskSelect`, `bsSelectVec`, `bsShl2`, `bsMulMod`, `bsSq`, `bsSq151Fast`, `gfWordsCtNz`, `gfWordsCtSelect`), packed `V`/`N`/`u` loop updates, constant-time window selection, Frobenius normalization, and Ore `q`-division into `klTruncDecode` and concrete `DFR = 0` recovery (`GF(2^{151})`, `GF(2^{173})` including `Aliquot-Rank-v7-Bal-Lane4`, `GF(2^{31})`, and live `GF(2^5)`) IS formalized in `Bridge4PackedLayer4A/4B/Refinement`.
   - **Explicit Remaining TCB Boundary:** Translation of the Rust source [`gabidulin_bitsliced_ct.rs`](../h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs) (`GabidulinBitSlicedCt::decode_ct`) through `rustc` MIR/LLVM to the Lean `Lane4`/`BitSliceVec`/`GfWords` state machine (`packedDecode`), as well as physical constant-time execution in hardware, remains in the explicit TCB.
2. **Model Boundaries in Pillars 1–3 & Bridges 1–3:**
   - **Pillar 1 (`TheoremP5_5A1`):** Universal signature byte floors apply to the formalized complete-binary-heap fixed-length Steiner-cover cost model under `32 B` leaf commitments, `32 B` `c_2`, `16 B` GGM seeds, and bounded grinding `W_grind ≤ 2^{25}`.
   - **Bridges 1 & 2 (`H3.4` Prefix Guard & Two-Lane Masking):** Bridge 1 proves radix-32 prefix-guard equivalence and field-valued padded-tensor contraction; wire serialization, storage layout, and Four-Russians LUT scheduling remain in the Rust/Python TCB. Bridge 2 proves algebraic mask bijections over $\mathbb{F}_{2^{128}} \times \mathbb{F}_{2^{128}}$ (a product ring with zero divisors whose 256-bit joint annihilation exponent comes from two independently weighted $\mathbb{F}_{2^{128}}$ lanes) and integer union-bound inequalities given the ideal challenge model; XOF mask generation, Fiat–Shamir/QROM composition, and full-protocol anonymity reductions lie outside the Lean theorem statements.
   - **Bridge 3 (`LWR` Machine Refinement):** Covers the `s = 8, q = 2^{17}, p = 2^{14}, p_v = 2^8` production profile (`‖s‖_1, ‖r‖_1 ≤ 548`) and takes zero-padded tail nibbles (`M i j = 0`) as an explicit premise; matrix PRG expansion, $\ell_1$-bounded secret/ephemeral sampling, wire bit-packing, FO transform, and Rust compilation remain in the TCB (distinct `s = 4` or Toy parameterizations use separate parameters).
3. **Hypothesis Audit Note:**
   - All audited declarations have consistent, non-vacuous premises (e.g., `1 ≤ K ≤ N` in the decoder and `r_used ≤ 256` derived prior to `256 - r_used` subtraction), `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms (`0 Lean.ofReduceBool` / `Lean.trustCompiler`), and all `160` audited declarations depend exclusively on subsets of `{propext, Classical.choice, Quot.sound}`.
   - We do **not** claim literal "zero unused hypotheses" across all helper/bridge declarations: two lemmas carry benign unused hypotheses (`_hR_pos` in [`Bridge1PrefixGuard.lean`](InkPoolProofs/Bridge1PrefixGuard.lean) and `_hx` on `int64_nonneg_shiftRight_eq_ediv` in [`Bridge3LwrMachineRefinement.lean`](InkPoolProofs/Bridge3LwrMachineRefinement.lean)), neither of which makes any theorem vacuous.
