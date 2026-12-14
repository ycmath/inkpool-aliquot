# Bridge-4 Packed 4-Word Bit-Sliced Decoder Refinement & Wave 2 Integration Plan

**Track:** 7B (`phase7_breakthrough/track_7b_lean_bridge4/`)  
**Lean Version:** Pure Lean `4.36.0` (`0` Mathlib, `0 sorry`, `0 admit`, `0 custom axiom`, `0 native_decide`, `0 opaque/@[extern]/@[implemented_by]/unsafe`)  
**Upstream Proof Dependency (Read-Only):** [`phase6_frontier/h4_4_lean4/`](../../phase6_frontier/h4_4_lean4/) (`Bridge4FrobOrder`, `Bridge4GabidulinDecoder`, `Bridge4GF2Instances`)

---

## 1. TCB Boundary Closure (Before vs. After Track 7B)

### 1.1 Prior Wave 0 Boundary (`phase6_frontier/h4_4_lean4/README.md:122-124`)
In Wave 0, `h4_4_lean4` proved:
- Algebraic Gabidulin decoding (`klTruncDecode`, `klTruncRun_refines_klRun`, `klTruncRun_win_eq_klRun_win`, `frobNormalize_sound`, `oreQDivBacksub_exact`) and concrete zero-DFR MRD theorems (`gf2_{151,173,31}_gabidulin_*_concrete_mrd_bridge`, `gf2_5_nonzero_error_live_decode_verified`).
- Standalone `Lane4` primitive properties (`lane4_shl2` shift lemma, 256-slot non-overlap, and `karatsuba_split_exact_f2` / `karatsuba_split_general_exact_f2` algebraic Karatsuba identities).

However, `README.md:122-124` explicitly recorded the **remaining Bridge-4 Packed-State TCB**: no formalized link connected the packed 4-word `UInt64` bit-sliced registers, interleaved 256-slot state layout (`V0, V1, N0, N1, u0, u1`), bitmask conditional updates, bit-sliced Karatsuba/Frobenius squaring/reduction, `t`-pass bit-sliced `win` Frobenius normalization, and minimal-`min_v` Ore back-substitution in `GabidulinBitSlicedCt::decode_ct` down to `klTruncDecode`.

### 1.2 What Track 7B Retires vs. Remaining Rust TCB
Track 7B closes the **algorithmic, bit-plane layout, packed-arithmetic, and loop-invariant TCB** inside pure Lean 4 (`92` public theorems and `47` private helper theorems across three modules):
1. **Bit-plane layout & lane masking:** Packed `Lane4Prod` registers (`UInt64 x UInt64 x UInt64 x UInt64`), `BitSliceVec m`, `lane4RangeMask`, `lane4VnMask`, `bsMaskSelect`, `bsSelectVec`, `bsShl2`, and exact slotwise projections `getSlot` / `getSlotMod`.
2. **Bit-sliced finite-field arithmetic:** Schoolbook (`bsPolyMulSchoolbook`) and Karatsuba (`bsPolyMulKaratsuba` with `karat10ZeroSpill`), padding (`bsPadMul`), sparse modular reduction (`bsReduce`, `bsMulMod`), broadcast/scalar multiply (`bsBroadcast`, `bsMulScalar`), bit-spread Frobenius squaring (`bsSq`) and dedicated `GF(2^151)` fast squaring (`bsSq151Fast`), plus multi-word GF scalars (`GfWords`).
3. **Packed loop refinement to `klTruncDecode`:** Strict non-overlapping slot ranges (`lane4_strict_slot_disjointness`), full-loop state refinement (`packedInit_clean_and_refines`, `packedStep_clean_and_refines`, `packedRun_clean_and_refines`), fused `GF(2^151)` fast-path equivalence (`packedRun151Fast_eq_packedRun`), minimal-`min_v` branch selection (`packedSelectWin_refines`), `t`-pass bit-sliced normalization (`packedFrobNormalize_refines`), division-free `subModLoop` normalization (`subModLoop_eq_mod`), minimal Ore back-substitution (`oreQDivBacksubPacked_eq`), end-to-end equivalence (`packedDecode_eq_klTruncDecode`), and concrete zero-DFR instantiation over `GF2_151`, `GF2_173`, `GF2_31`, and `GF2_5`.

**Remaining External TCB (Rust / Hardware Layer):**
- Syntactic equivalence between the pure Lean functions (`BitSliceVec m`, `packedStep`, `packedDecode`) and Rust source in `gabidulin_bitsliced_ct.rs` (including in-place slice mutation, workspace buffer hoisting such as `a160_buf`, and compiler lowering via `rustc`/LLVM/SIMD).
- Hardware/microarchitectural constant-time guarantees (`ct_barrier_u64` / `core::hint::black_box`, absence of data-dependent branch/cache timing). Future Charon/Aeneas MIR extraction targets this syntactic gap directly on top of Track 7B's semantics.

---

## 2. Three-Layer Architecture

### Layer 4A: `Bridge4PackedLayer4A.lean` (`31` public theorems, `6` private)
Formalizes raw 256-slot bit-sliced registers and proves projection homomorphisms into `F2Poly` and `GF2Mod`:
- **Core types & bit-plane operations:** `Lane4Prod`, `lane4Ext`, `lane4Zero`, `lane4Splat`, `lane4Xor`, `lane4And`, `lane4Or`, `lane4Not`, `lane4MaskSelect`, `lane4SelectVec`, `lane4Shl2`, `lane4RangeMask`, `lane4VnMask`.
- **Bit-sliced vectors:** `BitSliceVec m := Fin m -> Lane4Prod`, `bsZero`, `bsXor`, `bsAndMask`, `bsMaskSelect`, `bsSelectVec`, `bsShl2`.
- **Projections & homomorphisms:** `getSlot` and `getSlotMod`, with exact commutation lemmas (`getSlot_ext`, `getSlotMod_bsZero`, `getSlotMod_bsXor`, `getSlotMod_bsAndMask`, `getSlotMod_bsMaskSelect`, `getSlotMod_bsSelectVec`, `getSlotMod_bsShl2`).

### Layer 4B: `Bridge4PackedLayer4B.lean` (`36` public theorems, `24` private)
Formalizes bit-sliced polynomial arithmetic, sparse reductions, Frobenius squaring, and multi-word GF scalar operations:
- **Multiplication:** `bsPolyMulSchoolbook`, `bsPolyMulKaratsuba` (including `karat10ZeroSpill` zero-spill handling for degree splits), `bsPadMul`, `bsReduce`, `bsMulMod`.
- **Scalar & Frobenius ops:** `bsBroadcast`, `bsMulScalar`, `bsSpread`, `bsSq`, sparse trinomial/pentanomial maps (`r0x9`, `r173`, `r5`), `bsSq151Fast`, and slot packing `bsPackSlot`.
- **Multi-word scalar representation:** `GfWords`, `GfWordsCanonical`, `gfWordsToMod`, `gfWordsCtNz`, `gfWordsCtEq`, `gfWordsCtSelect`, `gfWordsAndMask`, with exact equivalence theorems tying multi-word `UInt64` masked operations to `GF2Mod` arithmetic and `getSlotMod`.

### Layer 4C: `Bridge4PackedRefinement.lean` (`25` public theorems, `17` private)
Proves end-to-end refinement from the packed 4-word decoder state to `klTruncDecode` and concrete MRD bounds:
- **Slot disjointness & masking:**
  - `lane4_strict_slot_disjointness`, `lane4_all_profiles_strict_bound`, `lane4GetBit_activeMask`.
- **Loop refinement & fast-path equivalence:**
  - `stateRefinesUpTo_eq_of_eq`, `packedInit_clean_and_refines`, `packedStep_clean_and_refines`, `klTruncStep_congr_refinesUpTo`, `packedRun_clean_and_refines`.
  - `packedStep151Fast_eq_packedStep`, `packedRun151Fast_eq_packedRun`, `packedDecode151Fast_eq_packedDecode`.
- **Post-loop decoding:**
  - Branch selection & top-degree vanishing: `packedSelectWin_refines`, `linComp_vanishes_top`.
  - `t`-pass bit-sliced Frobenius normalization: `packedFrobNormStep151Fast_eq`, `packedFrobNormalize151Fast_eq`, `packedFrobNormalize_refines`.
  - Division-free exponent indexing & minimal Ore back-substitution: `subModLoop_eq_mod`, `oreQDivBacksubPacked_eq`.
- **Top-level soundness & zero-DFR instantiation:**
  - `packedDecode_eq_klTruncDecode`
  - `packedDecode151_exact_zero_dfr` (`GF2_151`, `[150, 2]`, `t = 74`)
  - `packedDecode151Fast_exact_zero_dfr` (fused `bsSq151Fast` path on `GF2_151`, `[150, 2]`, `t = 74`)
  - `packedDecode151_cat1_k1_subcode_zero_dfr` (`GF2_151`, `k_g = 1` Category-1 subcode)
  - `packedDecode173_exact_zero_dfr` (`GF2_173`, `[168, 2]`, `t = 83`)
  - `packedDecode31_exact_zero_dfr` (`GF2_31`, `[30, 9]`, `t = 10`)
  - `packedDecode_gf2_5_live_verified` (`GF2_5` live witness via `klTruncDecodeExec_eq_klTruncDecode` and `gf2_5_nonzero_error_live_decode_verified`)

---

## 3. Correspondence to `gabidulin_bitsliced_ct.rs` (Unified `v5` + `v6` Design)

Per the line-by-line diff in [gabidulin_diff_and_docstrings.md](gabidulin_diff_and_docstrings.md), `phase5_horizon` (`v5`, 29,338 B / 778 lines) and `phase6_frontier` (`v6`, 27,248 B / 798 lines) diverged along documentation, `ct_bit_to_mask_u64` barrier helper, and full 3-profile `M=173` test coverage (`v5`) vs. `#![no_std]` zero-`div` hardening, zero-spill/1-of-3-scratch Karatsuba, hoisted `a160_buf`, `O(1)` masks, `(M=151, RED=0x9)` fast paths, bit-sliced `win` normalization, and minimal unpacking (`v6`). Track 7B models the unified target design combining both:

| `GabidulinBitSlicedCt::decode_ct` Phase | Unified Rust Operation | Track 7B Formal Counterpart |
| :--- | :--- | :--- |
| Packed 4-word layout | 256 interleaved slots across `[Lane4; M]`, `vn_final_mask`, `lane4_vn_mask` / `lane4_range_mask` | `Lane4Prod`, `BitSliceVec m`, `lane4RangeMask`, `lane4VnMask`, `lane4_strict_slot_disjointness` |
| Bit-sliced Frobenius squaring | Spread bit-planes + sparse trinomial/pentanomial reduction (`bsSq`, dedicated `GF(2^151)` fast path) | `bsSpread`, `bsSq`, `r0x9`, `r173`, `r5`, `bsSq151Fast` |
| Bit-sliced scalar / poly mul | Karatsuba split with top-slice zero-spill guard (`karat10ZeroSpill`) + broadcast scalar mul | `bsPolyMulKaratsuba`, `karat10ZeroSpill`, `bsMulMod`, `bsBroadcast`, `bsMulScalar` |
| Main KL loop (`0..2t` steps) | Constant-time masked vector selection & updates for `(V0, V1, N0, N1, u0, u1)` | `bsMaskSelect`, `bsSelectVec`, `bsShl2`, `packedStep_clean_and_refines`, `packedRun_clean_and_refines`, `packedRun151Fast_eq_packedRun` |
| Candidate selection (`min_v`) | Compare `l_v` vs `l_n`, branchless select `(win, deg_win, inv_count)` | `packedSelectWin_refines`, `linComp_vanishes_top` |
| `t`-pass bit-sliced `win` norm | `t` iterations of bit-sliced squaring masked by `active_mask` on `win` slots (`L641-650`) | `packedFrobNormalize_refines`, `packedFrobNormalize151Fast_eq`, `lane4GetBit_activeMask` |
| Unpack & division-free `inv_frob_shift` | Extract `t..n_len` / `min_v = t.saturating_sub(k_g - 1)` words (`L652-660`), `while t_mod_m >= M` (`L663-667`) | `subModLoop_eq_mod` + minimal `min_v` unpacking in `Bridge4PackedRefinement` |
| Reverse Ore back-substitution | `k_g`-bounded Ore back-substitution (`L669-682`, safe when `k_g == 1`) | `oreQDivBacksubPacked_eq`, `packedDecode151_cat1_k1_subcode_zero_dfr` |

---

## 4. Wave 2 Integration Roadmap

1. **Unify `gabidulin_bitsliced_ct.rs` (Audit Item 6, Subitem 3):**
   - Apply Section `1.3` of [gabidulin_diff_and_docstrings.md](gabidulin_diff_and_docstrings.md) so `phase6_frontier/h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs` (and `phase5_horizon` twin) share one canonical `#![no_std]` + `alloc` implementation: `v6`'s zero-`div` `while t_mod_m >= M`, zero-spill `karat10_arr`, 1/3-scratch `def_karat_fixed!`, `O(1)` `lane4_range_mask`/`lane4_vn_mask`, `(M=151, RED=0x9)` fast paths, hoisted `a160_buf` (symmetrically hoisting `a192_buf`), bit-sliced `win` normalization, and minimal unpacking, combined with `v5`'s architecture/per-function doc comments, uniform `ct_bit_to_mask_u64` barrier usage, full 3-profile (`M=31, 151, 173`) + `exact_f2_rank` tests, and `k_g == 1` support.
2. **Update Stale Docstrings Across `phase6_frontier/h4_4_lean4/` (Audit Item 6, Subitem 4):**
   - Apply the exact replacement tables in Section `2.2` of [gabidulin_diff_and_docstrings.md](gabidulin_diff_and_docstrings.md) across all 24 `.lean` modules (in particular `axis5c_privacy.rs`, `axis5c_privacy_design.py`, `aliquot_lwr_v5.rs`/`v6.rs`, `aliquot_rank_v5.rs`, and `gabidulin_bitsliced_ct.rs` line-number references) and update `verify_lean4_suite.py` companion references.
3. **Integrate Track 7B Modules into `phase6_frontier/h4_4_lean4/`:**
   - Copy `Bridge4PackedLayer4A.lean`, `Bridge4PackedLayer4B.lean`, and `Bridge4PackedRefinement.lean` into `phase6_frontier/h4_4_lean4/InkPoolProofs/`.
   - Update imports to `InkPoolProofs.Bridge4PackedLayer4A` / `InkPoolProofs.Bridge4PackedLayer4B`, align or wrap the existing `Track7B.Bridge4Packed` namespace under `InkPoolProofs` (matching the Wave 0 module convention) if imported into the shared package root, and register them in the Lake project configuration.
   - Update `phase6_frontier/h4_4_lean4/README.md` Section Bridge 4 (and L122–124 TCB note) to document closure of the packed-state bit-sliced refinement and update total verified theorem counts.
4. **Verify Full Wave 2 Build & Audit Gates:**
   - Run `lake build` in `phase6_frontier/h4_4_lean4/` on Lean `v4.36.0`.
   - Extend `verify_lean4_suite.py` to scan `Bridge4PackedLayer4A`, `Bridge4PackedLayer4B`, and `Bridge4PackedRefinement` for banned constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `@[extern]`, `@[implemented_by]`, `opaque`), pure LF line endings, and full `#print axioms` verification.

---

## 5. Standalone Track 7B Verification Gate

Standalone verification inside `phase7_breakthrough/track_7b_lean_bridge4/` is automated by [`verify_track7b.py`](verify_track7b.py) (run with `python -B verify_track7b.py` so no `__pycache__` directory is generated):
- Confirms pure LF (`0` `\r` bytes) across all `.lean`, `.md`, and `.py` deliverables.
- Scans all `.lean` files for banned declarations/tokens (`sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `@[extern]`, `@[implemented_by]`, `opaque`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
- Compiles all three modules sequentially with `lean -R . -o .lake/build/lib/lean/<Module>.olean` using read-only `LEAN_PATH` pointing to `phase6_frontier/h4_4_lean4/.lake/build/lib/lean`.
- Runs `#print axioms` on every public theorem across `Bridge4PackedLayer4A`, `Bridge4PackedLayer4B`, and `Bridge4PackedRefinement`, asserting every axiom lies strictly within `{propext, Classical.choice, Quot.sound}`.
- Verifies `git status` shows 0 modifications to existing tracked files and 0 files touched in `phase6_frontier/` or outside `phase7_breakthrough/`.
