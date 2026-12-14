# Wave 1 Independent Adversarial Verification Report

**Verifier:** Independent Internal Verifier (parity adjudication)  
**Scope:** All 5 Wave 1 tracks (Track OP3/OP7/Conj. 4.5, Track 7A, Track 7E after Round-1 Revision, Track 7B, Track 7D) + repository clean-tree verification  
**Overall Wave 1 Gate:** **PASS (`5/5` tracks verified, `0` open P0/P1 defects, `0` existing tracked files modified)**

---

## 1. Executive Verdicts (`Adopt / Partial Adopt / Frame Dispute / Reject`)

| Track | Revision Stage | Verdict | Primary Grounds | Open P0/P1 | Remaining P2 Notes |
| :--- | :---: | :--- | :--- | :---: | :---: |
| **OP3 / OP7 / Conj. 4.5** (Track OP3/OP7/Conj.4.5) | Initial Wave 1 | **Adopt** (with minor P2 precision notes) | `check_concrete_bounds.py` passed (`0` errors, `35s`); live `v6-Dual-Cat1-Toy`, `F_2^16->F_2^24` Diff-Lin (`28` collisions), and `25/25` OP 3 witness-free ZK checks passed (`chi2=30.26, df=23`). | `0` | `3` |
| **Track 7A Blind OMUF** | Initial Wave 1 | **Adopt** (with `1` P2 asymptotic note) | `prep_cost_model.py` passed (`0` errors, `4m16s`); `7/7` active tamper tests and `8/8` `BlackBoxCFSimulator` checks passed; zero recurrence of `G1`–`G4` or public `W = X*rho` opening. | `0` | `1` |
| **Track 7E Cryptanalysis** | Initial Wave 1 -> Round-1 Revision | **Adopt** (after Round-1 fixes; `1` QRAM-model Partial Adopt note) | Round-1 P1/P2 findings fixed and re-verified (`independent_estimators.py`, `mixed_rsl_analysis.py`, `rain_cryptanalysis.py` all match `track_7e_estimates.json`). `QAE-QRAM` `133.56b` conservatively undercharges `D` sieve generation vs `134.62b` valid single-sieve QRAM-table (`>=130.56b` 1-of-8). | `0` | `3` |
| **Track 7D Signature DP & Layout** | Initial Wave 1 | **Adopt** | `layout_comparison_dp.py` (`42/42` brute-force + `5,775` `(2,2,2)` partitions) reproduced bit-for-bit (`276.59s`); `1,193` rows (`985` unmerged, `1,153` merged67, `40` `b=104` rejected) pass exact integer `(admitted << 25) >= (1 << (b + w_grind))`; `21/21` target recomputations + `26/26` `blind_2pc_proto` checks + `11/11` Phase 5 schedules match exact. | `0` | `2` |
| **Track 7B Lean 4 Bridge-4** | Initial Wave 1 | **Adopt** | Independent `verify_track7b.py` (`2m5s`) + standalone `lean` `#print axioms` (`v4.36.0`) confirmed `92` public (`+47` private = `139`) theorems with `0` Mathlib, `0` banned constructs (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`opaque`/`@[extern]`/`@[implemented_by]`), bit-exact `Lane4` layout, and verified Audit Item 6 diff/docstring audit. | `0` | `2` |

### Claim-Level Verification Verdicts
1. **Conjecture 4.5, OP 7 LRS, & OP 3 Signature ROM (Track OP3/OP7/Conj.4.5, Initial Wave 1):** **Adopt.** All three `Conjecture 4.5` obligations (`LWR` `log2|S_h| = 1763.47`, `tie < 2^-37.24`, `Pr[non-inj A] < 2^-8746.1`, `CT spare=(0,0)`; `Rank` `sum=6660b..8640b`, `d_min=149 > 2t=148`, `CT spare=(5,6)`, `samp(Q=1) <= 2^-139.19`), `OP 7` LRS tensor/Diff-Lin (`PK=53B, Sig=3890B/5162B`, quantum collision `80.15` iters / `2^104.97` gates at `MAXDEPTH=2^96`, `2^135.12` at `2^64`, `2^159.12` at `2^40`), and `OP 3` capped-cover ZK/EUF-CMA ROM bounds (`S2=128.00b`, `S1>=132.3844b`, total overhead `<= 2^-46.6` at `(2^80, 2^40)`) are verified.
2. **H3.1 Blind Issuance `ZeroGrind-CF-128` (Track 7A, Initial Wave 1):** **Adopt.** Correctly closes `G1`–`G4` flaws without leaking `W = X*rho` publicly (`10`-step Itoh-Tsujii chain `755,076` S-boxes -> `7,550,760` Frob + `181,770` Beaver = `7,732,530` triples; `1,066,181,504` `[b]_2` + `54,144` lock sVOLEs; `192.013 GB` Ferret+Silent-MASCOT / `226.962 GB` SoftSpokenOT `v=8` / `478.028 GB` IKNP / `153.30 MB` Ring-LPN non-charter; `1,024` rounds, `278,167,344 B` transcript, `3,348 B` signature, `0` post-release aborts).
3. **Cryptanalysis Kill-Gates (Track 7E, Round-1 Revision):**
   - `Leg-1 LWR-v5` (`HOLD`): **Partial Adopt (conservative model note).** `HOLD` verdict is fully verified (`150.67b` Albrecht Dual Hybrid C, `147.67b` 1-of-8; `139.39b` Plain Dual Q, `136.39b` 1-of-8 QRAM-free). On `QAE-QRAM`, `independent_estimators.py:349` computes `133.56b` (`130.56b` 1-of-8) at `beta=504, log2_nvec=184.13 > 0.2075*504=104.58`, undercharging QRAM table generation for `D = 2^184.13` vectors; enforcing `D <= N_sieve` or full table generation (`q_sieve_gen`) yields `134.62b` (`131.62b` 1-of-8) at `k_g=88, beta=508, log2_nvec=102.41 <= 105.41`. Thus `133.56b` is `1.06b` conservative and `HOLD` holds under all models.
   - `Rank-Bal` (`PARAMETER_BUMP_REQUIRED`) & `Rank-Bal-Lane4-Bump` (`m=173, n=44, k=51, d=(9,8,11), L=(8,21)`): **Adopt.** Verified independently (`N_gab=168, t_gab=83, 2*k_g+3*t_gab=253<256, dfr0=True`); all `Mixed-RSL` (`s2=1..4`, `BB21`, `FoldA`, `KeepV_s2`) stay `>=148.58b` quantum (`141.77b` `Q_WiedFull_bit`, `141.66b` `Q_Dense_w2.3715_bit`, `134.34b` `Q_WiedFull_field`).
   - `F_4-MinRank (25x25, r=3, 141)` (`PARAMETER_BUMP_REQUIRED_FOR_NIST_CAT1`): **Adopt.** Under NIST `MAXDEPTH` gate cost, hybrid kernel+SM Grover (`104.68b` at `2^40`, `80.68b` at `2^64`) falls `11.12b` below `AES-128` Cat-1 (`115.80b`, `91.80b`).
   - `Rain256DM` (`B_lane=2`, `3` active S-boxes = `2^-378 < 2^-256`), `Sign-RT` (`SaltM0..2` rank `128`, `DescT0..2` rank `64`), `RainJive256`/`1024` (`102.40b` CNS QRAM-free / `85.33b` BHT `2^85.33` QRAM): **Adopt.**
4. **Interleaved DP Grid & OP 5 Layout (Track 7D, Initial Wave 1):** **Adopt.** Exact integer threshold `(admitted << 25) >= (1 << (b + w_grind))` verified across all `1,193` rows; `interleaved` strictly dominates `contiguous_block` (`G(z)=2^(tau*K) z^(tau*K)`, `+176 B` to `+640 B` penalty) and matches `5,775`-partition `(2,2,2)` global max; `2,142 B` (`L<=2^20`), `2,094 B` / `2,110 B` (`L<=2^22`), `2,056 B` / `2,088 B` (`L<=2^24`), and Merged67 `2,116 B` (`6x19`, `-4 B` vs Unmerged `FloorBreaker`) are verified.
5. **Lean 4 Bridge-4 Packed Refinement (Track 7B, Initial Wave 1):** **Adopt.** Exact `(word = s >> 6, bit = s & 63)` and `(2*a, 2*b+1, u_off+j)` refinement from `Lane4Prod` / `BitSliceVec m` through `packedDecode` and `bsSq151Fast` to `klTruncDecode` and concrete `DFR = 0` (`GF2_151`, `GF2_173`, `GF2_31`, `GF2_5`), plus read-only Audit Item 6 Rust diff and 24-module docstring audit.

---

## 2. Independent Verification & Clean-Tree Hygiene Ledger

- **Clean-Tree & `__pycache__` Check:**
  - `git status --short -uall` exited `0` after all Wave 1 verification runs: **zero** tracked repository files modified (`0` entries outside `?? phase7_breakthrough/...`), **zero** touches to `phase6_frontier/` or the sibling expedition repository.
  - **Note on untracked build artifacts:** Compiling Track 7B produces untracked `.olean` files under `phase7_breakthrough/track_7b_lean_bridge4/.lake/build/lib/lean/`; zero `__pycache__` directories exist anywhere inside `phase7_breakthrough/` (all Python runs used `python -B`).
  - Pure `LF` (`0` `\r` bytes) verified across every file in all 5 track directories.

### Re-Run Ledger
1. **Track OP3/OP7/Conj.4.5 (Initial Wave 1):** Re-ran `python -B` on [check_concrete_bounds.py](track_op3_op7_proofs/check_concrete_bounds.py) -> exit `0` (`35s`, `[ALL CONCRETE BOUNDS & LIVE SIMULATOR CHECKS PASSED]`).
2. **Track 7A (Initial Wave 1):** Re-ran `python -B` on [prep_cost_model.py](track_7a_blind_omuf/prep_cost_model.py) -> exit `0` (`4m16s`, `[Sanity 1/4]`–`[Sanity 3/4]` `7/7` active tamper + `8/8` simulator checks passed; deterministic identical `15,630`-byte [track_7a_summary.json](track_7a_blind_omuf/track_7a_summary.json)).
3. **Track 7E (Initial Wave 1 -> Round-1 Revision):** Re-ran `python -B` on [independent_estimators.py](track_7e_cryptanalysis/independent_estimators.py) (`<16s`), [rain_cryptanalysis.py](track_7e_cryptanalysis/rain_cryptanalysis.py) (`2m26s`), and [mixed_rsl_analysis.py](track_7e_cryptanalysis/mixed_rsl_analysis.py) — all JSON sections match [track_7e_estimates.json](track_7e_cryptanalysis/track_7e_estimates.json) (`True`), plus direct `Mixed-RSL` spot check on `Rank-Bal-Lane4-Bump`.
4. **Track 7B (Initial Wave 1):** Ran `python -B` on [verify_track7b.py](track_7b_lean_bridge4/verify_track7b.py) (`Lean 4.36.0`, `2m5s`, exit `0`: `0-axiom=3, [propext,Quot.sound]=33, [propext,Classical.choice,Quot.sound]=46, [propext]=10`), plus independent `lean -R ... --stdin` `#print axioms` on `packedDecode_eq_klTruncDecode`, `packedDecode151Fast_eq_packedDecode`, `packedDecode151_exact_zero_dfr`, `packedDecode151Fast_exact_zero_dfr`, `packedDecode151_cat1_k1_subcode_zero_dfr`, `packedDecode173_exact_zero_dfr`, `packedDecode31_exact_zero_dfr`, `packedDecode_gf2_5_live_verified`, `karat10ZeroSpill_eq_schoolbook` (`14s`, exit `0`), full regex scan (`0` banned tokens in code), and source spot-checks against [gabidulin_bitsliced_ct.rs](../phase6_frontier/h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs) and `h4_4_lean4/` docstring line citations.
5. **Track 7D (Initial Wave 1):**
   - Independently re-ran [layout_comparison_dp.py](track_7d_sig_gap/layout_comparison_dp.py) (`276.59s`, redirected output to scratch): matched [track_7d_layout_results.json](track_7d_sig_gap/track_7d_layout_results.json) bit-for-bit across all sections (`42` brute-force checks, `8` target trees, `5,775`-partition `(2,2,2)`, `1,000`-sample `(2,2,2,2)`, `L<=2^20` gap decomposition).
   - Verified `(admitted << 25) >= (1 << (b + w_grind))` and exact failure at `min_t_open - 1` across **all `1,193` rows** (`117` uniform + `1,076` mixed -> `985` unmerged, `1,153` merged67, `40` `b=104` excl-0 rejections) in [track_7d_dp_results.json](track_7d_sig_gap/track_7d_dp_results.json).
   - Re-ran [expanded_dp_grid.py](track_7d_sig_gap/expanded_dp_grid.py) `run_self_tests()` (`9/9` brute-force vectors across Kronecker/`Aut(B)`/Numba RNS-NTT + `11/11` schedules in [phase5_axis5a_interleaved_optimum.json](../results/phase5_axis5a_interleaved_optimum.json) in `19.4s`), cross-backend parity `Aut/Kronecker == RNS-NTT` on `(8,17)` and `(7,17)`, `21` uniform/mixed targets (`(6,19..21)`, `(7,17..19)`, `(8,17)`, `(9,15)`, `(10,13)`, `(11,12)`, `(12,11)`, `(13,11)`, `(14,10)`, `(16,9)`, `[18,17^6]`, `[20,19^6]`, `[14^6,13^4]`, `[13^7,12^4]`, `[12^6,11^6]`, `[11^11,10^2]`, `[11,10^13]`), and `26` `blind_2pc_proto` checks (`338.7s` total, `0` mismatches; full `tau=15..16` exhaustive grid `1,076`-vector rerun omitted given `21`-target + `1,193`-row exact algebraic checks and Track 7D runtime `7,985.67s`).

---

## 3. Track-by-Track Findings, Round-1 Defect Resolution & P2 Notes

### 3.1 Track OP3/OP7/Conj4.5 (Initial Wave 1)
- **Verified Strengths:** Explicit `m`-coordinate fixed-histogram collision bound for `Conjecture 4.5` (`tie < 2^-37.24`, `signs=3288b` v5 / `2466b` v6), real-execution witness-free `OP 3` simulator (`25/25` real `verify` passes on both `TCitH` and `BTree` toy profiles with `chi2=30.26, df=23`), live `v6-Dual-Cat1-Toy` spare-bit checks, and live `F_2^16 -> F_2^24` Diff-Lin collision exploit matching exact quantum bounds.
- **P2 Notes (non-blocking):**
  1. [conjecture_4_5_proof.md](track_op3_op7_proofs/conjecture_4_5_proof.md#L43): States independent sign flips alone imply `<= 2^-411` per row without conditioning on distinct 56-bit sort keys (exact partition-excess tie bound still gives `< 2^-410.99`, and `2^-37.24 * n_bar_B` already proves injectivity).
  2. [op7_lrs_security.md](track_op3_op7_proofs/op7_lrs_security.md#L82): Uses shorthand `a1^(0), a1^(1)` for the `6` masks `(A_1, A_2, A_3)` across two lanes (`96 B`) written accurately at line `84`.
  3. [op7_lrs_security.md](track_op3_op7_proofs/op7_lrs_security.md#L86): Writes `5 q_H / 2^256` omitting the `+1` offline check term (`k+1` in Theorem `4.3`) at `q_H = 0`.

### 3.2 Track 7A Blind OMUF (Initial Wave 1)
- **Verified Strengths:** Cleanly closes withdrawn OMUF vulnerabilities `G1`–`G4` ([05_privacy.tex](../phase5_horizon/publication/sections/05_privacy.tex) §5.3) and avoids public `W = X*rho` leakage (SPDZ intermediate-wire simulation trap) via `Commit-First` preprocessing (`SPDZ-CoinCom`, `SPDZ-MacZero`) while keeping `0` post-release aborts in `ZeroGrind-CF-128` (`1,024` rounds, `278,167,344 B`, `3,348 B` sig).
- **P2 Note (non-blocking):** In [commit_first_design.md](track_7a_blind_omuf/commit_first_design.md#L41) (`Theorem 1`), adversary self-collisions on `SPDZ-CoinCom`/`SPDZ-MacZero` scale as `2*(Q_H + Q_S)^2 / 2^257` rather than `2 Q_S (Q_H + Q_S) / 2^256` (same asymptotic `O(Q_H^2 / 2^257)` order as the `H_mu` term already included).

### 3.3 Track 7E Security Estimation & Cryptanalysis (Round-1 Revision)
- **Round-1 P1/P2 Defects Identified & Verified Fixed:**
  1. **`[P1 Fixed]` Dual Hybrid QRAM cost (`independent_estimators.py:348-362`):** Initial `125.08b` omitted generation/QAE cost for `D = 2^187.13` vectors; Round-1 Revision added `q_sieve_qae` (`133.56b` at `k_g=44, beta=504`, `130.56b` 1-of-8) and `q_sieve_gen` (`144.16b` QRAM-free vs `139.39b` Plain Dual, `136.39b` 1-of-8), flipping Leg-1 LWR verdict from a spurious `125.08b` breach to **`HOLD`**.
  2. **`[P1 Fixed]` Quantum collision bound labeling (`rain_cryptanalysis.py:1489-1491`, `track_7e_report.md:24,164`):** Fixed mislabeling by cleanly separating `85.33b` BHT (`2^(m/3)` needing `2^85.33` QRAM) from `102.40b` CNS (`2^(2m/5)` QRAM-free with `2^51.2` memory) and `128.00b` parallel quantum without large QRAM.
  3. **`[P1/P2 Fixed]` `Lane4` SIMD ceiling on Rank bumps (`independent_estimators.py:797-842`):** Enforced `2*k_g + 3*t < 256` (`t <= 83, N <= 168`), introduced drop-in `Lane4` candidate `Rank-Bal-Lane4-Bump` (`m=173, n=44, k=51, d=(9,8,11), L=(8,21)`), and tagged `Lane4` vs `Lane8_required` across all 8 candidates.
  4. **`[P2 Fixed]` Exact `Rain128-SaltM` & `Rain128-DescT` domain tags (`rain_cryptanalysis.py:1185-1192`):** Reconstructed `r = 0..2` with `r.to_bytes(2, "little")` and `SHAKE256` for `DescT`, verifying `SaltM0..2` (`rank = 128`, `preserves_proper_subfield_F2d = []`) and `DescT0..2` (`ranks = [64, 64, 64]`).
- **Remaining P2 Notes (non-blocking):**
  1. [independent_estimators.py](track_7e_cryptanalysis/independent_estimators.py#L349-L351): `q_sieve_qae` scales `max(0, 0.5*log2_nvec - 0.2075*beta)` instead of full `D`-vector generation `max(0, log2_nvec - 0.2075*beta)`; since `0.5*184.13 = 92.07 < 104.58`, `133.56b` assumes querying `sqrt(D)` of `D = 2^184.13` vectors without paying to populate `2^184.13` entries from `2^104.58` sieve vectors. Requiring full table generation (`q_sieve_gen`) shifts valid QRAM-table QAE Dual Hybrid only slightly to `134.62b` (`k_g=88, beta=508, log2_nvec=102.41 <= 105.41`, `131.62b` 1-of-8). Thus `133.56b` is conservatively safe (`1.06b` lower) and does not affect `HOLD`.
  2. [mixed_rsl_analysis.py](track_7e_cryptanalysis/mixed_rsl_analysis.py#L71-L79): `sols_per_S = max(1.0, ...)` makes the `else:` weak-CT branch unreachable dead code inside `mixed_rsl_analysis.py`; properly implemented in `independent_estimators.py:818-827` (`ZeroE2_s2/s3`) and `ZeroE2_s3_WeakCT`.
  3. [track_7e_report.md](track_7e_cryptanalysis/track_7e_report.md#L78): Cites `gabidulin_bitsliced_ct.rs:444-454` instead of `483-492` (`new_canonical`).

### 3.4 Track 7D DP Grid & OP 5 Layout (Initial Wave 1)
- **Verified Strengths:** Zero-float arbitrary-precision `(admitted << 25) >= (1 << (b + w_grind))` check verified on all `1,193` grid entries; exact refutation of `(6, 20, 100)` (`W = 33,562,652.51`, `log2(W) = 25.000353`) and `b = 104` Merged67 (`0/40`); closed-form `G_{contig}(z) = 2^{tau K} z^{tau K}` theorem verified; `69*L` / `56*L` RAM audit and `u32` nonce exhaustion exponents verified directly against [axis5a_sign.rs](../phase5_horizon/prototype/inkpool_v5_rs/src/axis5a_sign.rs#L751-L798) and [btree_ggm.rs](../phase5_horizon/prototype/inkpool_v5_rs/src/btree_ggm.rs#L215-L282).
- **P2 Notes (non-blocking):**
  1. [expanded_dp_grid.py](track_7d_sig_gap/expanded_dp_grid.py#L6-L7): Module docstring states `72` / `117` Merged67 pairs, whereas actual computed counts (matching `track_7d_report.md:12` & JSON) are `70` / `115` (`b = 104` pairs fail `2^b - 1` capacity).
  2. [track_7d_report.md](track_7d_sig_gap/track_7d_report.md#L137-L141): States `9,893` admissible uniform pairs (`9,702` at `tau >= 30`), which actually enumerates `tau <= 1024` rather than all `tau <= 2^18` (`523,750` at `tau >= 30`); `omega` (`52 + 70*tau >= 2,152 > 2,142`) unconditionally covers all `tau >= 30` anyway, and all `191` non-`omega` finite pairs (`7 <= tau <= 29`) are exact.

### 3.5 Track 7B Lean 4 Bridge-4 Refinement (Initial Wave 1)
- **Verified Strengths:** Bridges `Lane4Prod` / `BitSliceVec m` -> `getSlot`/`getSlotMod` -> `bsPolyMulKaratsuba` / `karat10ZeroSpill` / `bsReduce` / `bsMulScalar` / `bsSq` / `bsSq151Fast` -> `packedRun` / `packedFrobNormalize` / `subModLoop` / `oreQDivBacksubPacked` -> `klTruncDecode` -> concrete `DFR = 0` (`GF2_151` `[150,2]` & `K=1`, `GF2_173` `[168,2]`, `GF2_31` `[30,9]`, `GF2_5` live `[5,2]`). Audit Item 6 diff (`v5` `29,338 B`/`778` lines vs `v6` `27,248 B`/`798` lines) and 24-module docstring line audit spot-checked accurately against repo files.
- **P2 Notes (non-blocking):**
  1. [Bridge4PackedRefinement.lean](track_7b_lean_bridge4/Bridge4PackedRefinement.lean#L41): Proves `lane4_strict_slot_disjointness` under `2 * K + 3 * t < 255` (keeping `uOff + i` strictly above `maxVn` before step `i`), 1 slot tighter than Rust's `max_vn_slot < u_off + i + 1` (`2 * K + 3 * t < 256`); all existing profiles (`226, 253, 48, 7, 224`) satisfy `< 255`, omitting only theoretical `2*K + 3*t = 255`.
  2. Residual external TCB remains Rust-to-Lean syntactic equivalence (`a160_buf` / in-place slice mutation / LLVM codegen) and microarchitectural constant-time barriers (`ct_barrier_u64` / `core::hint::black_box`), as explicitly documented in [bridge4_refinement_plan.md](track_7b_lean_bridge4/bridge4_refinement_plan.md#L24-L26).

---

## 4. Consolidated Kill-Gate Summary

| Component / Profile | Status | Verified Classical / Quantum Margin | Gate Action |
| :--- | :--- | :--- | :--- |
| **Leg-1 LWR-v5** (`n=944, q=2^17, p=2^14`) | **`HOLD`** | `>=147.67b` C (1-of-8), `>=136.39b` QRAM-free Q, `130.56b` (`131.62b` valid table) QAE-QRAM 1-of-8; `Conjecture 4.5` verified (`tie<2^-37.24`) | **Keep** (`GO`) |
| **Leg-2 `Rank-Bal`** (`m=151, t=74`) | **`NO-GO / BUMP`** | `0.71b` margin fails under field ops (`121.47b`), `w=2.3715` (`127.30b`), `ZeroE2_s3_WeakCT` (`125.09b`) | **Replace in Wave 2** with `Rank-Bal-Lane4-Bump` (`m=173, n=44, k=51, d=(9,8,11), L=(8,21)`, `Q >= 134.34b` field / `141.77b` bit, `32,470 B`, `Lane4` `t=83`) |
| **Leg-2 `Rank-CompactPK` & `Rank-StdE2`** | **`MARGINAL_HOLD`** | Holds `>=131.68b` / `>=130.04b` `Q_WiedFull_bit`, `<128b` in field ops (`124.24b`, `122.60b`) | **Recommended bump** (`CompactPK-Bump` `m=181` `Lane4` or `BumpF` `m=191/193` `Lane8`) |
| **`Mixed-RSL` (`Assump. 4.3`) & `U2LU1`** | **`HOLD_WITH_BUMPED_D`** | `>=147.10b` C / `>=129.11b` Q on `Rank-Bal`; `>=148.58b` Q on `Rank-Bal-Lane4-Bump`; `U2LU1` TVD `0.029 -> 0.015` | **Keep** (`GO` with bumped Rank) |
| **Witness `F_2-MQ` (`n=m=168`)** | **`FRAGILE_HOLD`** | `128.00b` Crossbred / `129.62b` Dinur21b `48n`; `90.64b` unbounded `FHK+17 w=2.3715`, `>=110.34b` at `MAXDEPTH<=2^64` vs AES-128 `91.80b` | **Flag** Crossbred/Dinur sensitivity & unbounded quantum `90.64b` |
| **Witness `F_16-MQ` (`n=m=52`)** | **`HOLD_CAT1`** | `>=134.27b` C; `124.83b` (`2^40`) & `100.83b` (`2^64`) > AES-128 (`115.80b`, `91.80b`) | **Keep** (`GO`) |
| **Witness `F_4-MinRank` (`25x25, r=3`)** | **`NO-GO FOR CAT-1`** | `133.22b` C, but **`80.68b` (`2^64`) / `104.68b` (`2^40`) — `-11.12b` below NIST AES-128 Cat-1** | **Bump** dimensions (e.g., `29x29` or `r=4`) if targeting Cat-1 quantum gate equivalence |
| **`Rain256DM` / `Sign-RT` / `RainJive`** | **`HOLD`** | `Rain256DM`: `3` active S-boxes (`2^-378`); `DescT`: `64/64`; `RJ256/1024`: `102.40b` CNS QRAM-free / `85.33b` BHT (`2^85.33` QRAM), rebound blocked (`0` free bits) | **Keep** (`GO`, explicitly document `85.33b` BHT vs `102.40b` QRAM-free CNS) |
| **H3.1 Blind OMUF (`ZeroGrind-CF-128`)** | **`GO (REDESIGNED)`** | Commit-First closes `G1`–`G4` + public `W` leak; `1,024` rounds (`-5`), `278.17 MB`, `3,348 B` sig, `0` post-release aborts; `192.013 GB` Ferret+Silent-MASCOT / `226.962 GB` SoftSpokenOT `v=8` | **GO for Wave 2 implementation** |
| **Signatures (`OP 5` & `DP`)** | **`GO`** | `2,142 B` (`L<=2^20`), `2,110 B` (`7x18`) / `2,094 B` (`7x19`) / `2,088 B` (`6x20`) (`L<=2^22`), `2,056 B` (`6x21`, `L<=2^24`), Merged67 `2,116 B` (`6x19`) | **GO for Wave 2 Rust/Python + Lean certs** |

---

## 5. Wave 2 Go / No-Go Recommendations & Execution Priorities

1. **GO — Adopt `Rank-Bal-Lane4-Bump` (`m=173, n=44, k=51, d=(9,8,11), L=(8,21)`) & Bump `F_4-MinRank` (Wave 2 Track):**
   - Replace fragile `Rank-Bal` (`0.71b` margin) immediately with `Rank-Bal-Lane4-Bump` (`DFR = 0`, `t = 83 <= 83`, compatible with existing 256-slot `Lane4` SIMD decoder without `Lane8` rewrite). Upgrade `Rank-CompactPK`/`Rank-StdE2` if field-ops quantum resistance `>= 128b` (`BumpF`) is mandated.
   - Bump `F_4-MinRank` witness parameters (`29x29` or `r=4`) if NIST Cat-1 `MAXDEPTH` parity against `AES-128` is claimed, and document `F_2-MQ` `128.00b` Crossbred / `90.64b` unbounded `FHK+17` sensitivity in `03_signatures.tex` & `SECURITY.md`.
2. **GO — Unify `gabidulin_bitsliced_ct.rs`, Fix Lean 4 Docstrings, & Integrate Track 7B (Wave 2 Lean + Rust Track):**
   - Execute the Wave 2 unification blueprint in [gabidulin_diff_and_docstrings.md](track_7b_lean_bridge4/gabidulin_diff_and_docstrings.md) (`v6`'s `#![no_std]` + zero-`div` + zero-spill Karatsuba + hoisted `a160_buf`/`a192_buf` + `bsSq` fast paths, combined with `v5`'s `ct_bit_to_mask_u64` barriers, doc comments, and `M=173` test coverage).
   - Apply the audited line-number fixes across `phase6_frontier/h4_4_lean4/`, integrate `Bridge4PackedLayer4A`, `Bridge4PackedLayer4B`, and `Bridge4PackedRefinement` into `InkPoolProofs/`, and verify with `lake build` + `verify_lean4_suite.py`.
3. **GO — Deploy Wave 2 Signature Profiles (`7x18` `2,110 B`, `6x20` `2,088 B`, `6x19` Merged67 `2,116 B`), Streaming `< 200 KiB` RAM, & Uniform `L <= 2^20` Lean Certificate:**
   - Add `WAVE2_7X18_2110`, `WAVE2_6X20_2088`, `WAVE2_7X19_2094`, and `WAVE2_6X21_2056` to [axis5a_sign.rs](../phase5_horizon/prototype/inkpool_v5_rs/src/axis5a_sign.rs), add a `salt16` re-seed guard around `checked_add(4)` in `grind_pow_v5_4x`, and adopt height-8 chunked subtree streaming (`69*L` / `56*L` -> `< 200 KiB` peak RAM).
   - Build the 4-layer pure-`decide` `L <= 2^20` optimality certificate (`TheoremP5_5A1` + row-13 `M` + `z=1/2` dyadic Chernoff `tau=10..12` + `Aut(B_3)` `tau=8` + cyclic Kronecker `tau=7,9`).
4. **GO — Implement `ZeroGrind-CF-128` (`Commit-First` H3.1 Protocol) & Update Publication Theorems:**
   - Implement the 2PC `SPDZ-CoinCom`/`SPDZ-MacZero` pre-release gate from [commit_first_design.md](track_7a_blind_omuf/commit_first_design.md) in `phase6_frontier/h3_1_blind_2pc/`, keeping `0` public `W = X*rho` openings (`153.30 MB` Ring-LPN non-charter or `192.013 GB` Ferret+Silent-MASCOT).
   - Integrate the completed proofs of `Conjecture 4.5`, `OP 7` LRS, and `OP 3` signature ROM into the publication drafts (`03_signatures.tex`, `04_kems.tex`, `05_privacy.tex`, `SECURITY.md`).
