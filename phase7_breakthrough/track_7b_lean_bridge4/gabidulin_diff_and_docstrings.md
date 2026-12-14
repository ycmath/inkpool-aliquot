# Audit Report: `gabidulin_bitsliced_ct.rs` Diff Analysis & 24-Module Lean 4 Docstring Audit

This report fulfills **Task 1 (Audit Item 6, Subitems 3 & 4, Read-Only Audit)** for Wave 1 Track 7B:
1. Exact line-by-line diff analysis comparing `phase5_horizon/prototype/inkpool_v5_rs/src/gabidulin_bitsliced_ct.rs` (`29,338` B, `778` lines, LF) against `phase6_frontier/h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs` (`27,248` B, `798` lines, LF), together with the unified Wave 2 design.
2. Complete docstring and line-number audit across all **24** `.lean` files in `phase6_frontier/h4_4_lean4/` (zero edits applied in Wave 1), with exact verified replacements for Wave 2.

---

## Part 1 (Audit Item 6, Subitem 3): Exact Line-by-Line Diff of `gabidulin_bitsliced_ct.rs` & Unified Wave 2 Design

### 1.1 File Summary & Architectural Divergence

| Property | `v5` (`inkpool_v5_rs/src/gabidulin_bitsliced_ct.rs`) | `v6` (`h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs`) |
| :--- | :--- | :--- |
| Size / Lines / Eol | `29,338` B / `778` lines / `LF` | `27,248` B / `798` lines / `LF` |
| Crate environment | `std` (`std::array::from_fn`, `vec!`, `Vec`) | `#![no_std]` + `alloc` (`alloc::vec`, `core::array::from_fn`) |
| Hardware `div` hygiene | Uses `(M - (t % M)) % M` in `decode_ct` | Eliminates `%` via `while t_mod_m >= M { t_mod_m -= M; }` |
| `karat10_arr` / `def_karat_fixed!` | Separate `z0`, `z2`, `z1` scratch (`3 * zlen`) | Zero-spill `karat10_arr` (`<= 9` live `Lane4`); in-place `z0`/`z2` in `out` (`1/3` scratch) |
| `lane4_range_mask` / `lane4_vn_mask` | `O(hi - lo)` / `O(v_cnt + n_cnt)` scalar bit loops | `O(1)` 4-word bitwise range masks + `0x5555...`/`0xAAAA...` interleave |
| `(M=151, RED=0x9)` specialization | Generic Karatsuba + generic `bs_reduce_const` / `bs_sq_const` | Dedicated `M==151 && RED==0x9` fast paths + reused `a160_buf` |
| Normalization in `decode_ct` | Unpacks full `v_poly` & `n_poly`, normalizes scalar `sq_ct` | Masks `win` (`vn_final_mask`), normalizes bit-sliced on `win`, unpacks `min_v..v_len` & `t..n_len` |
| Unit test coverage | `M=31 (30,9)`, `M=151 (150,2)`, AND `M=173 (168,2)` | `M=31 (30,9)` and `M=151 (150,2)` only (`M=173` dropped) |

### 1.2 Complete Hunk-by-Hunk Diff Analysis

#### Hunk 1 — Crate Header, `no_std` Imports, & Helper Docstrings
- **`v5` L1–19 (`1–16` docblock) vs `v6` L1–6:**
  - `v6` replaces the 16-line `//! Architecture Breakthrough` header (which documented the `v[a] = 2*a`, `n[b] = 2*b+1`, `u[j] = u_off + j` slot layout and `226 <= 256` / `253 <= 256` bounds) with a 2-line `#![no_std]` + `alloc` header and adds explicit `use alloc::vec;`, `use alloc::vec::Vec;`, `use core::array::from_fn;`.
  - **Impact on Lean docstrings:** `Bridge4GabidulinDecoder.lean:48` explicitly cites `gabidulin_bitsliced_ct.rs:7-13` (which exists only in `v5`, not `v6`).
- **`v5` L24, L35–36 vs `v6` L14, L24:**
  - `v6` strips doc comments from `lane4_shl2` (`v5` L26–33 -> `v6` L15–22) and `lane4_select_vec` (`v5` L38–40 -> `v6` L25–27). Code is identical.

#### Hunk 2 — `karat10_arr` Zero-Spill Schedule
- **`v5` L99–125 vs `v6` L86–138:**
  - `v5` computes `z0`, `z2`, and `z1` before writing `out[0..19]`, keeping all `27` `Lane4` words (`864` B) live simultaneously and spilling YMM registers on x86-64.
  - `v6` (`// Zero-spill schedule: keeps at most 9 Lane4 temporaries live simultaneously!`) immediately folds `z0` into `out[0..14]`, drops `z0`, computes `z2` and folds it into `out[5..19]`, drops `z2`, then computes `z1` and XORs `z1[i]` into `out[5 + i]`:
    - `k in 0..5`: `out[k] = z0[k]`.
    - `k = 5 + i` (`i in 0..4`): `(z0[5+i] ^ z0[i]) ^ z2[i] ^ z1[i]`, matching `v5` L118 (`z0[5+i].xor(z1[i]).xor(z2[i].xor(z0[i]))`).
    - `k = 9`: `z0[4] ^ z2[4] ^ z1[4]`, matching `v5` L120 (`z1[4].xor(z2[4]).xor(z0[4])`).
    - `k = 5 + i` (`i in 5..9`): `z0[i] ^ (z2[i] ^ z2[i-5]) ^ z1[i]`, matching `v5` L122 (`z2[i-5].xor(z1[i]).xor(z2[i].xor(z0[i]))`).
    - `k in 14..19`: `z2[k - 10]`, matching `v5` L124 (`z2[4..9]`).
  - **Verdict:** Bit-for-bit algebraically identical over `F_2` with strictly lower register pressure.

#### Hunk 3 — `def_karat_fixed!` In-Place `out` Recombination & `no_std` `from_fn`
- **`v5` L173–207 vs `v6` L186–224:**
  - `v5` carves `z0`, `z2`, `z1` (`3 * zlen` where `zlen = 2*h - 1`) plus `asum` (`h`) from `scratch`, writes to `z0`/`z2` scratch slices, uses `std::array::from_fn`, and copies `z0`/`z2` into `out[0..4h-1]`.
  - `v6` carves only `z1` (`zlen`) and `asum` (`h`) from `scratch` (`1/3` scratch footprint), writes `z0` directly into `out[0..2h-1]` (`&mut out_lo[..zlen]`) and `z2` directly into `out[2h..4h-1]` (note `out[2h-1]` is disjoint from both slices), uses `core::array::from_fn`, and recombines in-place:
    - `out[2h - 1] = z1[h - 1] ^ out[3h - 1] ^ out[h - 1]` (`= z1[h-1] ^ z2[h-1] ^ z0[h-1]`).
    - For `i in 0..(h - 1)`, with `mid = out[h + i] ^ out[2h + i] = z0[h + i] ^ z2[i]`:
      - `out[h + i] = mid ^ z1[i] ^ z0[i]` (matches `v5` L198).
      - `out[2h + i] = mid ^ z1[h + i] ^ z2[h + i]` (matches `v5` L202 for `i' = h + i`).
    - `out[0..h]` keeps `z0[0..h]` and `out[3h-1..4h-1]` keeps `z2[h-1..2h-1]`.
  - **Verdict:** Bit-for-bit algebraically identical and strictly superior for L1 cache & `#![no_std]`.

#### Hunk 4 — `lane4_range_mask` & `lane4_vn_mask` Constant-Time `O(1)` Construction
- **`v5` L219–242 vs `v6` L236–265:**
  - `v5` runs `for idx in lo..hi` and `for a in 0..v_cnt` / `for b in 0..n_cnt`.
  - `v6` computes each 64-bit word `idx in 0..4` (`base = idx << 6`) directly via `start = lo.saturating_sub(base).min(64)`, `end = hi.saturating_sub(base).min(64)`, `len = end.saturating_sub(start)`, guarding `len == 0 -> 0` and `len == 64 -> u64::MAX` (preventing shift-by-64 overflow/UB) and `((1u64 << len) - 1) << start` when `1 <= len <= 63`.
  - `v6` builds `lane4_vn_mask(v_cnt, n_cnt)` from `ev = lane4_range_mask(0, 2 * v_cnt)` masked by `0x5555_5555_5555_5555` (even bits) OR `od = lane4_range_mask(0, 2 * n_cnt)` masked by `0xAAAA_AAAA_AAAA_AAAA` (odd bits).
  - **Boundary note:** For all valid counts `v_cnt <= 128, n_cnt <= 128` (`2*v_cnt, 2*n_cnt <= 256`), `v5` and `v6` are bit-for-bit identical; moreover `v6` will not panic on out-of-bounds indices if called defensively, whereas `v5` would panic at `w[idx >> 6]`.

#### Hunk 5 — `bs_poly_mul_karatsuba_xor` Docstring Stripped
- **`v5` L244–323 vs `v6` L267–341:** Function body is identical; `v6` strips the 4-line docblock and 1 inline comment (shifting start line from `249` in `v5` to `268` in `v6`).

#### Hunk 6 — `bs_reduce_const` Fast Path for `(M = 151, RED = 0x9)`
- **`v5` L325–344 vs `v6` L344–373:**
  - `v6` adds an unrolled trinomial fast path when `M == 151 && RED == 0x9`:
    ```rust
    let mut deg = 300usize;
    while deg >= 151 {
        let hi = prod[deg];
        let s = deg - 151;
        prod[s] = prod[s].xor(hi);
        prod[s + 3] = prod[s + 3].xor(hi);
        deg -= 1;
    }
    ```
  - Matches generic `bs_reduce_const::<151, 0x9>` bit-for-bit (`2 * 151 - 2 = 300`, `0x9 = 2^0 + 2^3` so taps are `0` and `3`).

#### Hunk 7 — `bs_mul_scalar_const` Hoisted `a160_buf` & Mask Barrier Note
- **`v5` L347–386 vs `v6` L376–415:**
  - `v6` passes `a160_buf: &mut [Lane4; 160]` from `decode_ct` (`v6` L558) to avoid zeroing `[Lane4::ZERO; 160]` on every call (`2 * r_used = 452` calls for `N=150, K=2`).
  - **Precondition invariant:** Caller must initialize `a160_buf[151..160]` to `Lane4::ZERO` and never mutate `[151..160]`.
  - **Note on `M == 173`:** `v6` L396 still stack-allocates `let mut a192 = [Lane4::ZERO; 192];` inside the `M == 173` branch instead of hoisting it symmetrically.
  - **Constant-time barrier note:** `v6` L388 & L400 compute `0u64.wrapping_sub((scalar[bit >> 6] >> (bit & 63)) & 1)` directly (missing `ct_barrier_u64` that `ct_bit_to_mask_u64` provides in `v5` L380). Both `v5` L359 and `v5` L371 had this same shortcut for `M=151, 173`; Wave 2 should consistently use `ct_bit_to_mask_u64`.

#### Hunk 8 — `bs_sq_const` Closed-Form `(M = 151, RED = 0x9)` Fast Path
- **`v5` L389–400 vs `v6` L418–445:**
  - `v6` specializes `M == 151 && RED == 0x9` with zero `prod_buf` zeroing:
    1. `b in 0..76`: `out[2*b] = planes[b]` (overwrites all even indices `0, 2, ..., 150`).
    2. `b in 76..150`: `2*b in {152, 154, ..., 298}`, `s = 2*b - 151 in {1, 3, ..., 147}` (odd). Writes `out[s] = pb` and `out[s + 3] ^= pb` (`s + 3 in {4, 6, ..., 150}`, all even and already overwritten by Step 1).
    3. `b = 150`: `2*150 = 300`. Since `X^300 ≡ X^149 + X^152 ≡ X^149 + X^4 + X (mod X^151 + X^3 + 1)`, sets `out[149] = planes[150]` (overwriting the last untouched odd slot `149`) and XORs `planes[150]` into `out[1]` (written in Step 2 at `b=76`) and `out[4]` (written in Step 1 at `b=2`).
  - **Reuse safety:** Because every slot `0..150` is assigned (`=`) prior to being read for `.xor(...)`, reusing a non-zero `src_sq` buffer across iterations is 100% sound.

#### Hunk 9 — `new_canonical` & `decode_ct` Core Loop Diff
- **`v5` L435–586 vs `v6` L480–632:**
  - Identical algorithm and constant-time logic; `v6` removes inline comments, shortens the overlap `assert!` message (`v5` L448–454 -> `v6` L491), and passes `&mut a160_buf` to `bs_mul_scalar_const`.

#### Hunk 10 — `decode_ct` Normalization, Unpacking, & Division-Free `t % M`
- **`v5` L588–638 vs `v6` L634–683:**
  - **Winning generator masking:** `v6` L635, 638 applies `.and(vn_final_mask)` where `vn_final_mask = lane4_vn_mask(v_len, n_len)` (clearing dead `u`-slots).
  - **Bit-sliced normalization (`v6` L641–650 vs `v5` L604–618):**
    - `v5` unpacks `v_poly[0..v_len]` and `n_poly[0..n_len]`, then performs `t` passes of scalar `Gf2mField::sq_ct` + `gf_ct_select` (`t * (t + n_len)` scalar squarings).
    - `v6` keeps `win` bit-sliced and performs `t` passes of `bs_sq_const` + `lane4_shl2(src_sq[b]).and(vn_final_mask)` + `lane4_select_vec` directly across all 256 slots (`t` bit-sliced squarings total).
    - **Correctness check:** Whenever `win.V[t] == 0`, the KL key equation `win.N = win.V o M` (`deg_q(M) <= K - 1`) implies `deg_q(win.N) <= (t - 1) + (K - 1) = n_len - 2`, so `win.N[n_len - 1] == 0`; hence `lane4_shl2(...).and(vn_final_mask)` drops zero nonzero coefficients, and `v[t]` (even) shifting to `2*t + 2` (even) never touches `n` slots (odd) and is zeroed by `vn_final_mask`.
  - **Minimal unpacking (`v6` L652–660 vs `v5` L595–602):**
    - `v6` unpacks only `v_poly[min_v..v_len]` (`min_v = t.saturating_sub(k_g - 1)`) and `n_poly[t..n_len]`. In back-substitution (`j in (0..k_g).rev()`, `i in (j+1)..=min(k_g-1, t+j)`), `a = t + j - i` satisfies `t - (k_g - 1) <= a <= t - 1`, and `v_poly[t]` is read at `v6` L662, while `n_poly[t + j]` is read for `t <= t + j < n_len`. No un-unpacked index is ever accessed.
  - **Division-free `t % M` (`v6` L663–667 vs `v5` L622):**
    - `v6` replaces `(M - (t % M)) % M` with `let mut t_mod_m = t; while t_mod_m >= M { t_mod_m -= M; } let inv_frob_shift = if t_mod_m == 0 { 0 } else { M - t_mod_m };` to satisfy `#![no_std]` zero-`div` ASM TU gating.

#### Hunk 11 — Unit Tests
- **`v5` L641–778 vs `v6` L686–798:**
  - `v6` removes doc comments and intermediate `assert_eq!(exact_f2_rank::<M>(&err), ...)` checks, renames the test fn to `test_nostd_bitsliced_gabidulin_exact_boundary_ranks_m31_m151`, and drops `<173, 0x125>(168, 2)` from execution (`v5` L776).

### 1.3 Unified Wave 2 Design (`gabidulin_bitsliced_ct.rs`)

For Wave 2, unify `inkpool_v5_rs/src/gabidulin_bitsliced_ct.rs` and `h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs` onto a single canonical `#![no_std]` + `alloc` implementation combining all improvements from both:
1. **No-std & Zero-Div Foundation (from `v6`):** Keep `alloc::vec`/`alloc::vec::Vec` + `core::array::from_fn`, and keep the `while t_mod_m >= M` division-free modular remainder (if `inkpool_v5_rs` uses the file verbatim, ensure `extern crate alloc;` is declared in `inkpool_v5_rs/src/lib.rs`, or keep a single canonical module shared cleanly).
2. **Performance & Register Schedule (from `v6` + symmetry for `M=173`):** Keep zero-spill `karat10_arr`, 1/3-scratch `def_karat_fixed!`, O(1) `lane4_range_mask`/`lane4_vn_mask`, `(M=151, RED=0x9)` fast paths in `bs_reduce_const`/`bs_sq_const`, bit-sliced `win` normalization, and minimal `min_v`/`t` unpacking. Hoist `a192_buf: &mut [Lane4; 192]` alongside `a160_buf` (or pass a single `&mut [Lane4; 192]` workspace slice sliced to `160` or `192`) so `M=173` also avoids per-call stack zero-fills.
3. **Constant-Time Hygiene & Documentation (from `v5`):** Restore all architecture and per-function doc comments from `v5` (updating the normalization comment to reflect bit-sliced `win` normalization), restore the `new_canonical` slot-overlap diagnostic message, and replace raw `0u64.wrapping_sub(...)` in `bs_mul_scalar_const` (`b160`/`b192`) with `ct_bit_to_mask_u64(...)` for uniform `black_box` barrier protection.
4. **Full 3-Profile & Differential Test Coverage (from `v5` + new):** Restore `<173, 0x125>(168, 2)` alongside `<31, 0x9>(30, 9)` and `<151, 0x9>(150, 2)` plus `exact_f2_rank` assertions, and add a differential unit test asserting that the `M=151, RED=0x9` fast paths (`bs_sq_const`, `bs_reduce_const`) match the generic path bit-for-bit on random `Lane4` inputs.

---

## Part 2 (Audit Item 6, Subitem 4): Exhaustive Audit of All 24 `.lean` Files in `phase6_frontier/h4_4_lean4/`

All **24** `.lean` files under `phase6_frontier/h4_4_lean4/` were audited against the current repository sources (`axis5c_privacy_design.py` 4,219 lines, `axis5c_privacy.rs` 5,018 lines, `aliquot_lwr_v5.rs` 743 lines, `aliquot_lwr_v6.rs` 690 lines, `axis5b_kem_design.py` 1,642 lines, `dual_cat1_proto.py` 849 lines, `axis5a_sig_design.py`, `aliquot_dual_v6.rs` 383 lines, `aliquot_rank_v5.rs` [v5: 880 lines / v6: 673 lines], and `gabidulin_bitsliced_ct.rs` [v5: 778 lines / v6: 798 lines]).

### 2.1 Overview Across All 24 Modules

| File (`phase6_frontier/h4_4_lean4/`) | Lines | External Source Refs Found | Audit Status |
| :--- | :---: | :--- | :--- |
| `InkPoolProofs.lean` | 58 | `SteinerVerify0..12` (L8); `.rs` filenames without lines (L27, 31, 33, 46) | **1 stale module ref** (`SteinerVerify0..12` -> `0..5`) |
| `InkPoolProofs/Bridge1PrefixGuard.lean` | 447 | `axis5c_privacy_design.py` (L10, 136, 382), `axis5c_privacy.rs` (L11, 46, 136, 382) | **ALL 7 line refs STALE** |
| `InkPoolProofs/Bridge2VoleMaskHVZK.lean` | 764 | `axis5c_privacy_design.py` (L21, 284, 611, 616), `axis5c_privacy.rs` (L22, 275, 279, 284, 611, 616, 644) | **ALL 11 line refs STALE** |
| `InkPoolProofs/Bridge3LwrMachineRefinement.lean` | 1,569 | `aliquot_lwr_v5.rs`, `aliquot_lwr_v6.rs`, `axis5b_kem_design.py`, `dual_cat1_proto.py` | **Mostly exact; 4 partial/narrow ranges in `aliquot_lwr_v5.rs`/`v6`** |
| `InkPoolProofs/Bridge4FrobOrder.lean` | 85 | `gabidulin_bitsliced_ct.rs:622,635` (L70) | **Targets `v5` only; stale for `v6` (`663-667,680`)** |
| `InkPoolProofs/Bridge4GabidulinDecoder.lean` | 2,577 | `gabidulin_bitsliced_ct.rs` (27 refs), `aliquot_dual_v6.rs` & `aliquot_rank_v5.rs:480-496` (L2087) | **1 mixed `v5`/`v6` ref (`268-323`); 26 `v5`-only refs stale vs `v6`; `aliquot_rank_v5.rs:480-496` matches `v6` not `v5`** |
| `InkPoolProofs/Bridge4GF2Instances.lean` | 2,411 | `gabidulin_bitsliced_ct.rs:457-463` (L24, 1071, 1076) | **Targets `v5` only (`457-463`); `v6` is `494-500`** |
| `InkPoolProofs/TheoremP5_5A1.lean` | 2,824 | `axis5a_sig_design.py` (`left_right_leaves`, L11) | **Valid** (symbol verified at `axis5a_sig_design.py:341-355`) |
| `InkPoolProofs/AliquotZeroDFR.lean` | 883 | None (pure mathematical specs) | **Clean** |
| `InkPoolProofs/NybergAndTensor.lean` | 409 | None (pure mathematical specs) | **Clean** |
| `InkPoolProofs/SteinerCertData.lean` + 13 `Steiner*` modules (`SteinerKDefs`, `SteinerFPDefs`, `SteinerV0A..E`, `SteinerVerify0..5`) | — | None (pure self-contained DP/Chernoff modules) | **Clean** (`14` modules total) |

*(Companion Python/doc note outside the 24 `.lean` files: `phase6_frontier/h4_4_lean4/verify_lean4_suite.py` L255–256, L267–268 mirror the stale `Bridge1` and `Bridge2` line ranges and should be updated alongside them in Wave 2; `verify_lean4_suite.py` L284 `axis5b_kem_design.py:486-548` is exact.)*

---

### 2.2 Exact Line-by-Line Replacements for Wave 2

#### A. `InkPoolProofs.lean`
| Lean Line | Current Reference | Issue | Exact Wave 2 Replacement |
| :---: | :--- | :--- | :--- |
| L8 | `InkPoolProofs.SteinerCertData (+ SteinerVerify0..12)` | Only `SteinerVerify0..5` exist (with `SteinerV0A..E`, `SteinerKDefs`, `SteinerFPDefs`) | `InkPoolProofs.SteinerCertData (+ SteinerKDefs, SteinerFPDefs, SteinerV0A..E, SteinerVerify0..5)` |

#### B. `InkPoolProofs/Bridge1PrefixGuard.lean` (ALL 7 citations stale)
| Lean Line | Current Reference | Observed Actual Code at Cited Lines | Exact Verified Wave 2 Replacement |
| :---: | :--- | :--- | :--- |
| L10 | `phase5_horizon/analysis/axis5c_privacy_design.py:2632-2647` | Method signature `_build_lrs_deg4_callback` & `s_w` slice | `phase5_horizon/analysis/axis5c_privacy_design.py:2667-2681` |
| L11 | `phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs:3820-3848` | Starts mid-one-hot loop (`e_dims_poly.push`) and truncates before closing braces (`3852`) | `phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs:3824-3852` |
| L46 | `axis5c_privacy.rs:3823-3828` | `3823` is blank; `(r >> 15) & 31` / `q_digits` ends at `3831` | `axis5c_privacy.rs:3826-3831` |
| L136 | `axis5c_privacy_design.py:2632-2647` | Same as L10 | `axis5c_privacy_design.py:2667-2681` |
| L136 | `axis5c_privacy.rs:3820-3848` | Same as L11 | `axis5c_privacy.rs:3824-3852` |
| L382 | `axis5c_privacy.rs:3858-3878` | `3858-3860` is `fg_deg2`; `pk_sel_deg4` contraction + `add_zero_poly` is `3862-3882` | `axis5c_privacy.rs:3862-3882` |
| L382 | `axis5c_privacy_design.py:2656-2661` | `2656-2661` is one-hot `sum_bw`/`ed_poly` loop; ring tensor contraction + `add_zero_poly` is `2691-2696` | `axis5c_privacy_design.py:2691-2696` |

#### C. `InkPoolProofs/Bridge2VoleMaskHVZK.lean` (ALL 11 citations stale)
| Lean Line | Current Reference | Observed Actual Code at Cited Lines | Exact Verified Wave 2 Replacement |
| :---: | :--- | :--- | :--- |
| L21 | `phase5_horizon/analysis/axis5c_privacy_design.py:1555-1615` | `1555` is previous method; `finalize_prover`..`finalize_verifier` spans `1557-1619` | `phase5_horizon/analysis/axis5c_privacy_design.py:1557-1619` |
| L22 | `phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs:2241-2304` | Cuts off last 3 lines of `finalize_verifier` (`2305-2307`) | `phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs:2241-2307` |
| L275 | `axis5c_privacy.rs:2263` | `2263` is `b[2] ^= ...`; `let a0 = b[0] ^ v_stars[base];` is `2267` | `axis5c_privacy.rs:2267` |
| L279 | `axis5c_privacy.rs:2264-2266` | `2264-2266` is `b[3]` + `base`; `a1, a2, a3` are `2268-2270` | `axis5c_privacy.rs:2268-2270` |
| L284 | `axis5c_privacy.rs:2291-2300` | `q_poly`, `q_mask`, `a1..a3`, `a_shift`, `q_poly ^ q_mask ^ a_shift` span `2290-2304` | `axis5c_privacy.rs:2290-2304` |
| L284 | `axis5c_privacy_design.py:1603-1613` | Truncates `a_shift` (`1614-1617`) and `a0_hat_lanes.append` (`1618`) | `axis5c_privacy_design.py:1603-1619` (specifically `1607-1618`) |
| L611 | `axis5c_privacy.rs:2263` | Same as L275 (`a0 = b[0] ^ v_stars[base]`) | `axis5c_privacy.rs:2267` |
| L611 | `axis5c_privacy_design.py:1579` | `1579` is `u_l = ...`; `a0_l = b_coeffs[0] ^ v_l[0]` is `1584` | `axis5c_privacy_design.py:1584` |
| L616 | `axis5c_privacy.rs:2264-2266` | Same as L279 (`a1, a2, a3`) | `axis5c_privacy.rs:2268-2270` |
| L616 | `axis5c_privacy_design.py:1580-1584` | `1580-1584` computes `b_coeffs` + `a0_l`; `a1_l, a2_l, a3_l` are `1585-1587` | `axis5c_privacy_design.py:1585-1587` |
| L644 | `axis5c_privacy.rs:2276-2303` | `2276` is closing `}` of `finalize_prover`; `finalize_verifier` is `2280-2307` | `axis5c_privacy.rs:2280-2307` |

#### D. `InkPoolProofs/Bridge3LwrMachineRefinement.lean`
Every `axis5b_kem_design.py` line number (`491, 494, 507, 508, 514, 519-521, 537, 542-547`) and `aliquot_lwr_v6.rs` `axpy4_i32_row` / conversion line number (`279-303`, `519-545`, `546-555`, `519-557`, `575`, `592-593`, `633`, `645-649`) is **EXACT**. The 4 `aliquot_lwr_v5.rs` / `v6` range citations below are narrow/partial and should be widened in Wave 2 for full branch/initializer clarity:

| Lean Line | Current Reference | Precision Gap | Recommended Wave 2 Replacement |
| :---: | :--- | :--- | :--- |
| L911 | `aliquot_lwr_v5.rs:436-446`, `aliquot_lwr_v6.rs:437-446` | Covers only the `nbar_a == 8` branch (`v5`) and `nbar_a == 4` branch (`v6`), omitting `nbar_a == 4/6`, `else`, and scalar `i < p.n` tail | `aliquot_lwr_v5.rs:435-493` (`436-446` for `nbar_a == 8`), `aliquot_lwr_v6.rs:436-489` (`437-446` for `nbar_a == 4`, `447-458` for `nbar_a == 6`) |
| L918 | `aliquot_lwr_v5.rs:555`, `aliquot_lwr_v6.rs:557` | Cites only the post-loop `u_mat` conversion line (`555`/`557`), omitting the `ra_acc` loop (`v5:521-553`) | `aliquot_lwr_v5.rs:521-555`, `aliquot_lwr_v6.rs:519-557` (conversion at `v5:555`, `v6:557`) |
| L931 | `aliquot_lwr_v5.rs:569-586`, `aliquot_lwr_v6.rs:570-591` | Starts at `for kk in 0..p.n`, omitting `c_r`/`rb_acc` init (`v5:567-568`, `v6:568-569`) | `aliquot_lwr_v5.rs:567-586`, `aliquot_lwr_v6.rs:568-591` |
| L948 | `aliquot_lwr_v5.rs:624-635`, `aliquot_lwr_v6.rs:632-644` | Omits `c_s` loop (`v5:604-610`, `v6:611-617`) and `us_acc` init (`v5:623`, `v6:631`) | `aliquot_lwr_v5.rs:604-610,623-635`, `aliquot_lwr_v6.rs:611-617,631-644` |
| L1275, 1343 | `dual_cat1_proto.py` (no line numbers) | Un-annotated | Optionally annotate `dual_cat1_proto.py:171-213` |

*(Confirmed **EXACT** in `Bridge3LwrMachineRefinement.lean`: L166 `aliquot_lwr_v5.rs:574,625`, `aliquot_lwr_v6.rs:575,633`; L182 `axis5b_kem_design.py:491,507,514,537,542`; L203 `axis5b_kem_design.py:494,508,521,547`; L573 `aliquot_lwr_v6.rs:279-303`; L753 `519-545`; L765 `546-555`; L772/776 `519-555`; L925 `519-557`; L941 `v5:587-588, v6:592-593`; L959 `v5:636-640, v6:645-649`; L1295–1332 `axis5b_kem_design.py:491-494, 507-508, 514, 519-521, 537, 542-547`.)*

#### E. `InkPoolProofs/Bridge4FrobOrder.lean`, `Bridge4GabidulinDecoder.lean`, & `Bridge4GF2Instances.lean`
Currently all line citations to `gabidulin_bitsliced_ct.rs` (except **one mixed citation** at `Bridge4GabidulinDecoder.lean:424`) refer to `phase5_horizon/prototype/inkpool_v5_rs/src/gabidulin_bitsliced_ct.rs`, whereas `README.md:103,124` links `../h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs` (`v6`). In Wave 2 (after unifying `gabidulin_bitsliced_ct.rs`), every row below should be updated to the unified file's exact line numbers; meanwhile, the table records **both** the exact `v5` and `v6` line mappings:

| Lean File : Line | Current Citation | Exact `v5` Lines | Exact `v6` Lines | Notes |
| :--- | :--- | :---: | :---: | :--- |
| `Bridge4FrobOrder.lean:70` | `gabidulin_bitsliced_ct.rs:622,635` | `622,635` | `661-667,680` | `inv_frob_shift` & `mu[j] = frobenius_ct(...)` |
| `Bridge4GabidulinDecoder.lean:48` | `gabidulin_bitsliced_ct.rs:7-13` | `7-13` | *(removed)* | Docblock stripped in `v6`; restore in unified file |
| `Bridge4GabidulinDecoder.lean:56` | `gabidulin_bitsliced_ct.rs:436-455` | `436-455` | `480-492` | `new_canonical` slot-disjointness assert |
| `Bridge4GabidulinDecoder.lean:97,104,163` | `gabidulin_bitsliced_ct.rs:26-33` | `26-33` | `15-22` | `lane4_shl2` |
| `Bridge4GabidulinDecoder.lean:261` | `gabidulin_bitsliced_ct.rs:100-323` | `100-323` | `87-341` | `karat10_arr` .. `bs_poly_mul_karatsuba_xor` |
| `Bridge4GabidulinDecoder.lean:397` | `gabidulin_bitsliced_ct.rs:354-377` | `354-377` | `384-406` | `M=151` & `M=173` zero-padding in `bs_mul_scalar_const` |
| `Bridge4GabidulinDecoder.lean:424` | `gabidulin_bitsliced_ct.rs:268-323` | **`249-323`** | **`268-341`** | **MIXED BUG:** took `v6` start (`268`) + `v5` end (`323`)! |
| `Bridge4GabidulinDecoder.lean:695` | `gabidulin_bitsliced_ct.rs:622,635` | `622,635` | `661-667,680` | `inv_frob_shift` & `mu[j]` |
| `Bridge4GabidulinDecoder.lean:794` | `gabidulin_bitsliced_ct.rs:571, 607-617` | `571, 607-617` | `618, 642-650` | `v6` normalizes bit-sliced via `lane4_shl2` on `win` |
| `Bridge4GabidulinDecoder.lean:799` | `gabidulin_bitsliced_ct.rs:568-575` | `568-575` | `608-622` | `Step B` `(x^[1] + u_src * x^[0]) o src` |
| `Bridge4GabidulinDecoder.lean:1261` | `gabidulin_bitsliced_ct.rs:480-491` | `480-491` | `517-528` | `encode_ct` |
| `Bridge4GabidulinDecoder.lean:1352` | `gabidulin_bitsliced_ct.rs:504-586` | `504-586` | `540-632` | `p0/p1` init + main loop |
| `Bridge4GabidulinDecoder.lean:1359` | `gabidulin_bitsliced_ct.rs:504-514` | `504-514` | `540-549` | `p0, p1, d0, d1` initialization |
| `Bridge4GabidulinDecoder.lean:1367` | `gabidulin_bitsliced_ct.rs:509-512` | `509-512` | `544-547` | `u_off + j` seeding loop |
| `Bridge4GabidulinDecoder.lean:1371` | `gabidulin_bitsliced_ct.rs:561-565` | `561-565` | `596-606` | `Step A` (`dst <- dst ^ alpha * src`) |
| `Bridge4GabidulinDecoder.lean:1376` | `gabidulin_bitsliced_ct.rs:567-576` | `567-576` | `608-623` | `Step B` |
| `Bridge4GabidulinDecoder.lean:1381` | `gabidulin_bitsliced_ct.rs:524-586` | `524-586` | `560-632` | Main loop `for i in 0..r_used` |
| `Bridge4GabidulinDecoder.lean:1690` | `gabidulin_bitsliced_ct.rs:588-593` | `588-593` | `634-639` | `win` selection (`pick0`) |
| `Bridge4GabidulinDecoder.lean:1880,1892` | `gabidulin_bitsliced_ct.rs:604-618` | `604-618` | `641-650` | `t`-pass Frobenius normalization |
| `Bridge4GabidulinDecoder.lean:1943,1946,1986` | `gabidulin_bitsliced_ct.rs:620-637` | `620-637` | `662-681` | Ore `q`-division back-substitution |
| `Bridge4GabidulinDecoder.lean:2025` | `gabidulin_bitsliced_ct.rs:495-638` | `495-638` | `531-683` | Full `decode_ct` |
| `Bridge4GabidulinDecoder.lean:2087` | `aliquot_dual_v6.rs` / `aliquot_rank_v5.rs:480-496` | `529-545` (`v5` rank) | `480-496` (`v6` rank), `aliquot_dual_v6.rs:163-165,220-223` | `480-496` matches `h4_4_noise_xx_rs/src/aliquot_rank_v5.rs`, NOT `inkpool_v5_rs` |
| `Bridge4GabidulinDecoder.lean:2124` | `gabidulin_bitsliced_ct.rs:504-593` | `504-593` | `540-639` | `p0/p1` init + loop + `win` |
| `Bridge4GabidulinDecoder.lean:2126` | `gabidulin_bitsliced_ct.rs:548-553` | `548-553` | `584-589` | `vn_prev_mask..keep_mask` |
| `Bridge4GabidulinDecoder.lean:2132` | `gabidulin_bitsliced_ct.rs:505-586` | `505-586` | `540-632` | `p0/p1` state across loop |
| `Bridge4GabidulinDecoder.lean:2141` | `gabidulin_bitsliced_ct.rs:504-514` | `504-514` | `540-549` | `p0/p1` init |
| `Bridge4GabidulinDecoder.lean:2150` | `gabidulin_bitsliced_ct.rs:524-586` | `524-586` | `560-632` | Loop body |
| `Bridge4GabidulinDecoder.lean:2203` | `gabidulin_bitsliced_ct.rs:588-593` | `588-593` | `634-639` | `win` selection |
| `Bridge4GabidulinDecoder.lean:2207` | `gabidulin_bitsliced_ct.rs:495-638` | `495-638` | `531-683` | Full `decode_ct` |
| `Bridge4GabidulinDecoder.lean:2539` | `gabidulin_bitsliced_ct.rs:504-638` | `504-638` | `540-683` | Init through `mu` |
| `Bridge4GF2Instances.lean:24,1071,1076` | `gabidulin_bitsliced_ct.rs:457-463` | `457-463` | `494-500` | `g_basis` canonical monomial construction |
