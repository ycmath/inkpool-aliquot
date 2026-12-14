# Wave 2 Independent Adversarial Verification Report

**Date:** 2026-12-10  
**Verifier:** Independent Internal Verifier (parity adjudication)  
**Scope:** Independent adversarial red-team verification of all three Wave 2 engineering & formalization tracks (Track 7A, Wave 2 Rust/Python Implementation, Track 7B + Track 7D Lean 4) and workspace hygiene.  
**Deliverable Verdict Summary:** **3 / 3 Wave 2 tracks VERIFIED PASS (`0` open P0/P1 defects)** — Ready for Wave 3 publication/matrix/paper consolidation after tracking the documented P2 handoff items below.

---

## 1. Executive Summary & Verdicts (Parity Adjudication)

| Wave 2 Track | Stage / Scope | Parity Verdict | P0 | P1 | P2 (Non-Blocking) | Wave 3 Disposition |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| **Track 7A** — Abort-Free Commit-First Blind 2PC (`ZeroGrind-CF-128`) & Proof Fix | Wave 2 Implementation & Proof Fix | **Adopt** | 0 | 0 | 1 | **PASS — Ready** |
| **Wave 2 Rust / Python / Audit Item 6 Hardening + Track 7D/7E** | Wave 2 Implementation & Benchmarks | **Adopt** | 0 | 0 | 3 | **PASS — Ready** |
| **Track 7B + 7D Lean 4** — `UniformGridOptL20`, `Rank-v7-Bal-Lane4`, Packed `Bridge4`, Docstrings | Wave 2 Formalization & Docstrings | **Adopt** | 0 | 0 | 1 | **PASS — Ready** |
| **Overall Repository Hygiene & Clean-Scope Gate** | Wave 2 Workspace Audit | **Partial Adopt** *(legacy caches + Wave 1 lint flagged)* | 0 | 0 | 2 | **PASS for Wave 2 scope** |

> **Zero open P0 or P1 defects remain in any Wave 2 deliverable.** Every build, test, Clippy, assembly, Ruff, parity, isolated OS Peak RSS, Dudect, Lean 4 `#print axioms`, and source line-map claim was independently re-executed and observed after final edits (with `bench_v7_rss.py` redirected to `<scratch>\v7_verify` so zero repository ledgers were mutated).

---

## 2. Track-by-Track Independent Adversarial Verification

### 2.1 Track 7A — Commit-First Blind 2PC & Theorem 1 Proof Fix — **Adopt**

**Files Audited:**
- [commit_first_design.md](track_7a_blind_omuf/commit_first_design.md) (`25,271` B, `110` lines, pure LF)
- [blind_2pc_cf_proto.py](../phase6_frontier/h3_1_blind_2pc/blind_2pc_cf_proto.py) (`108,295` B, `2,419` lines, pure LF)
- [phase7_h3_1_blind_cf_ledger.json](../results/phase7_h3_1_blind_cf_ledger.json) (`8,617` B, `224` lines, pure LF)

**Independent Reproductions & Code Audit:**
1. **Backward Compatibility (`blind_2pc_proto.py --verify-only`):** Ran `python -B phase6_frontier/h3_1_blind_2pc/blind_2pc_proto.py --verify-only` -> exit `0` (`[PASS] Verified results/phase6_h3_1_blind_2pc.json (21870 bytes)`).
2. **Commit-First Protocol (`blind_2pc_cf_proto.py --verify-only`):** Ran `python -B phase6_frontier/h3_1_blind_2pc/blind_2pc_cf_proto.py --verify-only` -> exit `0` in `672.08s`, exact byte-for-byte match against the saved `8,617` B ledger:
   - `[1/6]` Toy parity (`rounds=588 [-5]`, `bytes=1,706,320 [+1,632 B]`, `sid_bind=True`, `post_drop_signer_issued=True`).
   - `[2/6]` Active tamper rejection: `7/7 (100.0%)`, `post_release_signer_aborts=0` (`OutUnlock|P2` single-move `DV-sVOLE-Lock`).
   - `[3/6]` `BlackBoxCFSimulator`: `4/4` honest + `4/4` malicious (`0` pre-unlock queries, oracle calls `4/4` strictly post-`Phase2`) + `3` boundary guards.
   - `[4/6]` Blindness audit: `OTP_chi2=293.58`, `RX_chi2=263.61`, `0` `W=X*rho` openings (`nyberg_b127_gen` directly opens random OTP `cur ^ st.r`).
   - `[5/6]` HVZK + 2-Fork extractor consistency.
   - `[6/6]` Live `ZeroGrind-CF-128`: verified in `386.26s` (`Sig=3,348 B`, `Rnds=1,024`, `BiDir=278,167,344 B`, `Inv=755,076`, `W_openings=0`, `parity=True`, `verify=True`, `sig_sha256=51192ce2f8e88715c6789cb99eaf25fecbc6f868e6b36ad54605bf6aa80b36a9`).
3. **Proof Fix & Lint:** Confirmed [commit_first_design.md#L41](track_7a_blind_omuf/commit_first_design.md#L41) updated collision bound to `\frac{2 (Q_H + Q_S)^2}{2^{257}}`. `ruff check --no-cache` on `blind_2pc_cf_proto.py` returned `0` errors (`All checks passed!`).

**Findings:**
- **P2-7A-1 (Domain Concatenation Hygiene):** `SinglePartySPDZMachine` ([blind_2pc_cf_proto.py#L268](../phase6_frontier/h3_1_blind_2pc/blind_2pc_cf_proto.py#L268)) hashes `self.eng._param_tag + sid + pk_s` without an explicit `len(sid)` length delimiter. Safe because `len(pk_s) == 53` is fixed per `_param_tag`, so variable-length `sid` cannot collide across fixed-suffix tags; recommended cleanup in Wave 3.

---

### 2.2 Wave 2 Rust/Python Implementation — Audit Item 6 Hardening + Track 7D Streaming + Track 7E KEMs & MR4 — **Adopt**

**Audit Item 6 Hardening & Safety Gates Verified:**
1. **`dudect.rs:1` Citation Fix (6/6 crates):** Verified `Reparaz et al., DATE 2017` and `0` occurrences of `Reparez` across all 6 `dudect.rs` files (`prototype/inkpool_rs`, `phase2_breakthrough`, `phase3_paradigm`, `phase4_leap`, `phase5_horizon`, `phase6_frontier/h4_4_noise_xx_rs`).
2. **Unified `gabidulin_bitsliced_ct.rs`:** Verified byte-for-byte equality (`36,477` B, `sha256` prefix `dcbc6e469a2c`) between [inkpool_v5_rs/src/gabidulin_bitsliced_ct.rs](../phase5_horizon/prototype/inkpool_v5_rs/src/gabidulin_bitsliced_ct.rs) and [h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs](../phase6_frontier/h4_4_noise_xx_rs/src/gabidulin_bitsliced_ct.rs).
3. **`unsafe` Scan & `#![forbid(unsafe_code)]`:** Scanned all `.rs` files (excluding `target/`) -> `0` `unsafe` blocks/functions.
4. **Ruff Lint (`B905` & Wave 2 Python Scope):** Verified `strict=True` at [axis5b_kem_design.py#L1367](../phase5_horizon/analysis/axis5b_kem_design.py#L1367) and [dual_cat1_proto.py#L418](../phase6_frontier/h2_4_dual_cat1/dual_cat1_proto.py#L418). `ruff check --no-cache --select E,W,F,B,C4,I,PIE,RET,RUF,SIM,PERF,UP,A --ignore E501 --target-version py310 phase5_horizon phase6_frontier phase7_breakthrough/bench_v7_rss.py` exited `0` (`All checks passed!`).
5. **OP 7 LRS `pk != 0` Rejection:**
   - Rust (`axis5c_privacy.rs:3043-3079, 3683-3688, 3940, 4057`): `test_lrs_zero_pk_admission_rejected_op7` PASSED.
   - Python (`axis5c_privacy_design.py:2520-2605`): independently confirmed `prepare_ring_tensor` & `sign` raise `ValueError` and `verify` returns `False` on both `0^13` (`InkPool-LRS-Toy`) and `0^53` (`InkPool-LRS-128`).

**Cargo / Clippy / Assembly Verification:**
- `cargo check --release`: PASS on `inkpool_rs`, `inkpool_v2_rs`, `inkpool_v4_rs`.
- `cargo test --release`: PASS on `inkpool_v3_rs` (`10/10` in `25.81s`), `inkpool_v5_rs` (`21/21` in `170.07s`), `h4_4_noise_xx_rs` (`16/16` in `5.26s`).
- `cargo clippy --release --all-targets -- -D warnings`: `0` warnings on `inkpool_v5_rs` and `h4_4_noise_xx_rs`.
- `#![no_std]` Lib Assembly Gate: Ran `cargo rustc --release --lib -- --emit=asm -C llvm-args=-x86-asm-syntax=intel` on `h4_4_noise_xx_rs` -> `aliquot_noise_xx_rs-164b5eaaa0840197.s` (`119,655` lines), `0` hardware `div`/`idiv` instructions across all non-directive/non-comment lines.

**Regression Parity Suites Verified:**
- `python -B phase5_horizon/prototype/phase5_python_ref.py --parity-only --no-write`: PASS (`31` schemes verified in memory in `982.87s`).
- `inkpool_v5_rs.exe --parity-only`: PASS (`39/39` bit-exact Python <-> Rust vectors in `333.64s`).
- `aliquot_noise_xx_rs.exe --parity-only`: PASS (`7/7`: `4/4` cross-language + `3/3` Noise_XX handshake tests in `5.12s`).
- `python -B phase6_frontier/h2_4_dual_cat1/dual_cat1_proto.py --no-write`: PASS (`[ALL H2.4 & H2.1 CHECKS PASSED]` in `90.96s`).

**Independent `bench_v7_rss.py --rss-trials 1` Run (Redirected to Scratch, `6,108.59s`):**
- **Track 7D Streaming (`btree_ggm.rs` `<= 256`-leaf chunks, `salt16` retry):** Confirmed exact SHA-256 parity match between our scratch run and [results/phase7_breakthrough_benchmarks.json](../results/phase7_breakthrough_benchmarks.json) across `7x18` (`2,110 B`, full bidirectional `pk=ddf846bc7162, sig=82fe532da6a0`), `7x19` (`2,094 B`, `keygen+RS-sign->Py-verify` `pk=5d6c59b4db5b, sig=35e169c6e356`), `6x20` (`2,088 B`, `keygen+RS-sign->Py-verify` `pk=c592026ceda5, sig=8d87391906fa`), `6x21` (`2,056 B`, `keygen+RS-sign->Py-verify` `pk=84e3a826ec27, sig=7e683bf707a2`), `Merged67-6x19` (`2,116 B`, full bidirectional `pk=de97a6503d21, sig=173b0391e8b2`), `Toy-{TCitH,Merged}-Stream`, and `salt16` retry (`nonce=83366`).
- **External OS Peak RSS (`Windows K32GetProcessMemoryInfo`):** Confirmed `< 200 KiB` working-set deltas vs `noop` baseline across all 5 Phase 7D schemes (both repo 3-trial JSON `+48.0..+148.0 KiB` WS / `+12.0..+112.0 KiB` PF and our independent 1-trial run: sign `+56.0..+116.0 KiB` WS / `+0.0..+84.0 KiB` PF; verify `+84.0..+144.0 KiB` WS / `+0.0..+52.0 KiB` PF vs `120.8..828.0 MiB` unstreamed estimates).
- **Track 7E Hardened KEMs, MR4, Estimators, & Dudect:** Confirmed bit-exact Py<->Rust parity on `InkPool-v7-MR4-Cat1-Turbo` (`27x27 r=3 k=153`, `71 B` PK, `2,988 B` Sig, `sig=f32b79d8486b`), `Aliquot-Rank-v7-Bal-Lane4` (`8,855 / 23,615 / 32,470 B`, `DFR=0`, `ss=34eec1e06de6`), `Aliquot-v7-Dual-Q128-Balanced-Hardened` (`58,998 B`, `ss=21029b7b54d6`), `Aliquot-v7-Dual-Cat1-LowPK-Hardened` (`52,358 B`, `ss=d436fb8eb152`), and `Aliquot-v7-Dual-Cat1-Balanced-Hardened` (`52,362 B`, `ss=84986386b47a`). Independently verified via `independent_estimators.py`: `MR4 27x27` gives `min_strassen=145.22 b` and quantum `[116.68, 92.68, 82.88]` strictly exceeding `AES-128 [115.80, 91.80, 80.65]` (while `26x26 r=3 k=147` failed at `[110.68, 86.68, 79.88]`), and `Rank-v7-Bal-Lane4` gives `min_C=771.91 b`, `min_Q=430.84 b`. Combined 7-target Dudect (`35,000` paired trials): repo JSON `max |t| = 1.4795 < 4.5`; independent re-run `max |t| = 2.8750 < 4.5` (`7/7` PASS).
- **`D4` `platform_metadata` & Matrix Compatibility:** `D4-platform-metadata-v1` cleanly added to [phase5_rust_ct_benchmarks.json](../results/phase5_rust_ct_benchmarks.json) & [phase6_h4_4_noise_xx_benchmarks.json](../results/phase6_h4_4_noise_xx_benchmarks.json); `build_phase5_matrix.build_matrix()` (`12` keys) and `build_phase6_matrix.build_matrix()` (`11` keys, verified before Track 7B's final ledger update) produced diffs strictly confined to `sources_sha256`.

**Findings (P2 Non-Blocking / Wave 3 Handoff):**
- **P2-7E-1 (Hardcoded External Scratch Path):** [bench_v7_rss.py#L110-L112](bench_v7_rss.py#L110-L112) defaults `SCRATCH_TMP` to a hardcoded host scratch path instead of `tempfile.TemporaryDirectory()`. Clean up in Wave 3 for checkout portability.
- **P2-7E-2 (`--verify-only` Matrix SHA-256 Drift):** `build_phase5_matrix.py --verify-only` and `build_phase6_matrix.py --verify-only` currently fail byte-match solely because `D4` `platform_metadata` altered `sources_sha256` while Wave 2 policy froze matrix files until Wave 3.
- **P2-7E-3 (`phase6_h4_4_noise_xx_benchmarks.json` V7 KEM Key Placement):** New V7 hardened KEM timings currently live in `results/phase7_breakthrough_benchmarks.json`; Wave 3's matrix update should ingest them cleanly alongside Phase 6's `kem_benchmarks`.

---

### 2.3 Track 7B — Lean 4 `UniformGridOptL20`, `Rank-v7-Bal-Lane4`, Packed `Bridge4`, & Docstring Sync — **Adopt**

**Toolchain & Reproducible Suite Verification:**
- Executed `python -B phase6_frontier/h4_4_lean4/verify_lean4_suite.py --verify-only` (with `$env:PATH="$env:USERPROFILE\.elan\bin;$env:PATH"`) -> **PASS** (`0` exit): `124/124` audited theorems (`41` core + `83` bridge) across `37` `.lean` modules (`28,625` lines, `7,391,679` LF bytes), `Lean 4.36.0`, `0` Mathlib, `0 sorry / 0 admit / 0 custom axiom / 0 native_decide / 0 opaque / 0 @[extern] / 0 @[implemented_by] / 0 unsafe`, `0` compiler warnings (`live lake build=1.259s`, `#print axioms=6.675s`), portable match with [phase6_h4_4_lean4_verification.json](../results/phase6_h4_4_lean4_verification.json).
- `ruff check --no-cache` on [verify_lean4_suite.py](../phase6_frontier/h4_4_lean4/verify_lean4_suite.py): `0` errors (`All checks passed!`).

**Independent `#print axioms`, Semantic Audit, & Citation Spot-Checks:**
- Independently queried `lake env lean --stdin` `#print axioms` on `UniformGridOptL20.{uniform_grid_opt_L20_verified, uniform_grid_opt_L20_w21, uniform_grid_opt_L20_w16}`, `SteinerInterleaved.{repTreeDP_eq_repSubsetCount, interleavedCumCount_le_steinerCumCount}`, `AliquotZeroDFR.aliquot_rank_v7_bal_lane4_verified`, and `Bridge4Packed.{packedDecode_eq_klTruncDecode, packedDecode173_rank_v7_bal_lane4_zero_dfr, lane4_strict_slot_disjointness, lane4_rust_tight_slot_bound, lane4_keepMask_boundary_255_sharp}`: all depend strictly on subsets of `{propext, Classical.choice, Quot.sound}` (`0` `Lean.ofReduceBool`).
- **Semantic Audit:** Verified [SteinerInterleaved.lean#L1116-L1118](../phase6_frontier/h4_4_lean4/InkPoolProofs/SteinerInterleaved.lean#L1116-L1118) (`interleavedAdmissible`) enforces `1 <= tau`, `1 <= K`, `tau * 2^K <= 2^20`, `wGrind tau K <= 25`, and exact integer inequality `2^(tau * K + wGrind) <= interleavedCumCount tau K tOpen * 2^25`, proving `sigBytesTCitH >= 2,142 B` (`w >= 21`) and `>= 2,107 B` (`w >= 16`) with tight witness `(7, 17, 100)`. Verified [AliquotZeroDFR.lean#L815](../phase6_frontier/h4_4_lean4/InkPoolProofs/AliquotZeroDFR.lean#L815) and [Bridge4PackedRefinement.lean#L2332](../phase6_frontier/h4_4_lean4/InkPoolProofs/Bridge4PackedRefinement.lean#L2332) certify `Rank-v7-Bal-Lane4` (`9*8+11=83 <= 83`, `2*2+3*83=253 < 255`) end-to-end into `packedDecode173_exact_zero_dfr`, and `lane4_keepMask_boundary_255_sharp` cleanly explains `< 255` vs `< 256` at `gabidulin_bitsliced_ct.rs:649`.
- **Source Citation Verification:** Audited all `112` `file:line` references across `Bridge*.lean` (`0` out-of-range) and manually verified exact line alignment against frozen `gabidulin_bitsliced_ct.rs`, `axis5c_privacy.rs` (`3857-3885`, `3895-3915`, `2245-2307`), `axis5c_privacy_design.py` (`2682-2696`, `2706-2711`), `aliquot_dual_v6.rs` (`163-165`, `220-223`), and `h4_4_noise_xx_rs/src/aliquot_rank_v5.rs` (`494-509`).
- **Cleanup:** Confirmed `phase7_breakthrough/track_7b_lean_bridge4/.lake/` does not exist (`False`) and `0` CRLF files in `phase6_frontier/h4_4_lean4/` or its ledger.

**Findings (P2 / Wave 3 Handoff):**
- **P2-7B-1 (Matrix Builder Frozen Phase 6 Count Check):** As honestly noted during Wave 2 verification, [build_phase6_matrix.py#L199-L200](../phase6_frontier/publication/build_phase6_matrix.py#L199-L200) asserts Phase 6's `24`/`91` counts on `phase6_h4_4_lean4_verification.json` and currently raises `AssertionError`; Wave 3 must update those matrix assertions to `37`/`124`.

---

## 3. Overall Hygiene & Wave 3 Readiness Checklist

**Hygiene Checks Observed:**
- Sibling expedition repository: `0` files modified since `2026-12-09` (untouched).
- Line endings: `0` CRLF bytes across all modified/added `.rs`, `.py`, `.lean`, `.md`, `.json`, and `.toml` files in `git status --short -uall`.
- PNG files: `0` `.png` artifacts anywhere in the repository.
- Cache hygiene nuance (**P2-HYG-1**): `0` `__pycache__` or `.ruff_cache` directories were created during Wave 1 or Wave 2 (`>= 2026-12-09`), and `phase6_frontier/h4_4_lean4/` has `0` caches. However, `16` pre-existing gitignored cache directories (`1` root `.ruff_cache` + `15` `__pycache__` dated `2026-11-27`..`2026-12-03`) remain from prior Phase 2–6 runs.
- Wave 1 Python lint nuance (**P2-HYG-2**): All Wave 2 Python paths (`phase5_horizon/`, `phase6_frontier/`, `phase7_breakthrough/bench_v7_rss.py`) pass `ruff check --no-cache` with `0` errors; `99` Ruff warnings remain confined strictly to the 8 Wave 1 scripts under `phase7_breakthrough/track_*/*.py` (`prep_cost_model.py` `10`, `verify_track7b.py` `3`, `expanded_dp_grid.py` `26`, `layout_comparison_dp.py` `8`, `independent_estimators.py` `11`, `mixed_rsl_analysis.py` `3`, `rain_cryptanalysis.py` `33`, `check_concrete_bounds.py` `5`).

**Wave 3 Readiness Checklist:**
1. Update `phase6_frontier/publication/build_phase6_matrix.py:199-200` (`24 -> 37` modules, `91 -> 124` audited theorems) and re-run both `build_phase5_matrix.py` and `build_phase6_matrix.py` (with `--verify-only`) to refresh `results/phase5_comparison_matrix.json` and `results/phase6_frontier_matrix.json` after `D4` `platform_metadata` injection, plus integrate Track 7E V7 KEM entries from `results/phase7_breakthrough_benchmarks.json`.
2. Patch P2 cleanups if desired during Wave 3 packaging: replace hardcoded `SCRATCH_TMP` in `phase7_breakthrough/bench_v7_rss.py:110` with `tempfile.TemporaryDirectory()`, add explicit `len(sid)` domain framing in `blind_2pc_cf_proto.py:268`, clean the `99` Wave 1 Ruff findings in `phase7_breakthrough/track_*/*.py`, and sweep the `16` pre-existing Nov/early-Dec `.ruff_cache`/`__pycache__` folders before archival/release.
3. Fold all verified Wave 1 + Wave 2 results (`UniformGridOptL20`, `7x18..6x21` / `Merged67` `< 200 KiB` streaming, `Rank-v7-Bal-Lane4`, `MR4-v7-Cat1-Turbo`, `ZeroGrind-CF-128`, `OP 7`, `Bridge4Packed`, `D4` platform metadata) into the Phase 7 manuscript/publication deliverables.
