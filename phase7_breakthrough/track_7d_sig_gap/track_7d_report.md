# Track 7D Report — Exact Interleaved DP Grid Expansion, OP 5 Layout Gap Analysis, Lean 4 Optimality Certificate Design, & Wave 2 Implementation Spec

**Track:** Track 7D (Signature Gap & Streaming) (`phase7_breakthrough/track_7d_sig_gap/`)  
**Exact Search-Budget Rule:** `(admitted << 25) >= (1 << (b + w_grind))` in arbitrary-precision integers (`NEVER` floating-point rounding)  
**Deliverables:** [expanded_dp_grid.py](expanded_dp_grid.py), [layout_comparison_dp.py](layout_comparison_dp.py), [track_7d_dp_results.json](track_7d_dp_results.json), [track_7d_layout_results.json](track_7d_layout_results.json), [track_7d_report.md](track_7d_report.md)

---

## Executive Summary & Headline Discoveries

1. **Exhaustive Exact Integer DP Grid (`4 <= tau <= 16`, [track_7d_dp_results.json](track_7d_dp_results.json)):**
   Evaluated **all 117** uniform candidate pairs across `4 <= tau <= 16, L <= 2^24` (**62 / 105** admissible Unmerged for `L <= 2^20` / `L <= 2^24`; **70 / 115** admissible Hardened Merged `c = 67 B` for `L <= 2^20` / `L <= 2^24`) plus **1,076** two-depth mixed vectors `(K_hi^{n_hi}, K_lo^{tau - n_hi})` (`532` admissible Unmerged at `L <= 2^20`, `880` at `L <= 2^22`).
   - **Unmerged Global Minima (`c = 49 B`, `r_bad = 2^tau`, all-zero admitted):**
     - `L <= 2^20`: **`2,142 B`** (`w = 21 B`) / **`2,107 B`** (`w = 16 B`) — attained uniquely among uniform vectors by **`(7, 17, 100)`** (`L = 917,504`, `w_grind = 16`, `W = 33.01M`) and tied by mixed **`(18, 17^6, 100)`** (`L = 1,048,576`, `w_grind = 15`, `W = 33.49M`). Notably, Phase 5's implemented `TCitH-Compact-128` (`(7, 17, 106)`, `2,238 B`) leaves **`96 B`** of untapped cap slack on the exact same `917,504`-leaf tree.
     - `L <= 2^22`: **`2,094 B`** (`w = 21 B`) / **`2,059 B`** (`w = 16 B`) — attained by **`(7, 19, 97)`** (`L = 3,670,016`, `b = 133 <= 136`, `w_grind = 2`, `W = 25.04M`) and tied by mixed **`(20, 19^6, 97)`** (`L = 4,194,304`, `b = 134 <= 136`, `w_grind = 1`, `W = 27.83M`), beating `FloorBreaker` (`2,120 B`) by **`-26 B`**. Meanwhile **`(7, 18, 98)`** reaches **`2,110 B`** (`2,075 B` at `w=16`) with **`1,835,008` leaves** (`41.7%` fewer leaves than `FloorBreaker` `3.15M`!).
     - `L <= 2^24`: **`2,056 B`** (`w = 21 B`) / **`2,026 B`** (`w = 16 B`) — attained uniquely by **`(6, 21, 99)`** (`L = 12,582,912`, `b = 126 <= 136`, `w_grind = 8`, `W = 26.16M`), beating **`(6, 20, 101)`** (`2,088 B`, `6.29M` leaves) by **`-32 B`** and breaking well below `2,100 B` while respecting `b_chal_bits <= 136`.
   - **Hardened Merged Global Minima (`c = 67 B`, `r_bad = 2`, all-zero excluded):**
     - `L <= 2^20`: **`2,156 B`** (`w = 21 B`) / **`2,121 B`** (`w = 16 B`) at `(7, 17, 93)` (`w_grind = 10`), tied by mixed `(17^6, 16, 93)` (`851,968` leaves, `w_grind = 11`) and `(18, 17^6, 93)`.
     - `L <= 2^22`: **`2,116 B`** (`w = 21 B`) / **`2,086 B`** (`w = 16 B`) at **`(6, 19, 96)`** (`w_grind = 15`, `W = 23.30M`), **`4 B` SMALLER than Unmerged `FloorBreaker` (`2,120 B`)** on the exact same tree (`-7` seeds `= -112 B` vs `+6 * 18 = +108 B` merged overhead).
     - `L <= 2^24`: **`2,068 B`** (`w = 21 B`) / **`2,038 B`** (`w = 16 B`) at `(6, 21, 93)` (`w_grind = 3`), with **`(6, 20, 94)`** at **`2,084 B`** (`w_grind = 9`, also `-4 B` below Unmerged `2,088 B`!).
   - **Two Exact Integer & Boundary Refutations:**
     - **Graveyard Rule (`(6, 20, 100)`):** `A_{100} = 648,878,138,410,489,346,520,415,448,728,120`, `(A_{100} << 25) < (1 << 134)` (`W = 33,562,652.51`, `log2(W) = 25.0003534`, excess `8,220.51` over `2^25`), strictly rejected.
     - **`b = 104` Excl-0 Impossibility:** Across all **40** uniform and mixed `b = 104` vectors (`w_grind = 25`), Hardened Merged `c = 67 B` admits `0` schedules because `2^{104} - 1` non-zero tuples cannot satisfy `(admitted << 25) >= 2^{129}` (`min b >= 105`).
2. **OP 5 Layout Comparison & Gap Decomposition ([track_7d_layout_results.json](track_7d_layout_results.json)):**
   - **Interleaved `d * tau + e` strictly dominates `contiguous_block`, `clustered_pair_block`, `hybrid_2group`, and (for `L != 2^m` or `tau = 2^r`) `bitrev_of_interleaved`** across every tested production/frontier tree.
   - **Closed-form Contiguous Theorem:** For uniform `(tau, K)` under `contiguous_block`, `G(z) = 2^{tau K} z^{tau K}` identically (every tuple has exact cover size `tau * K`), incurring **`+176 B` to `+640 B`** penalty (`2,788 B` vs `2,148 B` on `17^8`; `2,446 B` vs `2,142 B` on `17^7`).
   - **Exhaustive Small-Tree & Gap Decomposition:** Interleaved hits the exact global maximum across all `5,775` distinct balanced 3-partitions of `(2,2,2)` (`T<=4: 24`, `T<=5: 48`). At `L = 2^20`, requiring 1-leaf-per-repetition balanced partition costs `-8.7008` bits relative to unrestricted subsets (`p_part = 0.00240332`), turning the `M_{2^20, 8}(86) -> 1,988 B` universal floor into an expected `T = 96 -> 2,148 B` (`+160 B`); interleaved `(8, 17, 96)` (`102.54094270` bits vs unrounded random expectation `102.37940127` bits at `T=86`) recovers **`+0.16154` bits** (exact integer ratio log `+0.1615432233`) over random balanced partition expectation, and `(7, 17, 100)` reaches `2,142 B` (`154 B` floor gap). Unpadded variable-length encoding yields `18.80 B–32.66 B` expected savings across all 8 tested trees, but leaks `|cover|` unless padded to fixed `T_open` under Invariant I3.
3. **Lean 4 Uniform-Grid Optimality Certificate (`0 native_decide`, pure `decide`):**
   A 4-layer reflection architecture reduces all **523,941** admissible uniform pairs (`tau * 2^K <= 2^20`, `w_grind <= 25`) down to **`omega`** (**`523,750`** pairs `tau >= 30`), existing [TheoremP5_5A1.lean](../../phase6_frontier/h4_4_lean4/InkPoolProofs/TheoremP5_5A1.lean) `certFU_19` (`155` pairs `14 <= tau <= 29`, **0 new certificate bytes**), 1-row `certP_20[12]` (`8` pairs `tau = 13`), `Z/tauZ`-orbit `z = 1/2` dyadic fixed-point Chernoff (`18` pairs `10 <= tau <= 12`, only `107 + 187 + 351 = 645` 128-bit entries per height), `Aut(B_3)` vat-partition DP (`4` pairs `tau = 8`, `41` entries), and cyclic Kronecker witness/refutation tables (`6` pairs `tau in {7, 9}`).
4. **Wave 2 Implementation Blueprint:**
   Provides exact Rust [axis5a_sign.rs](../../phase5_horizon/prototype/inkpool_v5_rs/src/axis5a_sign.rs) & Python [axis5a_sig_design.py](../../phase5_horizon/analysis/axis5a_sig_design.py) specs, exact 32-bit counter exhaustion exponents (`2^{-200.10}` for `7x18`, `2^{-314.97} < 2^{-256}` for `6x20`, `2^{-236.85}` for `6x21`, `2^{-247.41}` for `7x19`), exact RAM audit (`69 * L` bytes in `sign_tcith`/`sign_merged`, `56 * L` bytes in `verify_tcith` -> up to `414 MiB` at `6.29M` and `828 MiB` at `12.58M` leaves), and an explicit top-down chunked streaming refactor shrinking peak RAM to **`< 200 KiB`**.

---

## 1. Expanded Exact Integer DP Grid (`4 <= tau <= 16`)

### 1.1 Methodology & Cross-Verification
All computations in [expanded_dp_grid.py](expanded_dp_grid.py) finished in **`7,985.67s`** using three cross-checked exact backends (`solve_pow2_uniform_batch` `Aut(B_r)` symmetry for uniform `tau in {4, 8, 16}`, exact bigint Kronecker DAG for `tau <= 8`, and 12-prime 29-bit RNS-NTT Ranked Subset Convolution `> 2^{347}` CRT range accelerated by Numba with unit-stride `sparse_merge_mod` for `tau >= 9`).
- **Self-tests (`[1/4]`, `22.3s`):** Exact match against brute-force enumeration on all 9 small vectors (`[2,2,2]`, `[3,3]`, `[3,2,2]`, `[2,2,2,2]`, `[4,3,3]`, `[3,3,2,2,2]`, `[3,3,3,3]`, `[4,4,3,3]`, `[2^8,1]`), exact bit-for-bit match against all 11 Phase 5 schedules in [phase5_axis5a_interleaved_optimum.json](../../results/phase5_axis5a_interleaved_optimum.json), and exact parity between `sparse_merge_mod` (`sr_bits = 9`) and dense `merge_mod`.
- **Independent DP cross-check (`[4/4]`, `178.0s`):** **27 / 27** exact matches against [blind_2pc_proto.py](../../phase6_frontier/h3_1_blind_2pc/blind_2pc_proto.py) at both `min_t_open` and `min_t_open - 1` across `tau = 6` (`K = 19..21`), `tau = 7` (`K = 16..18`), `tau = 8` (`K = 14..21`), and `tau = 16` (`K = 8..20`). Larger non-power-of-two `tau >= 9` in uncompiled pure-Python `blind_2pc_proto._exact_rep_dp_subtree_general` exceed practical runtime (`~446` projected CPU-hours on `(15, 8..10)` due to pure-Python bigint `FZT` scaling as `O(m_masks * tau^2 * T^2)`) and are independently covered by our Kronecker bigint (`tau <= 8`) / RNS-NTT cross-check suite.
- **Exact Threshold Rule:** Every candidate evaluates `(admitted << 25) >= (1 << (b + w_grind))` strictly in integers. On `(6, 20)`:
  - `T = 100`: `A_{100} = 648,878,138,410,489,346,520,415,448,728,120`, `(A_{100} << 25) < 2^{134}`, `W = 33,562,652.51`, `log2(W) = 25.0003534` (`+8,220.51` above `2^25`) -> **FAIL**.
  - `T = 101`: `A_{101} = 1,107,005,953,235,448,367,391,494,233,133,360`, `(A_{101} << 25) >= 2^{134}`, `W = 19,672,948.84`, `log2(W) = 24.2297099` -> **PASS (`2,088 B`)**.

### 1.2 Best Uniform Schedules per `tau` (`L <= 2^20` vs `L <= 2^24`)
The table below summarizes the best uniform `(tau, K)` per `tau` across `5 <= tau <= 16` (`tau = 4` has `0` admissible pairs for `K <= 24`, `4 * 24 = 96 < 105`):

| `tau` | `L <= 2^20` Unmerged Best (`K, T_min, w_g, L, W`) | `w=21 / 16` (`L<=2^20`) | `L <= 2^24` Unmerged Best (`K, T_min, w_g, L, W`) | `w=21 / 16` (`L<=2^24`) | `L <= 2^20` Merged67 Best (`K, T_min, w_g`) | `w=21 / 16` (`M67 L<=2^20`) | `L <= 2^24` Merged67 Best (`K, T_min, w_g`) | `w=21 / 16` (`M67 L<=2^24`) |
|---:|---|---:|---|---:|---|---:|---|---:|
| 5 | *none* (`b<=100`) | — | *none* (`5*2^21=10.5M`, `w_g=28`) | — | *none* | — | `(21, 102, 24)` `L=10.49M` | `2124 / 2099` |
| 6 | *none* (`K<=17 => b<=102`) | — | **`(21, 99, 8)`** `L=12.58M`, `26.16M` | **`2056 / 2026`** | *none* (`K<=17 => b<=102`) | — | **`(21, 93, 3)`** `L=12.58M` | **`2068 / 2038`** |
| 7 | **`(17, 100, 16)`** `L=917,504`, `33.01M` | **`2142 / 2107`** | `(19, 97, 2)` `L=3.67M`, `25.04M` | `2094 / 2059` | **`(17, 93, 10)`** `L=917,504` | **`2156 / 2121`** | `(19, 95, 0)`* (`(18,91)` `2124`) | `2124 / 2089` |
| 8 | `(17, 96, 0)` `L=1,048,576`, `21.24M` | `2148 / 2108` | `(17, 96, 0)` `L=1.05M`, `21.24M` | `2148 / 2108` | `(16, 89, 1)` `L=524,288` | `2180 / 2140` | `(16, 89, 1)` `L=524,288` | `2180 / 2140` |
| 9 | `(15, 95, 2)` `L=294,912`, `30.51M` | `2202 / 2157` | `(15, 95, 2)` `L=294,912`, `30.51M` | `2202 / 2157` | `(14, 88, 3)` `L=147,456` | `2252 / 2207` | `(14, 88, 3)` `L=147,456` | `2252 / 2207` |
| 10 | `(13, 96, 8)` `L=81,920`, `26.47M` | `2288 / 2238` | `(13, 96, 8)` `L=81,920`, `26.47M` | `2288 / 2238` | `(13, 87, 0)` `L=81,920` | `2324 / 2274` | `(13, 87, 0)` `L=81,920` | `2324 / 2274` |
| 11 | `(12, 95, 7)` `L=45,056`, `30.01M` | `2342 / 2287` | `(12, 95, 7)` `L=45,056`, `30.01M` | `2342 / 2287` | `(11, 86, 8)` `L=22,528` | `2396 / 2341` | `(11, 86, 8)` `L=22,528` | `2396 / 2341` |
| 12 | `(11, 95, 8)` `L=24,576`, `27.41M` | `2412 / 2352` | `(11, 95, 8)` `L=24,576`, `27.41M` | `2412 / 2352` | `(10, 85, 9)` `L=12,288` | `2468 / 2408` | `(10, 85, 9)` `L=12,288` | `2468 / 2408` |
| 13 | `(11, 95, 0)` `L=26,624`, `21.33M` | `2482 / 2417` | `(11, 95, 0)` `L=26,624`, `21.33M` | `2482 / 2417` | `(10, 83, 0)` `L=13,312` | `2524 / 2459` | `(10, 83, 0)` `L=13,312` | `2524 / 2459` |
| 14 | `(10, 93, 2)` `L=14,336`, `24.13M` | `2520 / 2450` | `(10, 93, 2)` `L=14,336`, `24.13M` | `2520 / 2450` | `(9, 81, 3)` `L=7,168` | `2580 / 2510` | `(9, 81, 3)` `L=7,168` | `2580 / 2510` |
| 15 | `(9, 94, 8)` `L=7,680`, `30.28M` | `2606 / 2531` | `(9, 94, 8)` `L=7,680`, `30.28M` | `2606 / 2531` | `(8, 81, 9)` `L=3,840` | `2668 / 2593` | `(8, 81, 9)` `L=3,840` | `2668 / 2593` |
| 16 | `(9, 92, 0)` `L=8,192`, `24.72M` | `2644 / 2564` | `(9, 92, 0)` `L=8,192`, `24.72M` | `2644 / 2564` | `(8, 78, 1)` `L=4,096` | `2708 / 2628` | `(8, 78, 1)` `L=4,096` | `2708 / 2628` |

*(For `tau=7` Merged67 `L<=2^24`, `(7, 18, 91)` attains `2,124 B` at `w_g=3`, whereas `(7, 19, 95)` gives `2,188 B` at `w_g=0`.)*

Selected frontier uniform rows from `track_7d_dp_results.json`:
- `tau = 6` (`K = 18..21`): `K=18` is Unmerged-inadmissible (`w_g=26`), Merged67 `(6, 18, 98)` = `2,148 B` (`w_g=21`); `K=19` (`FloorBreaker` tree, `3.15M` leaves) gives Unmerged `2,120 B` (`T=103`, `w_g=20`, `24.16M`) vs Merged67 **`2,116 B`** (`T=96`, `w_g=15`, `23.30M`); `K=20` (`6.29M` leaves) gives Unmerged **`2,088 B`** (`T=101`, `w_g=14`, `19.67M`) vs Merged67 **`2,084 B`** (`T=94`, `w_g=9`, `29.84M`); `K=21` (`12.58M` leaves) gives Unmerged **`2,056 B`** (`T=99`, `w_g=8`, `26.16M`) vs Merged67 **`2,068 B`** (`T=93`, `w_g=3`, `29.41M`).
- `tau = 7` (`K = 16..20`): `(7, 16, 105)` = `2,222 B` (`w_g=23`); `(7, 17, 100)` = **`2,142 B`** (`w_g=16`, `M67=2,156 B @ T=93`); `(7, 18, 98)` = **`2,110 B`** (`w_g=9`, `M67=2,124 B @ T=91`); `(7, 19, 97)` = **`2,094 B`** (`w_g=2`, `M67=2,188 B @ T=95`).
- `tau = 10` ties at `2,288 B`: `(10, 13, 96)` (`w_g=8`, `W=26.47M`) and `(10, 14, 96)` (`w_g=0`, `W=28.85M`, `b=140`). Notice `tau = 12, K = 10` (`MQ2-Turbo` leaves `12,288`) gives `2,508 B` Unmerged (`w_g=20`, `T=101`) and `2,468 B` Hardened Merged (`w_g=9`, `T=85`; note Phase 5's `MQ2-Turbo` uses `T=104` for ultra-low `4.8e3` search).

### 1.3 Two-Depth Mixed Sweep (`L <= 2^20` and `L <= 2^22`, `1,076` vectors)
Mixed two-depth schedules `(K_hi^{n_hi}, K_lo^{tau - n_hi})` swept across `L <= 2^20` and `L <= 2^22` (`1,076` vectors, stopping at `L <= 2^22`) do **not** beat the uniform minimum at `L <= 2^20` (`2,142 B`) or `L <= 2^22` (`2,094 B`), nor do any non-adjacent (`K_hi >= K_lo + 2`) vectors within that mixed sweep improve over adjacent/uniform minima (note `2,056 B` is the uniform `(6, 21, 99)` `L <= 2^24` minimum; `L <= 2^24` mixed schedules are outside this `1,076`-vector sweep). They do tie the optimum cleanly and provide finer leaf-count / `b_chal_bits` trade-offs, as well as strict `-16 B` to `-32 B` improvements at intermediate `tau >= 10`:

| `tau` | Cap Bound | Best Mixed Unmerged `k_depths` | `L` | `b` | `w_g` | `T_min` | `W` (`10^6`) | Mixed `w21 / 16` | Uniform `w21` at same `tau` | Gain |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | `L<=2^22` | `[20, 20, 19, 19, 19, 19]` | 4,194,304 | 116 | 18 | 102 | 32.88 | `2104 / 2074` | `2120` (`K=19`) | `-16 B` vs `6x19` |
| 7 | `L<=2^20` | `[18, 17, 17, 17, 17, 17, 17]` | 1,048,576 | 120 | 15 | 100 | 33.49 | **`2142 / 2107`** | `2142` (`K=17`) | tie (exact `2^20`) |
| 7 | `L<=2^22` | `[20, 19, 19, 19, 19, 19, 19]` | 4,194,304 | 134 | 1 | 97 | 27.83 | **`2094 / 2059`** | `2094` (`K=19`) | tie (exact `2^22`) |
| 8 | `L<=2^20` | `[17, 17, 17, 17, 17, 17, 17, 16]` | 983,040 | 135 | 1 | 96 | 31.71 | `2148 / 2108` | `2148` (`K=17`) | tie (`-65k` leaves) |
| 9 | `L<=2^20` | `[16, 15, 15, 15, 15, 15, 15, 15, 15]` | 327,680 | 136 | 1 | 95 | 33.33 | `2202 / 2157` | `2202` (`K=15`) | tie |
| 10 | `L<=2^20` | `[14, 14, 14, 14, 14, 14, 13, 13, 13, 13]` | 131,072 | 136 | 2 | 95 | 31.97 | `2272 / 2222` | `2288` (`K=13`) | **`-16 B`** |
| 11 | `L<=2^20` | `[13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12]` | 73,728 | 139 | 0 | 94 | 32.13 | `2326 / 2271` | `2342` (`K=12`) | **`-16 B`** |
| 12 | `L<=2^20` | `[12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11]` | 36,864 | 138 | 2 | 94 | 31.42 | `2396 / 2336` | `2412` (`K=11`) | **`-16 B`** |
| 13 | `L<=2^20` | `[11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10]` | 24,576 | 141 | 0 | 93 | 31.95 | `2450 / 2385` | `2482` (`K=11`) | **`-32 B`** |
| 14 | `L<=2^20` | `[11, 10^13]` | 15,360 | 141 | 1 | 93 | 25.87 | `2520 / 2450` | `2520` (`K=10`) | tie |
| 15 | `L<=2^20` | `[10^6, 9^9]` | 10,752 | 141 | 2 | 93 | 33.53 | `2590 / 2515` | `2606` (`K=9`) | **`-16 B`** |
| 16 | `L<=2^20` | `[9^13, 8^3]` | 7,424 | 141 | 3 | 93 | 30.65 | `2660 / 2580` | `2644` (`K=9`) | (`+16 B`, frontier range) |

Under **Hardened Merged `c = 67 B`**, mixed `[17, 17, 17, 17, 17, 17, 16]` (`L = 851,968`, `b = 118`, `w_g = 11`, `T = 93`) ties the `2,156 B` (`w=21`) / `2,121 B` (`w=16`) `L <= 2^20` minimum with `65,536` fewer leaves, while `[17, 16^7]` reaches `2,180 B` at `T = 89, w_g = 0`, `[14^8, 13]` hits `2,252 B`, `[13^8, 12^2]` hits `2,308 B` (`-16 B` below uniform `2,324 B`), `[12^6, 11^5]` hits `2,380 B` (`-16 B`), `[11^9, 10^3]` hits `2,436 B` (`-32 B` below uniform `2,468 B`), `[10^11, 9^2]` hits `2,508 B` (`-16 B`), and `[9^8, 8^7]` hits `2,652 B` (`-16 B`).

---

## 2. OP 5 Gap-Closing Layout Investigation

Implemented and verified in [layout_comparison_dp.py](layout_comparison_dp.py) (`wall = 352.64s`, outputting [track_7d_layout_results.json](track_7d_layout_results.json)), passing **42 / 42** brute-force exact enumeration checks across all layout families on small trees `(2,2,2)`, `(3,3)`, `(3,2,2)`, `(2,2,2,2)`, `(4,3,3)`, and `(3,3,3,3)`.

### 2.1 Closed-Form Contiguous/Block Penalty Proof
**Theorem (Exact Generating Function of Contiguous/Block Layout).**  
Let `k_depths = (K)^tau` be uniform with `L = tau * 2^K` leaves under `contiguous_block` (`leaf_pos(e, d) = e * 2^K + d`). Then every valid puncture tuple `(d_0, ..., d_{tau-1}) in {0, ..., 2^K - 1}^tau` has deterministic cover size **`cov = tau * K`**, i.e., its exact generating function is **`G_{contig}(z) = 2^{tau K} z^{tau K}`**.

*Proof.* Since `L = tau * 2^K`, in the 1-indexed complete binary heap (`leaves = [L .. 2L - 1]`), every node `u_e = tau + e` (`0 <= e < tau`) spans the exact aligned leaf range `[u_e * 2^K, (u_e + 1) * 2^K) = [L + e * 2^K, L + (e + 1) * 2^K)`, which is literally repetition `e`'s `2^K`-leaf block `B_e`. Thus `{tau, ..., 2*tau - 1}` forms an exact disjoint cut of `tau` perfect height-`K` subtrees, one per repetition. Inside each `u_e`, the single chosen puncture at depth `K` contributes exactly `K` uncovered siblings. Above the cut (`1 <= v < tau`), every node `v` has both children `2v, 2v + 1 <= 2*tau - 1`, so each child spans at least one full `B_e` and therefore contains at least one puncture; hence **zero** uncovered siblings exist above depth `tau`. Summing across `0 <= e < tau` gives `cov = tau * K` deterministically for every tuple, matching `eval_labels_exact_dp == analytic_contiguous_pdf_uniform(tau, K, t_cap)` bit-for-bit across every uniform schedule tested (`expected_cov = tau * K`, `varlen_saved = 0.00 B`).  
Because `cov = tau * K` is deterministic (`sigma^2 = 0`), **contiguous/block completely eliminates upper-tree sibling sharing** and suffers `+176 B` to `+640 B` bloat (`17^8`: `T = 136 -> 2,788 B` vs `2,148 B`; `17^7`: `T = 119 -> 2,446 B` vs `2,142 B`).

### 2.2 Multi-Layout Comparison Across Production & Frontier Schedules

| Schedule (`L`) | `interleaved` `T / w21 / w16` | `contiguous_block` `w21 (delta)` | `bitrev_of_interleaved` `w21 (delta)` | `bitrev_of_contiguous` `w21 (delta)` | `vat_local_bitrev` `w21 (delta)` | `clustered_pair_block` `w21 (delta)` | `clustered_pair_stride2` `w21 (delta)` | `hybrid_2group` `w21 (delta)` | Unpadded VarLen Saved (`interleaved`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `17^7` (`917,504`) | `100 / 2142 / 2107` | `2446 (+304)` | `2142 (+0)` | `2142 (+0)` | `2142 (+0)` | `2222 (+80)` | `2142 (+0)` | `2174 (+32)` | `23.76 B` (`E=98.52`) |
| `17^8` (`1,048,576`) | `96 / 2148 / 2108` | `2788 (+640)` | **`2788 (+640)`** | `2148 (+0)` | `2148 (+0)` | `2244 (+96)` | `2148 (+0)` | `2180 (+32)` | `18.80 B` (`E=94.83`) |
| `18,17^6` (`1,048,576`) | `100 / 2142 / 2107` | `2462 (+320)` | `2142 (+0)` | `2142 (+0)` | `2142 (+0)` | `2222 (+80)` | `2158 (+16)` | `2174 (+32)` | `23.26 B` (`E=98.55`) |
| `18^7` (`1,835,008`) | `98 / 2110 / 2075` | `2558 (+448)` | `2110 (+0)` | `2110 (+0)` | `2110 (+0)` | `2206 (+96)` | `2110 (+0)` | `2142 (+32)` | `20.57 B` (`E=96.71`) |
| `19^6` (`3,145,728`) | `103 / 2120 / 2090` | `2296 (+176)` | `2136 (+16)` | `2120 (+0)` | `2120 (+0)` | `2152 (+32)` | `2120 (+0)` | `2136 (+16)` | `26.33 B` (`E=101.35`) |
| `20^6` (`6,291,456`) | `101 / 2088 / 2058` | `2392 (+304)` | `2104 (+16)` | `2088 (+0)` | `2088 (+0)` | `2136 (+48)` | `2088 (+0)` | `2104 (+16)` | `22.19 B` (`E=99.61`) |
| `21^6` (`12,582,912`) | `99 / 2056 / 2026` | `2488 (+432)` | `2088 (+32)` | `2056 (+0)` | `2056 (+0)` | `2120 (+64)` | `2056 (+0)` | `2088 (+32)` | `19.88 B` (`E=97.76`) |
| `10^12` (`12,288`) | `101 / 2508 / 2448` | `2812 (+304)` | `2556 (+48)` | `2508 (+0)` | — | `2604 (+96)` | `2508 (+0)` | `2524 (+16)` | `32.66 B` (`E=98.96`) |

*(Note: on `17^8`, `twisted_xor_vat` also achieves `2148 (+0)` with identical `sh=32, cov0=17, W=21.24M`.)*

**Key Structural Takeaways:**
1. **`interleaved` == `vat_local_bitrev` == `bitrev_of_contiguous` == `twisted_xor_vat`:** Reindexing within the local vat coordinate `d` preserves the exact repetition-multiset histogram of every `tau`-aligned subtree, so all four yield identical `min_t_open`, `sig_bytes`, and `(A_T, W)` on uniform schedules (`+0 B`).
2. **Why `bitrev_of_interleaved` fails (`+16 B` to `+640 B`):** Applying global `w`-bit reversal to `d * tau + e` splits repetitions by `e mod 2`: when `L = 2^m` (`17^8`), bit-reversal swaps low-order `log2(tau)` bits into the MSB, transforming `interleaved` **literally into `contiguous_block`** (`2,788 B`, `+640 B`)! Similarly on even `tau` (`6, 12`), low bit `e & 1` separates odd/even repetitions across the root cut (`hybrid_2group` equivalence: `sh=125/131/137` matching `hybrid_2group` byte-for-byte `+16 B` on `19^6, 20^6`, `+32 B` on `21^6`), whereas odd prime `tau = 7` escapes `2`-splitting (`+0 B`, only minor `W` shifts on `17^7, 18^7` from `713/762` ragged boundary shapes).
3. **Exhaustive `(2,2,2)` & Sampled `(2,2,2,2)` Partition Searches:**
   - Across **all `5,775`** distinct balanced 3-partitions of `L = 12` (`(2,2,2)`), `interleaved` (`[6, 24, 48]` at `T = 3,4,5`) attains the exact **global maximum** at `T = 4` (`24`, tied by `960` equivalent partitions) and `T = 5` (`48`, tied by `3,240` partitions; `contiguous` gets `0` at `T<=5` and `64` at `T=6`).
   - Across `1,000` random balanced 4-partitions of `L = 16` (`(2,2,2,2)`), `interleaved` achieves cumulative counts `[32, 72, 136]` at `T = 4, 5, 6` vs random sample mean `[17.2, 48.95, 111.75]` (analytic exact mean `[17.44, 48.95, 111.96]`). Exactly `1 / 1,000` random sample (`sample #712`, `pdf = [0, 0, 4, 0, 26, 48, 58, 96, 24]`, `cum = [0, 0, 4, 4, 30, 78, 136, 232, 256]`) trades `-2` tuples at `T = 4` (`30 < 32`) and `-4` at `T = 3` (`4 < 8`) to bump `T = 5` (`78 > 72`) at a dense `28%` cumulative quantile—which cannot occur in the extreme rare left tail (`~2^{-11}` to `~2^{-20}`) governing operational `T_open`.

### 2.3 Exact `154 B` / `160 B` Floor-Gap Decomposition & Variable-Length Analysis (`L <= 2^20`)
- **Universal Floor Origin (`1,988 B`):** `M_{2^20, 8}(86) = 2,744,470,056,250,970,054,305,056,175,292,416 >= 2^{111}`, yielding `52 + 8 * 70 + 16 * 86 = 1,988 B`. At `tau = 7`, unrestricted `M_{2^20, 7}(91) >= 2^{110}` yields `1,998 B`.
- **Random Balanced-Partition Penalty:** Sampling `8` leaves subject to hitting all `8` equal `2^{17}` repetition blocks out of `2^{20}` total leaves lowers collision-free density by `p_part = 8! * (2^17)^8 / falling(2^20, 8) = 0.00240332` (`-8.7008` bits!). Thus expected unrestricted admitted count at `T = 86` falls from `111.08` bits to **`102.3794` bits** (`< 111`), pushing the expected `min_T_open` for a random balanced partition directly to **`T = 96 -> 2,148 B` (`+160 B`)**.
- **Interleaved Recovery & Residual Floor Gap:** At `T = 86`, interleaved `(8, 17)` admits `7,377,344,717,529,551,701,025,316,929,536` (`102.54094270` bits vs `2^{111}`), beating the unrounded random balanced partition expectation (`102.37940127` bits) by **`+0.16154` bits** (`log2_inter86_over_expected_rand86 = 0.1615432233` computed directly from exact integer counts) and reaching `T = 96 -> 2,148 B` (`+160 B` gap, `-640 B` better than `contiguous` `2,788 B`), while `(7, 17, 100)` reaches **`2,142 B`** (`154 B` above `1,988 B`, `144 B` above the `tau = 7` unrestricted floor `1,998 B`).
- **Variable-Length Cover Encoding vs Invariant I3:** Conditioned on `cov <= min_t_open`, expected variable-length cover savings are **`18.80 B`** (`17^8`), **`19.88 B`** (`21^6`), **`20.57 B`** (`18^7`), **`22.19 B`** (`20^6`), **`23.76 B`** (`17^7`), **`26.33 B`** (`19^6`), and **`32.66 B`** (`10^12`), while `contiguous_block` saves **`0.00 B`**. Variable-length omission cannot be deployed without violating fixed-size **Invariant I3** packet frames (unpadded length leaks `cov(Delta)` distribution unless padded to `T_open * 16 B`, which `pack_fixed_btree_cover` enforces at `btree_ggm.rs:284-300`; rejecting `cov > T_open` at fixed `T_open` reveals zero challenge-dependent byte length).

---

## 3. Lean 4 Reflection Certificate Design (`L <= 2^20` Uniform Grid Optimality)

Goal: Certify via **pure Lean 4 kernel `decide`** (`0 native_decide`, `0 sorry`, `0 custom axioms`, strictly 1-arg structural recursion matching [SteinerKDefs.lean](../../phase6_frontier/h4_4_lean4/InkPoolProofs/SteinerKDefs.lean), [SteinerFPDefs.lean](../../phase6_frontier/h4_4_lean4/InkPoolProofs/SteinerFPDefs.lean), [SteinerV0A.lean](../../phase6_frontier/h4_4_lean4/InkPoolProofs/SteinerV0A.lean), and [TheoremP5_5A1.lean](../../phase6_frontier/h4_4_lean4/InkPoolProofs/TheoremP5_5A1.lean)) that across **every** uniform interleaved `(tau, K)` with `tau >= 1, K >= 1, tau * 2^K <= 2^20` and `w_grind = max(0, 128 + tau - tau * K) <= 25`, `sigBytesTCitH 21 tau tOpen >= 2,142` (and `>= 2,107` for `w = 16`), with `(tau=7, K=17, T=100)` attaining `2,142` (`2,107`).

Among all **523,941** admissible uniform `(tau, K)` pairs with `tau * 2^K <= 2^20` and `w_grind <= 25`, a 4-layer decomposition compresses the certificate to sub-megabyte size:

| Layer | Covered `tau` Range | Admissible Pairs | Mechanism & Verification Primitive | Certified Lower Bound (`w=21`) | Certificate Size / Ops |
|---|---|---:|---|---|---|
| **0. Arithmetic (`omega`)** | `tau <= 6` (`0`), `tau >= 30` (`523,750`) | **523,750** | `tau <= 6`: `K <= 17 => tau*(K-1) <= 96 < 103` (`w_g > 25`); `tau >= 30`: `52 + 70*30 = 2,152 > 2,142` | Inadmissible / `>= 2,152 B` | **0 bytes** (`omega`) |
| **1a. Existing `master_floors_L20`** | `14 <= tau <= 29` | **155** | Reuse [TheoremP5_5A1.lean](../../phase6_frontier/h4_4_lean4/InkPoolProofs/TheoremP5_5A1.lean) `master_floors_L20` (`certFU_19`, `z = 2/5`, `2^80` fixed-point) directly on `L <= 2^20` | `>= 2,152 B` (`tau=14, T>=70`) .. `2,978 B` | **0 new bytes** |
| **1b. Unrestricted `M` Row** | `tau = 13` (`K = 9..16`) | **8** | Add row `13` (`T <= 74`, `75` coeffs/tbl) to `certP_0..20`; apply `kCheckCombLeSimple` (`m <= 13`) | `T >= 75 => >= 2,162 B` | `<= 1,575` `Nat`s (`< 30 KB`) |
| **2. Interleaved `z = 1/2` Dyadic Chernoff** | `tau in {10, 11, 12}` | **18** | Single `128`-bit (`2^80`-scaled) entry per `Z/tauZ` cyclic orbit (`z=1/2` shift `>>> 1`, `fpDotS`-style mul-shift `(a*b + pow2_80 - 1) / pow2_80` for `h=1..16` + `<= 4` spine merges) | `>= 2,160 / 2,198 / 2,236 B` | `107 / 187 / 351` orbits/height (`~10,320` Nats) |
| **3a. `Aut(B_3)` Partition DP** | `tau = 8` (`K = 14..17`) | **4** | Sum `41` canonical `(r, c_int, weight)` entries (total `4,140`) convolved against existing `certP_14..17` in [SteinerCertData.lean](../../phase6_frontier/h4_4_lean4/InkPoolProofs/SteinerCertData.lean) | `>= 2,148 B` (`K=17, T=96`) | **41** tiny pairs + `4` checks |
| **3b. Cyclic Kronecker Exact/Refutation** | `tau in {7, 9}` | **6** | `Z/tauZ`-orbit `PolyTbl` in packed `kBase = 2^288` (`tau=7`, `19` orbits, `K=16,17`) and `kBase = 2^192` (`tau=9`, `59` orbits, `T <= 91`) + positive witness `2^{135} <= A_{7,17}(100)*2^{25}` | `tau=7: 2,142 B` (attained); `tau=9: >= 2,154 B` | `tau=7`: `~32k` Nats; `tau=9`: `~86k` Nats |

- **Kernel Efficiency Tricks (matching [SteinerV0A.lean](../../phase6_frontier/h4_4_lean4/InkPoolProofs/SteinerV0A.lean) & [SteinerVerify0.lean](../../phase6_frontier/h4_4_lean4/InkPoolProofs/SteinerVerify0.lean)):**
  1. Use `Nat.beq (x >>> 128) 0` for `2^128` limb bounds (`shiftRight128_beq_zero_eq` bridge theorem) and 1-arg `List.rec`/`Nat.rec` helpers (`fastBoundedPoly`, `fpCombS`-style tail accumulation) to prevent Lean kernel `WellFounded.fix` blowup.
  2. Split multi-height verification across small modules (`SteinerGrid7.lean`, `SteinerGrid8.lean`, `SteinerGrid9.lean`, `SteinerGrid10_12.lean`) so each `decide` call stays well under `maxHeartbeats 8000000` (`maxRecDepth 30000`).
  3. Notice `z = 1/2` (`tau = 10..12`) requires **zero arbitrary division** in the linear step (`(x + 1) >>> 1` upper-bound shift!) and eliminates polynomial degree dimension (`x 95` compression) while strictly certifying `>= 2,160 / 2,198 / 2,236 B > 2,142 B`.

---

## 4. Wave 2 Implementation Spec & Rust / Python Patch Checklist

### 4.1 Exact Wave 2 Parameter Profiles (All Respect `validate()` `b_chal_bits <= 136`)

Inspection of [axis5a_sign.rs](../../phase5_horizon/prototype/inkpool_v5_rs/src/axis5a_sign.rs) confirms `Axis5ASignParams::validate()` (`lines 113-140`) enforces `tau in 1..=16`, `t_open >= 1`, `w_grind <= 31`, `arity >= 2 && is_power_of_two`, `k in 1..=24`, and **`b_chal_bits() <= 136`** (`line 124`). Every schedule below passes `validate()` with **zero structural format changes** (`MQ2` `F2Mq`, `m_dim = n_dim = k_par = 168`, `PK = 53 B`, `SK = 149 B`, `arity = 2`):

| Profile Identifier | `engine` | `k_depths` | `L` (leaves) | `b` (`<=136`) | `w_g` | `T_open` | `Sig` (`w21 / 16`) | `W` (`10^6`) | `P[u32 exh]` (`exp(-2^32/W)`) | Peak RAM (`sign / ver`) | Est. Rust CT `4x / 8x` Sign (Ver `4x / 8x`) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`TCITH_COMPACT_OPT`** (cap fix) | `TcithSubfieldQs` | `[17^7]` | `917,504` | `119` | `16` | **`100`** | **`2,142 / 2,107`** | `33.01` | `2^{-187.73}` | `60.38 / 49.00 MiB` | `13.14 / 7.52 s` (`0.79 / 0.46 s`) |
| `MQ2_FLOORBREAKER` (Wave 1 ref) | `TcithSubfieldQs` | `[19^6]` | `3,145,728` | `114` | `20` | `103` | `2,120 / 2,090` | `24.16` | `2^{-256.50}` | `207.00 / 168.00 MiB` | `11.69 / 6.69 s` (`2.65 / 1.52 s`) |
| **`WAVE2_7X18_2110`** (Wave 2 target A) | `TcithSubfieldQs` | **`[18^7]`** | **`1,835,008`** | `126` | **`9`** | **`98`** | **`2,110 / 2,075`** | `30.97` | **`2^{-200.10}`*** | `120.75 / 98.00 MiB` | `13.14 / 7.53 s` (`1.56 / 0.90 s`) |
| **`WAVE2_6X20_2088`** (Wave 2 target B) | `TcithSubfieldQs` | **`[20^6]`** | **`6,291,456`** | `120` | **`14`** | **`101`** | **`2,088 / 2,058`** | `19.67` | **`2^{-314.97}`** (`<2^-256`) | `414.00 / 336.00 MiB` | `12.64 / 7.24 s` (`5.28 / 3.03 s`) |
| **`WAVE2_7X19_2094`** (Frontier `< 2.1 kB`, `L<=2^22` opt) | `TcithSubfieldQs` | **`[19^7]`** | `3,670,016` | `133` | **`2`** | **`97`** | **`2,094 / 2,059`** | `25.04` | `2^{-247.41}` | `241.50 / 196.00 MiB` | `12.46 / 7.14 s` (`3.09 / 1.78 s`) |
| **`WAVE2_MIXED7_2094`** (`L = 2^22` exact tie) | `TcithSubfieldQs` | `[20, 19^6]` | `4,194,304` | `134` | **`1`** | **`97`** | `2,094 / 2,059` | `27.83` | `2^{-222.68}` | `276.00 / 224.00 MiB` | `13.94 / 7.98 s` (`3.53 / 2.03 s`) |
| **`WAVE2_MIXED6_2104`** (`L = 2^22` `tau=6`) | `TcithSubfieldQs` | `[20^2, 19^4]` | `4,194,304` | `116` | `18` | `102` | `2,104 / 2,074` | `32.88` | `2^{-188.45}` | `276.00 / 224.00 MiB` | `15.83 / 9.06 s` (`3.53 / 2.02 s`) |
| **`WAVE2_6X21_2056`** (Global `L<=2^24` opt) | `TcithSubfieldQs` | **`[21^6]`** | `12,582,912` | `126` | **`8`** | **`99`** | **`2,056 / 2,026`** | `26.16` | `2^{-236.85}` | **`828.00 / 672.00 MiB`** | `20.33 / 11.64 s` (`10.54 / 6.04 s`) |
| **`WAVE2_MRG_6X19_2116`** (Hardened Merged) | `MergedBTreeVole` | `[19^6]` | `3,145,728` | `114` | `15` | `96` | **`2,116 / 2,086`** | `23.30` | **`2^{-265.93}`** (`<2^-256`) | `207.00 / 168.00 MiB` | `11.35 / 6.49 s` (`2.64 / 1.51 s`) |
| **`WAVE2_MRG_6X20_2084`** (Hardened Merged) | `MergedBTreeVole` | `[20^6]` | `6,291,456` | `120` | `9` | `94` | **`2,084 / 2,054`** | `29.84` | `2^{-207.65}` | `414.00 / 336.00 MiB` | `16.43 / 9.40 s` (`5.27 / 3.01 s`) |

*(\*Important 32-Bit Counter Exhaustion Check: Because [grind_pow_v5_4x](../../phase5_horizon/prototype/inkpool_v5_rs/src/axis5a_sign.rs#L751-L798) evaluates four separate nonces per batch (`nonce: u32` via `checked_add(4)`), the single-salt exhaustion probability across $2^{32}$ nonces is $(1 - 1/W)^{2^{32}} \le \exp(-2^{32}/W)$, so achieving $\exp(-2^{32}/W) < 2^{-256}$ in a single `salt16` pass requires `W <= 2^{32} / (256 * ln 2) = 24,209,759` (at the allowed budget ceiling $W = 2^{25}$, the single-salt bound is $\le 2^{-184.66}$). **`(6, 20, 101)` (`2^{-314.97}`)** and **`(6, 19, 96)` Merged (`2^{-265.93}`)** strictly satisfy `< 2^{-256}` natively; **`(7, 18, 98)` (`2^{-200.10}`)**, **`(7, 19, 97)` (`2^{-247.41}`)**, and **`(6, 21, 99)` (`2^{-236.85}`)** fall in `2^{-200}..2^{-248}` on a single `salt16`. Adding a `salt16` re-sample loop if `checked_add(4)` ever hits `None` eliminates panic aborts with zero impact on signature format (`0 B` overhead) and pushes failure rate below `2^{-400}`.)*

*(Reference hardware cross-check: Phase 5 Rust AVX2 measurements in [phase5_rust_ct_benchmarks.json](../../results/phase5_rust_ct_benchmarks.json) gave `TCitH-Compact` `917,504` leaves `Verify = 1.21 s` (`Sign = 1.67 s` at `W=2.00M`), and `FloorBreaker` `3.15M` leaves `Verify = 4.11 s` (`Sign = 9.23 s` at `W=24.16M`).)*

### 4.2 Exact Rust `Axis5ASignParams` Struct Definitions (`axis5a_sign.rs`)
```rust
/// Wave 2 Target A: Strictly beats FloorBreaker (2,110 B < 2,120 B) at 41.7% fewer leaves (1,835,008 vs 3,145,728)
pub const INKPOOL_V5_MQ2_WAVE2_7X18_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ2-Wave2-7x18-128",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168, n_dim: 168, r_rank: 0, k_par: 168,
    tau: 7,
    k_depths: [18, 18, 18, 18, 18, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 98,
    w_grind: 9,
    arity: 2,
};

/// Wave 2 Target B: Sub-2.09 KiB Unmerged (2,088 B, 6,291,456 leaves, single-u32 exh < 2^-314 < 2^-256)
pub const INKPOOL_V5_MQ2_WAVE2_6X20_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ2-Wave2-6x20-128",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168, n_dim: 168, r_rank: 0, k_par: 168,
    tau: 6,
    k_depths: [20, 20, 20, 20, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 101,
    w_grind: 14,
    arity: 2,
};

/// Wave 2 Frontier C: L <= 2^22 optimum (2,094 B, 3,670,016 leaves, w_grind = 2, fast PoW)
pub const INKPOOL_V5_MQ2_WAVE2_7X19_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ2-Wave2-7x19-128",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168, n_dim: 168, r_rank: 0, k_par: 168,
    tau: 7,
    k_depths: [19, 19, 19, 19, 19, 19, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 97,
    w_grind: 2,
    arity: 2,
};

/// Wave 2 Frontier D: Global L <= 2^24 Unmerged optimum (2,056 B, 12,582,912 leaves, w_grind = 8)
pub const INKPOOL_V5_MQ2_WAVE2_6X21_128: Axis5ASignParams = Axis5ASignParams {
    name: "InkPool-v5-MQ2-Wave2-6x21-128",
    engine: V5EngineKind::TcithSubfieldQs,
    mode: V5WitnessMode::F2Mq,
    m_dim: 168, n_dim: 168, r_rank: 0, k_par: 168,
    tau: 6,
    k_depths: [21, 21, 21, 21, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    t_open: 99,
    w_grind: 8,
    arity: 2,
};
```

### 4.3 Memory Architecture & Streaming Refactor (`69 * L` -> `< 200 KiB`)
Current code in [axis5a_sign.rs](../../phase5_horizon/prototype/inkpool_v5_rs/src/axis5a_sign.rs) and [btree_ggm.rs](../../phase5_horizon/prototype/inkpool_v5_rs/src/btree_ggm.rs):
- **`sign_tcith` (`axis5a_sign.rs:1478-1652`) & `sign_merged` (`lines 1688-1744`):** Already avoid allocating `u_all`, yet retain `tree: Vec<Seed16>` (`32 * L` B), `pos_to_rep` (`1 * L` B), `pos_to_vat` (`4 * L` B), and `coms_all: Vec<[u8; 32]>` (`32 * L` B) = **`69 * L` bytes** (`414.00 MiB` at `6.29M` leaves; `828.00 MiB` at `12.58M` leaves!). Crucially, `coms_all` is only indexed at the final step (`line 1648`) for the **`tau` punctured leaves**!
- **`verify_tcith` (`axis5a_sign.rs:1976-2090`) & `reconstruct_complete_btree_leaves` (`btree_ggm.rs:215-282`):** `verify_tcith` already chunk-streams commitments (`CHUNK = 256`), yet `reconstruct_complete_btree_leaves` allocates `has_punc` (`2 * L`), `tree` (`32 * L`), and `tree[n_leaves..].to_vec()` (`16 * L` transient overlap), plus `is_punc` (`L`) and `pos_to_rep/vat` (`5 * L`) = **`56 * L` bytes** (`336.00 MiB` at `6.29M`; `672.00 MiB` at `12.58M`). Python's `_expand_all_leaves_signer` (`axis5a_sig_design.py:1754`) additionally materializes `u_all` (`38 * L` B) + `coms_all` (`32 * L` + list ptrs).
- **Recommended Wave 2 Streaming Patch (zero signature byte change):**
  1. **Arithmetic `pos_to_rep` / `pos_to_vat` O(1) helper:** Replace `build_pos_maps()` (`5 * L` B) with inline `let e = if pos < n_lo * tau { pos % tau } else { hi_rep[(pos - n_lo * tau) % n_hi] }`.
  2. **Depth-First Chunked Subtree Streaming (Signer & Verifier):** Decompose the complete heap into `ceil(L / 256)` height-8 (at most `256`-leaf) subtrees (`<= 8 KiB` subtree scratch + `<= 8 KiB` commitment chunk absorbed sequentially into `com_xof`). After PoW grinding finishes (`gm.punctures`), re-derive ONLY the **`tau <= 7` punctured root-to-leaf paths** (`<= 147` SHAKE128 calls) for `extract_complete_btree_cover` and the `tau` punctured commitments `coms_all[pos_p]`—completely eliminating `tree` (`32 * L`) and `coms_all` (`32 * L`) and shrinking **both signing and verification RAM to `< 200 KiB`** even at `12.58M` leaves (`2,056 B`)!

### 4.4 Explicit Wave 2 Patch Checklist (`phase5_horizon` Target Files — Not Yet Applied in Track 7D)
1. [axis5a_sign.rs](../../phase5_horizon/prototype/inkpool_v5_rs/src/axis5a_sign.rs):
   - Add `INKPOOL_V5_MQ2_WAVE2_7X18_128` (`2,110 B`), `INKPOOL_V5_MQ2_WAVE2_6X20_128` (`2,088 B`), `INKPOOL_V5_MQ2_WAVE2_7X19_128` (`2,094 B`), and `INKPOOL_V5_MQ2_WAVE2_6X21_128` (`2,056 B`) after `INKPOOL_V5_MQ2_FLOORBREAKER_128` (`line 427`), and optionally tighten `INKPOOL_V5_TCITH_COMPACT_128` (`line 408`) `t_open: 106 -> 100` (`2,238 B -> 2,142 B`).
   - Optionally replace full `tree`/`coms_all` allocation in `sign_tcith` (`lines 1478-1650`) and `verify_tcith` (`lines 1976-2090`) with height-8 chunked subtree streaming (`< 200 KiB` RAM) and add `salt16` re-seed fallback in `grind_pow_v5_4x` (`line 795`) for panic-free `W ~ 31M`.
   - Extend `test_axis5a_all_three_toy_engines_and_turbo_sets()` (`lines 2712-2735`) to cover `WAVE2_7X18_128` and `WAVE2_6X20_128`.
2. [main.rs](../../phase5_horizon/prototype/inkpool_v5_rs/src/main.rs):
   - Import new `pub const` profiles (`lines 33-38`), add to `verify_scheme_parity` (`lines 470-482`), and benchmark in `a5a` (`lines 2335-2345`).
3. [axis5a_sig_design.py](../../phase5_horizon/analysis/axis5a_sig_design.py) & [phase5_python_ref.py](../../phase5_horizon/prototype/phase5_python_ref.py):
   - Define Python `Axis5ASignParams` counterparts (`axis5a_sig_design.py:1265`), register in `AXIS5A_ALL_SETS`, add parity generation (`phase5_python_ref.py:1015-1025`, `1818-1826`) and benchmark plan (`line 1968`), plus stream Python leaf commitments via `256`-leaf chunks (`axis5a_sig_design.py:1747-1770`) to eliminate `38 * L` `u_all` RAM (`478 MiB` at `12.58M` leaves).
