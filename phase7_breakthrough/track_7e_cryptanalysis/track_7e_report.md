# Track 7E Report: Independent Security Estimation & New-Assumption Cryptanalysis (OP 4)

**Deliverables & Modules (all verified via `python -B`, LF line endings):**
- [independent_estimators.py](independent_estimators.py) — Independent LWR (`APS15`/`ADPS16`/`MATZOV22`/Albrecht/BDD/Arora-Ge), Rank-v5 (`MaxMinors` & `Support-Minors` across $\omega \in \{2.0, 2.3715, 2.807\}$ + field/bit Wiedemann + bumped `DFR=0` parameter search), and Depth-Limited Quantum Witness (`FHK+17` / hybrid kernel+SM Grover / NIST `MAXDEPTH` / `Dinur21b`) estimators.
- [mixed_rsl_analysis.py](mixed_rsl_analysis.py) — `Mixed-RSL` (`Assumption 4.3`: Zero-column $E_2$, `BB21` algebraic RSL + live $\mathbb{F}_{2^{16}}$ toy recovery, partial-support folding, dual-block puncture) and $U_2 L U_1$ Grassmannian bias audit.
- [rain_cryptanalysis.py](rain_cryptanalysis.py) — Multi-scope `Rain256DM` (`Assumption 5.1`), `Sign-RT` (`Assumption 5.2`), `Rain128`, `RainJive256` (2-to-1), and `RainJive1024` (4-to-1) algebraic (`5m-1` ideal, live `Rain-Toy` multi-scope Macaulay, `LMOM23`), differential/linear trail, invariant-subspace/slide/`DescT`, and rebound/free-start cryptanalysis.
- [track_7e_estimates.json](track_7e_estimates.json) — Machine-verified aggregate estimates and kill-gate JSON.

---

## Executive Kill-Gate Summary

| Target / Assumption / Profile | Paper Claim | Independent Lowest Classical (bits) | Independent Lowest Quantum (bits) | Kill-Gate Verdict | Key Finding / Required Remediation |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Leg-1 LWR-v5** (`n=944, q=2^{17}, p=2^{14}, h=(299,87,25)`) | `166.44` Primal C, `151.26` Hybrid Dual C, `151.05` Q (`beta=570`) | `150.67` (`0.292*beta`) / `156.12` (MATZOV gate) / `147.67` (`n_bar_A=8` 1-of-8 col) | `139.39` Plain Dual (`136.39` 1-of-8), `144.16` QRAM-free Dual Hyb, `151.05` uSVP (`0.265*beta`), `133.56` QAE-QRAM Dual Hyb (`130.56` 1-of-8) | **`HOLD`** | Exact `S_h` (`2^{1763.47}`) and discrete rounding (`sigma_e=2.291288`) hold `>=147.67b` C (1-of-8) and `>=136.39b` QRAM-free Q (`133.56b` / `130.56b` 1-of-8 even under QAE-QRAM). |
| **Leg-2 `Rank-Bal`** (`m=151, n=43, k=44, d=(8,8,10), L=(10,15)`) | `151.07` C, `128.71` Q (`+0.71b` margin) | `145.19` (`ZeroE2 s2=3 WeakCT`), `151.07` (`Alice`) | `128.71` (`Alice` `Q_WiedFull_bit`), `125.09` (`ZeroE2_s3_WeakCT`), `127.30` (`Alice` `Q_Dense_w2.3715_bit`), `121.47` (`Alice` `Q_WiedFull_field`), `113.51` (`w=2.0` opt.) | **`PARAMETER_BUMP_REQUIRED`** | `0.71b` margin breaks under: (i) field-ops (`121.47b`), (ii) `w=2.3715` (`127.30b`), (iii) `ZeroE2_s3_WeakCT` (`125.09b`). **`Lane4`-compatible (`t<=83`): `Rank-Bal-Lane4-Bump`** `m=173, n=44, k=51, d=(9,8,11), L=(8,21)`: `Alice` `(173,95,44,9)` `164.83 C / 141.77 Q_WiedFull_bit / 141.66 w2.3715 / 134.34 field` (`126.27 bit / 118.84 field` `w=2.0` opt. sensitivity); Mixed-RSL `ZeroE2_s1=153.58`, `ZeroE2_s3` `147.44` cond. Weak-CT vs `153.63` Time/Adv (`sum=32,470 B`, `DFR=0`); `Lane8`: `BumpB`. |
| **Leg-2 `Rank-CompactPK`** (`m=173, n=35, k=40, d=(9,8,11), L=(7,24)`) | `>128b` Q | `165.14` (`Alice`), `168.44` (`ZeroE2_s3_WeakCT`) | `133.39` (`Alice` `Q_WiedFull_bit`), `130.54` (`ZeroE2_s3_WeakCT` `w=2.3715`), `126.55` (`Alice` `Q_Dense_w2.3715_bit`), `125.96` (`Alice` `field`) | **`MARGINAL_HOLD_BITOPS_BUMP_RECOMMENDED`** | Holds `>=133.39b` on `Q_WiedFull_bit` (`130.54b` on `ZeroE2_s3_WeakCT` `w=2.3715`), drops to `126.55b` (`w=2.3715` `Alice`) and `125.96b` (`field` `Alice`). Bump: `Rank-CompactPK-Bump` (`m=181, n=37, k=42`) or `BumpF` (`m=191, t=93`). |
| **Leg-2 `Rank-StdE2`** (`m=173, n=38, k=45, d=(9,8,-), L=(7,24)`) | `>128b` Q | `149.51` (`CoupledUV` `C_WiedFull_bit`), `156.05` (`Alice`) | `130.04` (`CoupledUV` `Q_WiedFull_bit`), `128.08` (`w=2.3715_bit`), `122.60` (`Q_WiedFull_field`) | **`MARGINAL_HOLD_BITOPS_BUMP_RECOMMENDED`** | Passes `128b` on both `Q_WiedFull_bit` (`130.04b`) and `w=2.3715_bit` (`128.08b`), drops to `122.60b` in pure field-ops. Bump option: `BumpF` (`m=193, n=44, k=51, d=(9,9,-)`: `137.85b / 137.75b / 130.26b` field). |
| **`Mixed-RSL` (`Assump. 4.3`) & `U2LU1` `D_d`** | `L_A <= d_2`, `D_d ~ Gr(d,m)` | `>=147.10b` (`Rank-Bal`), `>=158.48b` (`CompactPK`), `>=189.62b` (`Lane4`) | `>=129.11b` (`Time/Adv` folding on `Rank-Bal`), `>=153.58b` (`Lane4` `s2=1`), `>=153.63b` (`Lane4` `s2=3` `Time/Adv`, `147.44b` cond. Weak-CT) | **`HOLD_CONDITIONALLY_WITH_BUMPED_D`** | Live BB21 verified `5/5` on $\mathbb{F}_{2^{16}}$ toy, production `L_B < s_2 d_2 + 1` blocks zero-guess BB21; `Lane4` `ZeroE2_s1=153.58b` (`mu=2^{13}`) & `s2=3` `147.44b` cond. Weak-CT (`153.63b` `Time/Adv`, `mu=2^{-6.193}`); `U2LU1` TVD decays (`0.029 -> 0.015`). |
| **Witness `F_2-MQ` (`n=m=168`)** | `129.62b` `Dinur21b` (`48n`), `2^84` bare Grover | `129.62` (`48n`), `128.03` (`16n`), `124.03` (`n`), `116.64` (`1`), **`128.00` Crossbred** | **`90.64` (`FHK+17` `w=2.3715` unbounded)**, `110.34` (`MAXDEPTH=2^64`), `134.34` (`MAXDEPTH=2^40`) | **`FRAGILE_HOLD_DINUR_UNBOUNDED_Q_BREACH`** | `+1.62b` classical margin relies wholly on `Dinur21b` `48n` prefactor (Crossbred gives `128.00b`); `FHK+17` exceeds JNRV20 Table 13(a) `AES-128` across `2^40/2^64/2^96` (`+17.24/+17.24/+7.22b`). |
| **Witness `F_16-MQ` (`n=m=52`)** | `132.27b` XL, `2^104` bare Grover | `134.27` (`Wiedemann`), `137.29` (`w=2.3715`) | `95.97` (unbounded `w=2.3715`), `100.83` (`MAXDEPTH=2^64`), `124.83` (`MAXDEPTH=2^40`) | **`HOLD_AGAINST_AES128_CAT1`** | Beats `128b` classical and beats JNRV20 Table 13(a) `AES-128` Cat-1 across all NIST `MAXDEPTH` regimes (`124.83` vs `117.10` at `2^40`; `100.83` vs `93.10` at `2^64`; `95.97` vs `83.42` at `2^96`). |
| **Witness `F_4-MinRank` (`25x25, r=3, 141`) / `MR4-v7` (`28x28, r=3, 159`)** | `132.00b` SM, `2^66` bare Grover | `25x25`: `133.22` (`Strassen`) / `134.89` (`Wied`); **`28x28`: `151.22` (`Strassen`) / `152.89` (`Wied`)** | `25x25`: **`76.88 / 80.68 / 104.68`**; **`28x28`: `85.88 / 98.68 / 122.68`** | **`25x25: PARAMETER_BUMP_REQUIRED` -> `28x28: HOLD_EXCEEDS_JNRV20`** | Under primary JNRV20 Table 13(a) `AES-128` `[117.10, 93.10, 83.42]`, `25x25` falls **`-12.42b` below** at `2^40, 2^64` (`-6.54b` at `2^96`); Option A **`28x28, r=3, k=159`** (`MR4-v7-Cat1-Turbo`) exceeds JNRV20 Table 13(a) by **`+5.58 / +5.58 / +2.46b`**. |
| **`Rain256DM` (`Assump. 5.1`) & `Sign-RT` (`Assump. 5.2`)** | `256b` PRF / `128b` EUF-CMA | `>=128b` (`Rain128`), `>=256b` (`Rain256DM`) | `>=64b` (`Rain128` Grover), `>=128b` (`Rain256DM` Grover) | **`HOLD`** | `Q>1` multi-scope queries degrade deg-2/3 Macaulay fill (`~1/Q`); `5m-1` ideal complete for `m=6,8` (`m=4` rank `19/21`, codim `2`); `M_0, M_1, M_2` break subfield invariance & slide; `Rain256DM` `B_lane=2` (`1->1->1`, 3 active S-boxes) has independent-round single-trail EDP weight `2^-378` (not whole-function DP). |
| **`RainJive256` & `RainJive1024`** | `128b` Coll / `256b` Pre | `128.00b` Coll / `256.00b` Pre | `102.40b` CNS Coll (no QRAM) / `85.33b` BHT (`2^{85.33}` QRAM) / `128.00b` Pre | **`HOLD`** | 3-round active S-box mins: `5` (single-trail EDP `2^-630`, `RJ256`) and `9` (single-trail EDP `2^-1134`, `RJ1024`); 3-round rebound blocked (`0` free `S_1` bits holding `S_0` constant). |

---

## 1. Obligation 1 — Leg-1 LWR (`n=944, q=2^{17}, p=2^{14}, s=8, h=(299,87,25)`)

### 1.1 Exact `S_h` Distribution & Discrete Uniform Rounding Sensitivity
- **Exact fixed-histogram cardinality (`S_h` with `h_0=533, h_1=299, h_2=87, h_3=25`, `H=548`):**
  $$\log_2 |S_h| = \log_2 \binom{944}{533,\,299,\,87,\,25} + 411 = 1763.4695\text{ bits}$$
  versus i.i.d. coordinate entropy $n \cdot H_{\text{coord}} = 944 \times 1.882094 = 1776.6965$ bits (**exact histogram gap = `13.2270` bits** across full `n=944`, leaving per-coordinate standard deviation $\sigma_s = \sqrt{872/944} = 0.961108$).
- **Exact discrete uniform rounding noise on `[0, 7]` (`s=8`):**
  $\sigma_e = \sqrt{(8^2 - 1)/12} = \sqrt{63/12} = 2.291288$ (vs continuous control $8/\sqrt{12} = 2.309401$). Both exact discrete and continuous `sigma_e` yield the identical Primal uSVP blocksize $\beta = 570$ (`m_opt = 820`)! Removing the Kannan embedding normalization $\nu = \sigma_e$ (`nu = 1`) also leaves $\beta = 570$.

### 1.2 Independent Estimator Comparison (`m = n = 944` vs `m = 2n = 1888`)
Notice `m_opt <= 916 < n = 944` across all primal/dual/hybrid regimes, so expanding `m` from `n=944` to `2n=1888` produces **identical** optimal attack scores (`0.00` bit difference):

| Attack Model | $\beta$ | Classical `0.292*beta` (bits) | Classical MATZOV Gate `0.292*b4f+16.4` | Quantum `Q_0.265` (bits) | Other Quantum (`0.257` / `0.2075`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Primal uSVP** (`04_kems.tex`: `166.44 C, 151.05 Q`) | `570` | **`166.44`** | `182.84` | **`151.05`** | `146.49` (`0.257`), `118.27` (`0.2075` opt.) |
| **Primal BDD (`eta`-BDD)** | `568` (`eta=571`) | `167.36` | — | `151.97` | — |
| **Primal BDD (pure Babai)** | `791` | `252.02` | — | — | — |
| **Primal Hybrid (MITM + Babai)** | `594` (`k_g=184`) | `186.73` | — | `167.33` | `163.75` (`0.257`) |
| **Plain Dual** | `566` (`b=520`) | `165.63` | `169.99` | **`139.39`** | — |
| **Albrecht Dual Hybrid (typical)** (`04_kems.tex`: `151.26 C`) | `516` (`k_g=76`) C / `504` (`k_g=44`) QAE | **`150.67`** | `156.12` | **`144.16` (QRAM-free)** / **`133.56` (QAE-QRAM)** | QAE `0.5*h_s2 + 0.5*log2_nvec = 133.47`, `D=2^{184.13}` |
| **Albrecht Dual Hybrid (exact hypergeom zero-drop)** | `560` (`k_g=8`, `drop=6.63`) | `171.15` | — | `141.12` | No QRAM table needed |
| **MATZOV22 FFT Dual Hybrid** | `536` (`k_fft=32, k_enum=16`) | `156.57` | `160.25` | — | `log2_D = 111.28` |
| **Arora-Ge (`s=8` poly)** | — | `2^{63.82}` eqs needed; `7552 << 2^{63.82}` (infeasible) | — | — | — |

### 1.3 Multi-Column `n_bar_A in {4, 6, 8}` Impact
Because `PK = (seed_A, B = round(A*S))` reuses `A` across `n_bar_A` secret columns `S[:, 0..n_bar_A-1]`, breaking **any 1 of `n_bar_A` independent LWR instances** breaks IND-CPA (`n_bar_A`-target advantage shift of `log2(n_bar_A)` bits = `2.000 b`, `2.585 b`, `3.000 b` for `n_bar_A in {4, 6, 8}`):
- Effective 1-column Classical (`0.292*beta`): `148.67 b` (`n_bar_A=4`), `148.09 b` (`n_bar_A=6`), `147.67 b` (`n_bar_A=8`).
- Effective 1-column QRAM-free Quantum (`Plain Dual` `0.265*beta`): `137.39 b` (`4`), `136.81 b` (`6`), `136.39 b` (`8`).
- **All models exceed `128 b`:** Even under QAE-QRAM Dual Hybrid (`133.56 b`, shifted to `131.56 / 130.98 / 130.56` bits for 1-of-`{4,6,8}` column distinguisher), and under QRAM-free models (`>= 136.39 b` Plain Dual 1-of-8), LWR-v5 **HOLDS**.

---

## 2. Obligation 2 — Leg-2 Rank-v5 (`Assumption 4.3` & `U_2 L U_1` Margin Audit)

### 2.1 Support-Minors (`b >= 1`) vs MaxMinors (`b = 0`) & Cost-Model Sensitivity Audit
Our independent estimator separates **dense MaxMinors (`b = 0`)** (`O(C(N', r)^\omega)` over `m*C(p_ext, r)` equations) from **sparse Support-Minors (`b >= 1`)** (`(r+1)(k'+1)` nonzero entries per row, solved via Block Wiedemann `3*(r+1)*(k'+1)*M^2` or dense `omega in {2.0, 2.3715, 2.807}`). Auditing `Rank-Bal` (`0.71 b` quantum margin claimed at `128.71 b`) exposes **four critical sensitivities**:

| Profile (Bottleneck Instance) | `C_WiedFull_bit` | `Q_WiedFull_bit` (`+log2(m)`) | `Q_WiedFull_field` (no `log2(m)`) | `Q_Dense_w2.3715_bit` | `Q_Dense_w2.0_bit` | `Q_MaxMinors_w2.3715` (field / bit) | `Q_WiedMb_bit` | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`Rank-Bal`** (`Alice`: `m=151, N=87, K=43, r=8`) | `151.07` | **`128.71`** (`a=8, b=1`) | **`121.47`** (`-6.53 b`) | **`127.30`** (`-0.70 b`) | `113.51` | `121.32` / `128.56` | `123.43` | **FAIL (`<128` in 4 models!)** |
| **`Rank-Bal`** (`ZeroE2_s3_WeakCT`: `mu=2^-8.09`, `K=41, r=8`) | **`145.19`** | **`125.09`** (`-2.91 b`) | **`117.85`** | **`124.14`** | `110.05` | `117.73` / `124.97` | `120.06` | **FAIL (`Time/Adv`=`133.18`)** |
| **`Rank-CompactPK`** (`Alice`: `m=173, N=75, K=40, r=9`) | `165.14` (`Alice`) | **`133.39`** (`Alice`), `131.68` (`s3`) | **`125.96`** (`Alice`), `124.24` (`s3`) | **`126.55`** (`Alice`, `-1.45 b`) | `114.23` (`Alice` opt.) | `127.25` / `134.68` | `123.89` | **MARGINAL (`<128` w=2.3715/field)** |
| **`Rank-StdE2`** (`CoupledUV`: `m=173, N=90, K=45, r=8`) | `149.51` | `130.04` | **`122.60`** | `128.08` (`+0.08 b`) | `114.36` | `122.42` / `129.86` | `124.36` | **MARGINAL (`<128` field/WiedMb)** |

**Why `04_kems.tex` obtained `128.71 b` on `Rank-Bal`:** That figure is **exact** for Support-Minors (`a=8, b=1, log2_Mfull=39.77`) under `Q_WiedFull_bit` (`0.5*64 + log2(972) + 2*39.77 + log2(151) = 128.71`), but vanishes if any of the following hold:
1. Matrix ops are counted in $\mathbb{F}_{2^m}$ field ops (`121.47 b`), or `M_b` elimination reduces column count (`123.43 b`);
2. Strassen/CW dense linear algebra with $\omega = 2.3715$ is used at `a=8, b=1` (`127.30 b`) or `b=0` MaxMinors at `a=10` (`121.32 b` field / `128.56 b` bit);
3. Single weak ciphertexts (`mu = 2^{-8.093}`) at `s_2=3` are solved per instance without amortizing `-log2(mu)` (`125.09 b`; `Time/Adv = 133.18 b`).

### 2.2 Concrete Bumped Rank-v5 Candidates (`DFR = 0` & Prime `m >= N_Gab + 1` Verified)
All candidates below satisfy `d_A * d_B + d_2 <= floor((N_Gab - 2)/2)`, prime `m >= N_Gab + 1`, `k > n`, and `L_A <= d_2` (`0` BlockMM eqs). Note that the current constant-time 256-slot SIMD `Lane4` Gabidulin decoder (`gabidulin_bitsliced_ct.rs:444-454`) enforces non-overlap `2*k_g + 3*t_Gab < 256` (`t_Gab <= 83`, `N_Gab <= 168`); candidates with `t_Gab > 83` require expanding to a 512-slot `Lane8` decoder:

| Bumped Candidate | $(m, n, k)$ | $d=(d_A,d_B,d_2)$ | $L=(L_A,L_B)$ | $N_{\text{Gab}}, t_{\text{Gab}}, r_{\max}$ | Gabidulin SIMD | PK / CT / Sum (Bytes) | `min Q_WiedFull_bit` | `min Q_Dense_w2.3715_bit` | `min Q_WiedFull_field` | `min C_WiedFull_bit` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`Rank-Bal-Lane4-Bump`** *(Recommended Drop-in `Lane4`)* | `(173, 44, 51)` | `(9, 8, 11)` | `(8, 21)` | `168, 83, 83` | **`Lane4` (`<=83`)** | `8,855 / 23,615 / 32,470` | **`141.77`** (`Alice`) | **`141.66`** (`Alice`) | **`134.34`** (`Alice`) | `164.83` (`Alice`) |

*(Explicit breakdown for `Rank-Bal-Lane4-Bump`: **Alice PK** `(173, 95, 44, 9)` = `164.83 C / 141.77 Q_WiedFull_bit / 141.66 Q_Dense_w2.3715_bit / 134.34 Q_WiedFull_field`, with optimistic $\omega=2.0$ sensitivity `126.27 bit / 118.84 field`; **Mixed-RSL `ZeroE2_s1`** (`expected_sols_per_S = 1024.0 >= 1`, `2^{11}` random trials without double-counting multiplicity) = `153.58` `Q_Dense_w2.3715_bit` / `155.54` `Q_WiedFull_bit`; **`ZeroE2_s3`** (`mu = 2^{-6.193} < 1`, `expected_sols_per_S = 2.44e-4`) = `147.44` conditional single-weak-CT vs **`153.63`** probability-adjusted `Time/Adv` dense-bit.)*
| **`Rank-Bal-BumpA`** | `(167, 48, 49)` | `(8, 8, 11)` | `(10, 16)` | `160, 79, 75` | **`Lane4` (`<=83`)** | `10,261 / 19,372 / 29,633` | `128.66` | `127.70` | `121.28` | `147.09` |
| **`Rank-Bal-BumpB`** | `(179, 44, 51)` | `(9, 8, 12)` | `(10, 17)` | `170, 84, 84` | `Lane8` (`t=84`) | `11,444 / 20,541 / 31,985` | `141.50` | `136.12` | `134.02` | `162.16` |
| **`Rank-Bal-BumpD`** *(High-margin)* | `(191, 47, 48)` | `(9, 9, 11)` | `(10, 19)` | `190, 94, 92` | `Lane8` (`t=94`) | `11,492 / 25,858 / 37,350` | `162.22` | `152.94` | `154.64` | `207.71` |
| **`Rank-CompactPK-Bump`** | `(181, 37, 42)` | `(9, 8, 11)` | `(7, 24)` | `168, 83, 83` | **`Lane4` (`<=83`)** | `6,684 / 23,892 / 30,576` | `135.36` | `132.08` | `127.86` | `165.11` |
| **`Rank-CompactPK-BumpF`** *(Field-safe)* | `(191, 40, 45)` | `(9, 9, 11)` | `(7, 27)` | `189, 93, 92` | `Lane8` (`t=93`) | `7,553 / 30,298 / 37,851` | **`138.08`** | **`137.52`** | **`130.50`** | `168.20` |
| **`Rank-StdE2-Bump`** | `(181, 42, 49)` | `(9, 8, -)` | `(7, 24)` | `168, 83, 80` | **`Lane4` (`<=83`)** | `7,793 / 26,607 / 34,400` | `129.15` | `128.90` | `121.65` | `157.79` |
| **`Rank-StdE2-BumpF`** *(Field-safe)* | `(193, 44, 51)` | `(9, 9, -)` | `(7, 27)` | `189, 93, 90` | `Lane8` (`t=93`) | `8,645 / 33,221 / 41,866` | **`137.85`** | **`137.75`** | **`130.26`** | `156.64` |

### 2.3 Deep `Mixed-RSL` (`Assumption 4.3`) & `U_2 L U_1` Audit
1. **Zero-column linear-combination attacks ($w E_2 = 0$ on $s_2 \in \{1..4\}$), branching strictly on unclamped `expected_sols_per_S` and `mu` (without double-counting multiplicity when `expected_sols_per_S >= 1`):**
   - On `Rank-Bal`: `s2=1` (`expected_sols_per_S = 32 >= 1`, `mu = 2^{8.322}`) gives `133.71b Q_WiedFull_bit / 132.30b dense-bit / 161.07b C`; `s2=2` (`expected_sols_per_S = 2^{-5} < 1`, `mu = 2^{0.492} >= 1`) gives `131.43b Q / 156.05b C`; `s2=3` (`mu = 2^{-8.093}`) gives `125.09b Q_WiedFull_bit` (`124.14b` dense-bit) cond. Weak-CT / `133.18b` (`132.24b` dense) Time/Adv (`145.19b` cond. C); `s2=4` (`mu = 2^{-17.286}`) gives `118.18b Q_WiedFull_bit` cond. Weak-CT (`Time/Adv = 135.46b Q_WiedFull_bit`).
   - On `Rank-CompactPK`: `s2=1` (`expected_sols_per_S = 8192 >= 1`, `mu = 2^{15.81}`) gives `136.88b Q_WiedFull_bit` (`135.39b` dense-bit, `181.49b C`); `s2=3` (`mu = 2^{-3.871}`) gives `131.68b Q_WiedFull_bit` (`130.54b` dense-bit) cond. / `135.55b` (`134.41b` dense) Time/Adv.
   - On `Rank-Bal-Lane4`: `s2=1` (`expected_sols_per_S = 1024 >= 1`, `mu = 2^{13.0}`) gives **`153.58b` `Q_Dense_w2.3715_bit` (`155.54b` `Q_WiedFull_bit`, `200.51b C`)**; `s2=2` (`expected_sols_per_S = 0.5 < 1 <= mu = 2^{3.81}`) gives `152.17b` `Q_Dense_w2.3715_bit`; `s2=3` (`mu = 2^{-6.193} < 1`) gives **`147.44b` conditional single-weak-CT** vs **`153.63b` Time/Adv** dense-bit (`148.81b` / `155.01b` `Q_WiedFull_bit`).
2. **BB21 Algebraic RSL (unknown $w \in \mathbb{F}_2^{\ell_{\text{eff}}}$):**
   - **Live toy exploit verified (`5/5` exact `F_B` recoveries):** On toy `[9, 5]_{2^{16}}` (`d_B=2, d_2=2, L_A=2, L_B=4, s_2=1, l_eff=3`), our live F_2 kernel solver on `108` Plucker variables (`160` equations, rank `104`, nullity `4`) recovered exact `F_B` in `5/5` trials.
   - **Production security:** Because `L_B < s_2 d_2 + 1` whenever `s_2 >= 2` (`15 < 21` on `Rank-Bal`, `24 < 34` on `CompactPK`), an attacker must guess `s_2 d_2 + 1 - L_B` bits (`16` bits at `s2=3` for `Rank-Bal`, `10` bits at `s2=3` for `CompactPK`) AND multiply Macaulay dimension by `l_eff`, costing **`129.95b Q / 147.10b C`** (`Rank-Bal`) and **`131.28b Q / 158.48b C`** (`Rank-CompactPK`).
3. **Partial-Support Folding (`dim(w E_{2,S}) <= r_2`) & Dual-Block Puncture (`s_2` kept `V`-cols):**
   - Best `FoldA` (`s2=7, r2=3` on `Rank-Bal`, `Time/Adv` quantum): `129.11b Q` (raw single weak-CT `124.54b` on `2^{-4.57}` fraction); `CompactPK`: `133.61b Q`. Keeping `r_2` coords in `FoldB` exceeds `162b Q`.
   - Dual-Block Puncture (`KeepV_s2`): adding any $s_2 \ge 1$ columns of `V` strictly jumps rank $d_B \to d_B + s_2$, pushing `Q_WiedFull_bit` from `135.97` (`s2=0`) to `167.36` (`s2=1`), ..., `396.0` (`s2=10`) on `Rank-Bal`.
4. **Empirical `U_2 L U_1` Grassmannian Audit:**
   - Exact exhaustive `m=4, d=1`: all `15` subspaces hit, `TVD = 0.029167`, `max/unif = 1.0547`, `Pr[1 in F] = 0.070312` vs `0.066667`.
   - Exact exhaustive `m=4, d=2`: all `35` subspaces hit, `TVD = 0.027232`, `Pr[1 in F] = 0.203125` vs `0.200000`.
   - Monte Carlo (`300k`) `m=5, d=2`: all `155` subspaces hit, `TVD = 0.014862` (strict `2^{-m}` decay).
   - Medium `m in {16, 19, 23, 31}` (`20,000` samples each): `piv0` (`0.30225 / 0.30625 / 0.29525 / 0.29525` vs exact uniform `0.30769 / 0.30763 / 0.29801 / 0.28992`), `row0_bit0` (`0.5029..0.4964`), `mean_min_weight` (`4.547, 5.718, 6.620, 7.787` vs uniform `4.550, 5.721, 6.598, 7.787`), and full product rank `dim(F_A * F_B) = d^2` (`435/500` vs `445/500` at `m=19`; `498/500` vs `494/500` at `m=23`; **`500/500` vs `500/500` at `m=31`**) reveal **no structural bias or rank-support collapse**.

---

## 3. Obligation 3 — Depth-Limited Quantum Witness Cost (`FHK+17` & NIST `MAXDEPTH`) & `Dinur21b` Sensitivity

### 3.1 Classical Sensitivity of `F_2-MQ` (`n=m=168`)
- `Dinur21b` (`0.6943*n + log2(factor)`): `1` (`116.64 b`), `n` (`124.03 b`), `16n` (`128.03 b`), **`48n` (`03_signatures.tex`: `129.62 b`)**, `n^2` (`131.43 b`), `48n^2` (`137.01 b`); `Dinur21a`: `150.02 b`.
- **Crossbred (`D=4, d=3, k=81`):** **`128.00 b`** (`c_pre=57.55`, `0.00 b` margin over `128`). Thus the `+1.62 b` margin rests solely on Dinur21b's unverified `48n` constant.

### 3.2 `FHK+17` Grover-XL & NIST `MAXDEPTH` Gate-Cost vs Primary-Source JNRV20 `AES-128` Cat-1 Benchmark
Total quantum gates for the MQ/MinRank attacks are computed under sequential Grover parallelization (`MAXDEPTH = D_max` splits into $P = \lceil (D_{\text{seq}} / D_{\max})^2 \rceil$ parallel instances, costing $G_{\text{tot}} = P \cdot G_{\text{oracle}} \cdot (N_{\text{iter}} / \sqrt{P}) = \sqrt{P} \cdot N_{\text{iter}} \cdot G_{\text{oracle}}$), compared against the primary-source **JNRV20 (`arXiv:1910.01700`, Table 13(a)) AES-128 full G-cost** (`1.07 * 2^{117} -> 117.10` b at `2^{40}`, `1.07 * 2^{93} -> 93.10` b at `2^{64}`, `1.34 * 2^{83} -> 83.42` b at `2^{96}` and `unbounded`), with finite `analyze_f4_minrank` search over `pure_kernel_search`, `kernel_lin_elim`, `kernel_plus_ksub_guess`, and `hybrid_kernel_support_minors` (`wp in [r+1..m]`, `orientations in {(wp, n), (n, wp)}`, `np_c in {ne, max(r+2, ne-2), r+2}`, `a in 0..min(k_sub, 20)`, `b in 1..min(r+1, 4)`):

| Problem Instance | Classical Best | Quantum Unbounded (Depth / Gates) | `MAXDEPTH = 2^96` (Gates) | `MAXDEPTH = 2^64` (Gates) | `MAXDEPTH = 2^40` (Gates) | Verdict vs JNRV20 Table 13(a) `AES-128` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`AES-128` Cat-1 Ref** (`JNRV20 Table 13(a) full G-cost`) | `128.00` | `83.42` (`1.34*2^{83}`) | **`83.42`** | **`93.10`** (`1.07*2^{93}`) | **`117.10`** (`1.07*2^{117}`) | Primary-Source Baseline |
| **`F_2-MQ` (`168x168`)** | `128.00` (Crossbred) / `129.62` (Dinur `48n`) | Pure Grover `92.04` / `104.84`; **`FHK+17 w=2.3715` `85.15` / `90.64`** (`Wied` `94.74`) | `90.64` (`w=2.3715`) / `94.74` (`Wied`) | **`110.34`** (`w=2.3715`) / `119.47` (`Wied`) | **`134.34`** (`w=2.3715`) / `143.47` (`Wied`) | Beats JNRV20 at `2^40, 2^64, 2^96` (`+17.24/+17.24/+7.22b`); `90.64b` unbounded (`w=2.3715`) |
| **`F_16-MQ` (`52x52`)** | `134.27` (`Wied` XL) | Pure `111.35` / `123.78`; **`FHK+17 w=2.3715` `75.28` / `95.97`** (`Wied` `99.93`) | `95.97` (`w=2.3715`) / `99.93` (`Wied`) | **`100.83`** (`w=2.3715`) / `107.46` (`Wied`) | **`124.83`** (`w=2.3715`) / `131.46` (`Wied`) | **Exceeds JNRV20 `AES-128` across ALL `MAXDEPTH` regimes (`+7.73 / +7.73 / +12.55b`)** |
| **`F_4-MinRank` (`25x25, r=3, 141`)** | `133.22` (`Strassen`) / `134.89` (`Wied`) | Pure Ker `70.30` / `80.58`; **Hybrid SM (`wp=6, a=8, b=1`) `71.14` / `76.88`** | **`76.88`** (`80.58` Ker) | **`80.68`** (`86.88` Ker) | **`104.68`** (`110.88` Ker) | **FAILS Cat-1 equivalence (`-12.42b` below JNRV20 at `2^40, 2^64`; `-6.54b` at `2^96`)** |
| **`MR4-v7-Cat1-Turbo` (`28x28, r=3, 159`)** *(Option A)* | `151.22` (`Strassen`) / `152.89` (`Wied`) | **Hybrid SM `85.88`** | **`85.88`** (`+2.46b`) | **`98.68`** (`+5.58b`) | **`122.68`** (`+5.58b`) | **HOLDS: Exceeds JNRV20 `AES-128` Table 13(a) at ALL depths (`+5.58 / +5.58 / +2.46b`)** |

**Key Audit Finding:** For baseline `F_4-MinRank` (`25x25, r=3, k=141`), hybrid kernel+SM Grover drops to `104.68 b` at `MAXDEPTH=2^40`, `80.68 b` at `MAXDEPTH=2^64`, and `76.88 b` at `MAXDEPTH=2^96` — **12.42 bits below JNRV20 Table 13(a)'s `AES-128` G-cost benchmark** (`117.10 b` and `93.10 b`; `-6.54 b` below `83.42 b` at `2^96`). Bumping `MR4-v7-Cat1-Turbo` under **Option A** to **`(28x28, r=3, k=159)`** (`72 B PK`, `3,000 B Sig`) raises classical complexity to **`151.22 b` (`Strassen`) / `152.89 b` (`Wied`)** and quantum MAXDEPTH G-cost to **`[122.68, 98.68, 85.88]`**, clearing JNRV20 Table 13(a) by **`+5.58 / +5.58 / +2.46` bits** across all three depth bounds!

---

## 4. Obligation 4 — Multi-Scope `Rain256DM` (`Assumption 5.1`), `Sign-RT` (`Assumption 5.2`), and `RainJive`

### 4.1 Algebraic / Gröbner / `LMOM23` Multi-Scope Queries (`4(a)`)
1. **Exact `5m-1` Quadratic Ideal Verification:** Using `(4m)` Frobenius-bilinear equations (`x^2 y = x, x y^2 = y, x^4 y = x^3, x y^4 = y^3`) + `(m-1)` zero-upper-bits `[x*y]_{1..m-1} = 0` (`x*y in {0, 1}`):
   - Over `GF(2^4)`: `19` eqs (`explicit_gf2_rank = 19`, `max_theoretical_deg2_nullity = 21`, codimension `2` in the full quadratic relation space, `captures_full_deg2_ideal: false`), `0/16` evaluation failures.
   - Over `GF(2^6)`: `29 = 5*6-1` eqs, `rank = 29 == max_theoretical_deg2_nullity` (`captures_full_deg2_ideal: true`), `0/64` evaluation failures.
   - Over `GF(2^8)`: `39 = 5*8-1` eqs, `rank = 39 == max_theoretical_deg2_nullity` (`captures_full_deg2_ideal: true`), `0/256` evaluation failures.
2. **Live `3`-Round `Rain-Toy` (`m=4, l=1`) Multi-Scope Macaulay Matrix Test:**
   Querying `Q in {1, 2, 3}` distinct tweaks `t(scope)` over the SAME secret key `k` yields:
   - `Q = 1`: `12` vars, `D=2` rank `57 / 79` (**fill = `0.7215`**), `D=3` rank `296 / 299` (**fill = `0.9900`**).
   - `Q = 2`: `20` vars, `D=2` rank `114 / 211` (**fill = `0.5403`**), `D=3` rank `1318 / 1351` (**fill = `0.9756`**).
   - `Q = 3`: `28` vars, `D=2` rank `171 / 407` (**fill = `0.4201`**).
   **Conclusion:** Querying $Q > 1$ fresh tweaks `t(scope)` over the same `k` **strictly degrades** Macaulay fill ratio (`~ 1/Q` at `D=2`) because every scope query adds `2ml = 256*l` private intermediate S-box variables `(y_0^{(j)}, y_1^{(j)})` whose degree-$D$ monomials grow as `O(Q^D)` while equations grow only as `O(Q)`. On production 3-round parameters (`Q=1 -> Q=256`), semi-regularity `d_reg` climbs (`16 -> 41` on `Rain128`, `28 -> 41` on `Rain256DM`), keeping algebraic / guessing-XL complexity **above exhaustive/Grover key search (`128b C / 64b Q` `Rain128`; `256b C / 128b Q` `Rain256DM`)**.

### 4.2 Exact CRS Linear-Layer Differential & Linear Trails (`4(b)`)
Reconstructing the exact production `U_2 L U_1` matrices `M_0, M_1, M_2` over $\mathbb{F}_2$ from CRS domain tags (`F_{2^128}` inversion `max DP = 2^{-126}`, `|corr| <= 2^{-63}`, `|bias| <= 2^{-64}`, `LP = 2^{-126}`), reported below as **single-trail (independent-round) EDP / ELP model weights** (`-126 * min_active_sboxes_3r`; not whole-function DP/LP bounds on `{0,1}^256`):

| Instance | Dimensions | Full-Rank `128x128` Blocks (`M_0`, `M_1`, `M_2`) | Exact Lane Branch `B_lane` | Exact 3-Round Min Active S-boxes (Witness Pattern) | Single-Trail EDP Model Weight | Single-Trail ELP Weight (`|corr|`, `|bias|`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`Rain128`** | `128` (`l=1`) | `1/1` (`rank=128`) | `2` | `3` | `2^{-378}` | `2^{-378}` (`corr = 2^{-189}`, `bias = 2^{-190}`) |
| **`Rain256DM`** (`LRS-264-424-256-r3`) | `256` (`l=2`) | `3/4`, `0/4`, `0/4` (`rank 126..128`) | **`2`** (`M_{0,01}`, `M_1` corank `1`) | **`3`** (`[1] -> [1] -> [0]`) | **`2^{-378}`** (`single-trail`) | **`2^{-378}`** (`corr = 2^{-189}`, `bias = 2^{-190}`) |
| **`RainJive256`** | `512` (`l=4`) | `10/16`, `7/16`, `5/16` | **`4`** (`1->3`, `2->2`) | **`5`** (`[0] -> [0,1,2] -> [0]`) | **`2^{-630}`** | **`2^{-630}`** (`corr = 2^{-315}`, `bias = 2^{-316}`) |
| **`RainJive1024`** (`InkPool-P6-H31-CRS-v1`) | `1024` (`l=8`) | `22/64`, `17/64`, `21/64` | **`8`** (`1->7` etc.) | **`9`** (`[0] -> [0..6] -> [1]`) | **`2^{-1134}`** | **`2^{-1134}`** (`corr = 2^{-567}`, `bias = 2^{-568}`) |

Note: Because random $\mathbb{F}_2$ `128x128` sub-blocks of `U_2 L U_1` are singular with probability `71.1%`, `Rain256DM` exhibits exact lane branch number `B_lane = 2` (`|S_in| + |S_out| = 1 + 1 = 2`, giving a `1 -> 1 -> 1 = 3` active S-boxes trail with independent-round single-trail EDP weight `2^{-378}`) rather than MDS `B_lane = 3` (`4` S-boxes = `2^{-504}`), and `RainJive1024` permits `1 -> 7 -> 1` (`9` S-boxes, single-trail EDP `2^{-1134}`). These independent-round single-trail weights apply only under the round-independence heuristic and do not bound whole-function maximum differential probability on `{0,1}^{256}`.

### 4.3 Invariant Subspace, Slide, and `Sign-RT` Descriptor-Tweak (`4(c)`)
- **Minimal/charpoly spectra & subfield invariance:**
  - `Rain128`: `M_0` (`minpoly=127`, irred degs `[1,3,11,11,34,66]`), `M_1` (`128`, `[1,3,5,27,92]`), `M_2` (`128`, `[3,3,7,112]`), `SaltM0` (`128`, `[1,2,14,15,95]`), `SaltM1` (`128`, `[1,5,6,10,33,73]`), `SaltM2` (`128`, `[1,2,8,113]`). Exact trace-basis check across all proper subfields $\mathbb{F}_{2^d} \subset \mathbb{F}_{2^{128}}$ (`d in {1,2,4,8,16,32,64}`) confirms **`preserves_proper_subfield_F2d = []`** for all 6 matrices.
  - `Rain256DM`: `M_0` (`[5,10,102,139]`), `M_1` (`[1,52,55,147]`), `M_2` (`[1,2,3,3,4,12,47,61,120]`). Non-aligned spectra across distinct `M_0 != M_1 != M_2` and distinct SHAKE round constants defeat both invariant-subspace and slide attacks.
- **`Sign-RT` (`Rain128-DescT` `r=0..2` via `SHAKE256`):** All three `128 x 64` descriptor-to-tweak matrices have **exact $\mathbb{F}_2$-ranks `[64, 64, 64]` (full injective rank)**, preventing linear collisions across descriptor tweaks.

### 4.4 `RainJive256` & `RainJive1024` Compression, Preimage, Free-Start & Rebound (`4(d)`)
- **`C_out @ M_2` rank:** Minimum 2-lane (`256`-col) rank of `C_out @ M_2` is **`256/256`** (`RainJive256`) and **`254/256`** (`RainJive1024`), preventing low-weight output cancellations.
- **3-round Free-Start / Rebound obstruction:** Holding active `S_0` inputs invariant from inactive lanes of `S_1` with `>= 256` target digest bits requires `a_1 + w_0 <= l - 2` (`<= 2` for `RJ256`, `<= 6` for `RJ1024`). Observed exact minimums on actual CRS `M_0^{-1}` are **`a_1 + w_0 >= 4` (`RJ256`)** and **`>= 8` (`RJ1024`)**, leaving **`0` free bits** (`rebound_free_start_blocked = true`).
- **Preimage & Collision bounds:** Fixing `l - 2` input lanes (`256b` on `RJ256`, `768b` on `RJ1024`) leaves a `256 -> 256` full 3-round algebraic relation (`256.00b` C / `128.00b` Q Grover preimage); collision security holds at `128.00b` C, `102.40b` QRAM-free CNS (`O(2^{2m/5})` with `2^{51.2}` mem), `85.33b` BHT (`O(2^{m/3})` requiring `2^{85.33}` QRAM), and `128.00b` parallel quantum without large QRAM.
