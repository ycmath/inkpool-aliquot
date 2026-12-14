# Phase 4 Adversarial Red-Team Verdict (`InkPool / Aliquot` Leap 1 + Leap 2)

> **Audit Source:** [`attack_phase4_leap.py`](attack_phase4_leap.py) → [`results/phase4_redteam_elimination.json`](../../results/phase4_redteam_elimination.json) (`schema_version = 4.0.0`, wall time `44.33 s`).  
> **Phase 4 Summary:** **17 rows audited** (**12** traps/vulnerable parameter sets eliminated, **5** surviving 128-bit primitive families).  
> **Cumulative Phases 1–4 Audit:** **79 candidates/traps audited** (**55** eliminated/patched, **24** surviving primitives across all four phases).

---

## 1. Master Phase 4 Elimination & Survival Ledger

| # | Module | Candidate / Trap / Primitive | Attack / Audit Mechanism | Quantitative Result | Verdict |
| :-: | :-: | :--- | :--- | :--- | :---: |
| 1 | 4A | `TRAP_Kotter_NoRankDeficitShift` | Omitting rank-deficit Frobenius left-shift (`v_poly[t] == 0`) in $O(N^2)$ Kötter–Loidreau | Fails **`29/33`** (`m=31`, every non-zero $r < t$) & **`20/40`** (`m=16`, 100% of $r < 6$) | **ELIMINATED** |
| 2 | 4A | `TRAP_Kotter_WrongInitWdeg` | Off-by-one weighted-degree init (`d1 = k_g` instead of `k_g - 1`) | Fails **`3/3`** (`100%` of boundary $r = t$ on `m=31`) & **`20/40`** (`100%` of $r = 6$ on `m=16`) | **ELIMINATED** |
| 3 | 4B | `TRAP_MR16_10x10_r3_wit204b` | Thm P4-2A Row/Col Subspace Guess + KH-SM over $\mathbb{F}_{16}$ | Subspace = `84.0 b`, **KH-SM = `74.53 b`** (`< 128 b`) | **ELIMINATED** |
| 4 | 4B | `TRAP_MR16_12x12_r3_wit252b` | Thm P4-2A Row/Col Subspace Guess + KH-SM over $\mathbb{F}_{16}$ | Subspace = `108.0 b`, **KH-SM = `93.03 b`** (`< 128 b`) | **ELIMINATED** |
| 5 | 4B | `TRAP_MR4_20x20_r3_wit222b` | Thm P4-2A Row/Col Subspace Guess + Kernel-Hybrid over $\mathbb{F}_4$ | Subspace = `102.0 b`, **KH = `102.00 b`** (`< 128 b`) | **ELIMINATED** |
| 6 | 4B | `TRAP_MR2_30x30_r4_wit224b` | Thm P4-2A Row/Col Subspace Guess + Kernel-Hybrid over $\mathbb{F}_2$ | Subspace = `104.0 b`, **KH = `104.00 b`** (`< 128 b`) | **ELIMINATED** |
| 7 | 4B | `TRAP_MR4_25x25_r3_DoubleGaugeFixedS_kparEff147` | Fixing `S[0..3,0..3]` unit upper-triangular on top of `C=[I_3\|C']` leaks `6` entries of `E` (`k_par_eff = 147`) | **KH-bf (`wp=6, K_sub=3`) = `120.00 b`** (`< 128 b`, remediated via uniform `S`) | **ELIMINATED** |
| 8 | 4B | `TRAP_MQ2_n152_DinurUnder128` | Dinur (EUROCRYPT 2021) Polynomial Method on $\mathbb{F}_2$-MQ | **Dinur cons. = `118.37 b`**, gate = `125.61 b` (`< 128 b`) | **ELIMINATED** |
| 9 | 4B | `TRAP_MQ2_n160_DinurConsUnder128` | Dinur Conservative Formula on $\mathbb{F}_2$-MQ (`160×160`) | **Dinur cons. = `123.99 b`** (`< 128 b`), gate = `131.32 b` | **ELIMINATED** |
| 10 | 4B | `TRAP_MQ16_n48_XLUnder128` | Hybrid Wiedemann-XL on $\mathbb{F}_{16}$-MQ (`48×48`) | **Wiedemann-XL = `123.91 b`** (`< 128 b`) | **ELIMINATED** |
| 11 | 4C | `TRAP_NoUchk` (Drop VOLE `u_chk` for `-128 B`) | Live malicious-prover VOLE consistency bypass (`tau=4, K=4`) | **`122/2000` (`6.10%`) bypasses** vs `1.5e-5` honest soundness (`2000/2000` caught WITH `u_chk`) | **ELIMINATED** |
| 12 | 4C | `TRAP_ShortCom` (Shrink `com_i` to `16 B` for `-128 B`) | Live 24-bit birthday collision + 16 B (`2^64`) birthday bound | Collision found in **`4,582` hashes** (expected `5,133.6`); `16 B` breaks at **`64.0 b`** | **ELIMINATED** |
| 13 | 4A | **`Aliquot-Rank-KEM-128`** (Fast CT $O(N^2)$) | `33/33` $O(N^2) \equiv O(N^3)$ exact rank `0..t` + P3 parity + tail/spare tamper + Dudect | **`16.61 ms` cold / `11.55 ms` steady CT Decaps** (`515×`/`741×` vs P3), `DFR = 0`, `|t| = 0.2580` | **SURVIVED** |
| 14 | 4A | **`Aliquot-Rank-KEM-128-m191`** (Fast CT $O(N^2)$) | Trinomial $X^{191}+X^9+1$ exact $O(N^2)$ CT + P3 parity | **`18.51 ms` CT Decaps (`487×` vs P3)**, `DFR = 0`, `160.3b C / 128.8b Q` | **SURVIVED** |
| 15 | 4A | **`Aliquot-v4-Dual-ZeroDFR-KEM-128`** (+ `m191`) | Live cross-leg LWR/Rank tamper, truncation, spare-bit PK, div-free ASM & 128b Dudect | `PK = 30,916 B, CT = 34,105 B`, **`31.60 ms` cold / `25.94 ms` steady**, `DFR = 0` both, **`|t| = 0.1603`** | **SURVIVED** |
| 16 | 4B/C/D | **`InkPool-v4-MQ2-VOLE-Sign-128` & `128xs`** | Dinur (`129.62b` cons / `137.01b` gate) + Crossbred (`159.38b`) + HVZK + `11/11` SUF | **`53 B` PK, `2,364 B` / `2,300 B` Sig** (`< ML-DSA-44` `2,420 B`!), `0` aborts | **SURVIVED** |
| 17 | 4B/C/D | **`InkPool-v4-MQ16-VOLE-Sign-128` & `MR4-128`** | Hybrid-XL (`132.27b`) / Hardened uniform-`S` KH-SM (`132.00b`) + HVZK + `12/12` spare-bit SUF | **`58 B` PK / `2,404 B` Sig** (`< ML-DSA-44`) & **`68 B` PK / `2,484 B` Sig** | **SURVIVED** |

---

## 2. Detailed Red-Team Findings

### 2.1 Leap 1: $O(N^2)$ Kötter–Loidreau Invariants, Hardware `div` Elimination, and Dual-ZeroDFR CCA2
1. **Exact Equivalence ($O(N^2) \equiv O(N^3)$) & Live Implementation Traps:**
   - Across all `33/33` test vectors spanning error ranks $r \in \{0, 1, \dots, t\}$ on $\operatorname{Gab}[30, 9]/\mathbb{F}_{2^{31}}$, `40/40` on $\operatorname{Gab}[14, 2]/\mathbb{F}_{2^{16}}$, all `84` ranks $0 \dots 83$ on $\operatorname{Gab}[169, 2]/\mathbb{F}_{2^{173}}$, and Rust boundary/single-coordinate (`0, R-1, 168`)/all-zero/over-rank unit tests, the Phase 4 $O(N^2)$ Kötter–Loidreau decoder matches Phase 3's $O(N^3)$ Loidreau–Welch–Berlekamp decoder bit-for-bit.
   - **Live Trap Kills:** Omitting the constant-time Frobenius rank-deficit shift (`v_poly[t] == 0`) fails on **`29/33`** vectors (`m=31`) and **`20/40`** (`m=16`, 100% of $r < t$). Off-by-one weighted-degree initialization (`d1 = k_g`) fails **`3/3`** (`100%`) at boundary $r = t$ (`m=31`) and **`20/40`** (`100%` of $r = 6$ on `m=16`).
2. **Side-Channel Remediation & LLVM x86-64 Assembly Verification:**
   - Auditing Phase 3's `sample_dense_subspace_basis_ct` eliminated secret-dependent bit branches via branchless word-level bitmasking (`low_bits_mask`) plus `ct_barrier_u64` guards inside `mat_mul_right_subspace_ct` / `mat_mul_left_subspace_ct`.
   - Auditing LLVM-emitted x86-64 assembly (`--emit=asm`) caught **25 variable-time hardware `div` instructions** on secret LWR products in `aliquot_lwr_ct.rs` (`/ shift_qp`, `/ shift_ppv`). Replacing them with power-of-two bit-shifts (`>> trailing_zeros()`) achieved **ZERO `div`/`idiv` instructions** in `aliquot_lwr_ct` across **both native and portable x86-64 builds**, and full 128-bit Dudect passed on BOTH `Aliquot-Rank-KEM-128::decaps_ct` (`|t| = 0.2580`) and `Aliquot-v4-Dual-ZeroDFR-KEM-128::decaps_ct` (`|t| = 0.1603`, `5,000` trials each).
3. **Dual-ZeroDFR Cross-Leg CCA2 & Tail/Spare-Bit Audit:**
   - On both `Aliquot-v4-Dual-ZeroDFR-KEM-Toy` (`2,640 B / 2,828 B`) and `Aliquot-v4-Dual-ZeroDFR-KEM-128` (`30,916 B / 34,105 B`), tampering exclusively with the LWR ciphertext leg, exclusively with the Rank ciphertext leg, flipping the unused Gabidulin tail coordinate `168`, flipping spare high bits in CT or PK, truncating/oversizing CT, or passing empty CT are all rejected `100%` without panics.

### 2.2 Leap 2: Formal Red-Team Elimination of Fragile Sub-2.0 KB & Double-Gauge MinRank Traps
1. **MinRank Witness Lower Bound (Theorem P4-2A) & Double-Gauge Fix:**
   - For any rank-$r$ matrix factorization $E = S [I_r \mid C'] \in \mathbb{F}_q^{m \times n}$, guessing the row space ($r(m-r)\log_2 q$ bits) or column space ($r(n-r)\log_2 q$ bits) reduces key recovery to polynomial-time linear algebra (`live toy F_4-MinRank 4×4, r=1` key theft succeeded in **`3` guesses**, worst-case $4^3 = 64$).
   - **Double-Gauge Vulnerability Caught & Fixed (`TRAP_MR4_25x25_r3_DoubleGaugeFixedS_kparEff147`):** Imposing unit upper-triangular `S[0..3, 0..3]` on top of `C = [I_3 | C']` fixes `6` entries of `E` (`k_par_eff = 147`), collapsing `MR4-128` from `132.00 b` to **`120.00 b < 128 b`** (`KH_bf, wp=6, K_sub=3`). Sampling `S` uniformly over $\mathbb{F}_4^{25\times 3}$ restores full `132.00 b` security (`0` rejections; verified live in Rust & Python).
   - Unstructured **$\mathbb{F}_2$-MQ (`168×168`, `21 B` witness, `Dinur_cons = 129.62 b` / `Dinur_gate = 137.01 b`)** and **$\mathbb{F}_{16}$-MQ (`52×52`, `26 B` witness, `Hybrid-XL = 132.27 b`)** bypass Theorem P4-2A cleanly.
2. **Binary-Tree VOLEitH Signature Floor (Theorem P4-2B) & Live Soundness Exploits:**
   - Under full 128-bit collision-resistant binary-tree VOLEitH (`32 B` `com_i`, `32 B` `c_2`, `16 B` `u_chk`, `16 B` `u_qs`, `16 B` GGM seeds, $B_{\text{chal}} + w_{\text{grind}} - 1 \ge 128$) with bounded expected grinding work $W_{\text{grind}} = 2^{w_{\text{grind}}}/p_{\text{open}} \le 2^{25}$ and verifier tree $L \le 2^{20}$, $|\sigma| = 52 + \tau(w + 64) + 16 T_{\text{open}} \ge 2,020\text{ B}$ even at $w = 0$ (achieved at `tau=7, K=[17^3, 16^4], w_grind=14, T_open=95`, `expected = 20.48M` hashes), and $\ge 2,132\text{ B}$ for any 128-bit preimage-resistant witness ($w \ge 16\text{ B}$).
   - **Live Exploit (`TRAP_NoUchk`):** Dropping `u_chk` enabled a malicious prover to forge inconsistent VOLE triples on **`122/2,000` (`6.10%`)** trials (`4,000×` above honest `2^-16` soundness), whereas `u_chk` caught **`2,000/2,000` (`100%`)**.
   - **Live Exploit (`TRAP_ShortCom`):** Truncating `com_i` to `16 B` exposes a $2^{64}$ birthday attack; live 24-bit scaling reproduced an exact collision in **`4,582` hashes** (vs. `5,133.6` expected).
3. **Live HVZK & SUF-CMA Verification (Module 4D):**
   - Across `MQ2-Toy`, `MQ16-Toy`, and `MR4-Toy`, 40-signature HVZK bit-mean audits landed cleanly at `0.5019`, `0.4922`, and `0.5125`, and **`11/11`** structural/padding/message/truncation tamper attacks were rejected on every family; additionally, live `InkPool-v4-MR4-VOLE-Sign-128` hardening verified uniform `S` and **`12/12`** rejections across all 6 trailing spare bits of `d_0[35]` and `y_pk[35]`.
