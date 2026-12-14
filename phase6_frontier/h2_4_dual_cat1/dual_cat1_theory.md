# Phase 6 — Track H2 Theory & Empirical Verification Monograph: `H2.4` (`Aliquot-v6-Dual-Cat1`, `43,232 B`, `DFR = 0`) & Heuristic Probe of `H2.1` (Certified $\ell_2 / E_8$ Decoding)

> **Author:** `@theorist-5b` (Axis 5B / Track H2 Theorist)  
> **Runnable Self-Testing Prototype:** [`dual_cat1_proto.py`](dual_cat1_proto.py) (`0` ruff warnings, `--no-write` supported)  
> **Executed Verification & Parity Ledger:** [`phase6_h2_4_dual_cat1.json`](../../results/phase6_h2_4_dual_cat1.json) (100% live-executed numbers)  
> **Phase 5.1/6.1 Patched Reference:** [`axis5b_kem_theory.md`](../../phase5_horizon/analysis/axis5b_kem_theory.md) & [`axis5b_kem_design.py`](../../phase5_horizon/analysis/axis5b_kem_design.py) (`5/5` Phase 5 parity vectors bit-exact!)

---

## 1. Executive Summary: Hitting the Strict 0-Ideal-Ring Dual-ZeroDFR Frontier (`43,232 B`) & Heuristic Probe of `H2.1`

Independent external audits by `gpt-6.2-astra max` (Child 2) and `claude-opus-5-5 xhigh` (Track H2, `Theorem 6.4` & `Lemmas 6.1–6.4, 8.1–8.2, 9.1–9.5`) established a sharp structural frontier for **strict 0-ideal-ring, 0-trapdoor, 4-oracle ($\mathcal{O}_{\text{Abelian}}/\mathcal{O}_{\text{SVP}}/\mathcal{O}_{\text{CodeAlg}}/\mathcal{O}_{\text{RankAlg}}$), exact deterministic `DFR = 0`** Dual KEMs:
- At **256-bit per-leg payloads** (literal `Q128` query-count QROM), Phase 5's `Aliquot-v5-Dual-Balanced-128` (`49,872 B`) already sits within **`0.4%`** of the conditional Dual-Leg Bandwidth Floor (`~49.7 KB`: `LWR >= 23,914–26,528 B`, `Rank m >= 151 => 23,311 B`, additive by the Independent-Secret Lemma `6.3`).
- Within strict `0` polynomial quotient rings, the two actionable Phase 6 optimizations identified were:
  1. **`H2.4` (`Aliquot-v6-Dual-Cat1`, 128-bit per-leg payload split — Opus `Lemma 10.2`):** Cuts combined wire bandwidth by **`-13.31%`** (`49,872 B -> 43,232 B` LowPK / `43,236 B` Balanced, saving **`33.51%` LowPK / `33.50%` Balanced** vs Phase 4's `65,021 B`!) with **zero new hardness assumptions**, **exact `DFR = 0` unchanged** (`16,367 < 16,384` and `r <= 74 <= t_gab = 74`), **suite-ID bound KDF domains**, and **100% plug-and-play Safe-Rust reuse** of Phase 5's Dudect-verified `AliquotRankV5Kem`.
  2. **`H2.1` (KeyGen-Certified $\ell_2$ Operator Norm $\kappa$ + $E_8 / BW_{16} / \Lambda_{24}$ Decoding — Opus Section 7):** Proposed up to `1–7%` additional Leg 1 reduction *if* a certified joint $\ell_2$ radius $\kappa$ stays below $\kappa^*(E_8) = 0.5000$.

**Live Executed Phase 6.1 Outcomes ([`phase6_h2_4_dual_cat1.json`](../../results/phase6_h2_4_dual_cat1.json)):**
- **`H2.4` (`Aliquot-v6-Dual-Cat1`) — CONFIRMED & VERIFIED:** Both **`Aliquot-v6-Dual-Cat1-LowPK`** (`PK = 14,977 B < 15 KB`, `CT = 28,255 B`, **`Sum = 43,232 B`**) and **`Aliquot-v6-Dual-Cat1-Balanced`** (`PK = 18,281 B`, `CT = 24,955 B`, **`Sum = 43,236 B`**) pass exact adversarial worst-case `DFR = 0`, suite-ID seed isolation, 100% bit-sliced Gabidulin parity, active CCA2 cross-leg/`V`-tail/truncation tampers, and export deterministic parity vectors for the `H4.4` Safe-Rust `Noise_XX` handshake.
- **`H2.1` (Certified $\ell_2 / E_8$ Decoding) — DEFERRED (`0.0 bits/coord certified under heuristic probe`):** Across `20` real `Aliquot-LWR-v5-Bal-128` keys (`64` alternating-maximization restarts per key over `8`-column blocks), we measured feasible per-side lower estimates $\kappa_{B,\text{lo}}$ median **`0.37780`** and $\kappa_{S,\text{lo}}$ median **`0.49596`** (P90 `0.50173`, Max `0.50984`), alongside the rigorous $S$-side spectral upper bound $\|S\|_2 \sqrt{944} / (H\sqrt{8})$ median **`0.62456`** (range `0.61358–0.63772`; independent 5-key red-team probe median `0.62561`). Because separate-side maximizers need not align in the same 8-D direction, no Shor-SDP relaxation is solved here, and the SVD upper bound leaves values on both sides of `0.50` open (and 8-column blocks do not bound 16/24-D geometry), we make **no formal Shor-SDP impossibility claim**. Instead, the defensible result is **`0.0 bits/coord certified under heuristic probe`**: Voronoi shaping is deferred on engineering grounds due to lack of any demonstrated deterministic compression gain relative to KeyGen certification complexity.

### Master Bandwidth & Security-Model Comparison (Exact Executed Wire Sizes & Measured vs. Projected Decaps)

| Generation / Profile | Security Regime | Axis 1 (`LWR`) + Axis 2 (`Rank`) | **PK (B)** | **CT (B)** | **PK+CT (B)** | vs P5 Bal / vs P4 | Exact `DFR` | Measured Safe-Rust CT Decaps *(vs Opt. Target)* |
| :--- | :---: | :--- | ---: | ---: | ---: | :---: | :---: | :---: |
| *Phase 4* `Aliquot-v4-Dual-ZeroDFR-128` | Literal Q128 | `LWR(896,16×16)` + `Rank(m=173,13×13)` | `30,916` | `34,105` | `65,021` | `+30.4%` / `1.00×` | **`0`** | `31.60 ms` *(P4 Rust)* |
| *Phase 5* `Aliquot-v5-Dual-Balanced-128` | **Literal `Q128`** *(256b/leg)* | `LWR-v5(944,8×8)` + `Rank-Bal(m=151,10×15)` | `21,585` | `28,287` | `49,872` | `1.00×` / `-23.30%` | **`0`** | `7.29 ms` *(P5 `inkpool_v5_rs`)* |
| *Phase 5* `Aliquot-v5-Dual-LowPK-128` | **Literal `Q128`** *(256b/leg)* | `LWR-v5(944,4×16)` + `Rank-Bal(m=151,10×15)` | **`14,977`** | `41,503` | `56,480` | `+13.25%` / `-13.14%` | **`0`** | *(not separately benchmarked; proj. `~9.3 ms`)* |
| **`Phase 6 H2.4` `Aliquot-v6-Dual-Cat1-LowPK`** | **NIST Cat-1** *(128b/leg)* | `LWR-v6(944,4×8)` + `Rank-Bal(m=151,10×15)` | **`14,977`** (`14.63 KiB`) | **`28,255`** | **`43,232`** | **`-13.31%` / `-33.51%`** | **`0`** | **`8.27 ms` measured** *(med `8.11 ms` in `#![no_std]` `h4_4_noise_xx_rs` w/ `Keccak-4x`; `<7 ms` target not met; proj. opt. target `~6.7–6.9 ms`)* |
| **`Phase 6 H2.4` `Aliquot-v6-Dual-Cat1-Balanced`** | **NIST Cat-1** *(128b/leg)* | `LWR-v6(944,6×6)` + `Rank-Bal(m=151,10×15)` | **`18,281`** (`17.85 KiB`) | **`24,955`** | **`43,236`** | **`-13.31%` / `-33.50%`** | **`0`** | **`8.26 ms` measured** *(med `8.21 ms` in `#![no_std]` `h4_4_noise_xx_rs` w/ `Keccak-4x`; `<7 ms` target not met; proj. opt. target `~6.5–6.7 ms`)* |

---

## 2. Exact Construction of `Aliquot-v6-Dual-Cat1` & Security-Model Boundary (`NIST Cat-1` vs `Literal Q128`)

### 2.1 Suite-ID Domain-Separated Cross-Bound Combiner Specification

Let `suite_id` be the exact ASCII profile name (`"Aliquot-v6-Dual-Cat1-LowPK"`, `"Aliquot-v6-Dual-Cat1-Balanced"`, or `"Aliquot-v6-Dual-Cat1-Toy"`), and define the domain prefix $\mathsf{dom}(\tau) := \texttt{"AliquotV6Cat1-"} \| \tau \| \texttt{"|"} \| \mathsf{suite\_id} \| \texttt{"|"}$. Binding `suite_id` into every KDF call unconditionally eliminates Astra-Max Child 2's cross-profile `z_rej` reuse finding (verified live in `dual_cat1_proto.py` Step `[2]`).

1. **`KeyGen(seed)`**:
   - $\mathsf{raw} = \mathrm{SHAKE256}(\mathsf{dom}(\texttt{"Seed"}) \| \mathsf{seed},\; 32)$, and $(\mathsf{seed}_{A1}, \mathsf{seed}_S, \mathsf{seed}_{A2}, \mathsf{seed}_{\text{Alice}}, z_{\text{rej}}) = \mathrm{SHAKE256}(\mathsf{dom}(\texttt{"KG"}) \| \mathsf{raw},\; 160)$.
   - Compute $pk_1 = \mathsf{LWRv6.PKE\_KeyGen}(\mathsf{seed}_{A1}, \mathsf{seed}_S)$ and $pk_2 = \mathsf{Rankv5.PKE\_KeyGen}(\mathsf{seed}_{A2}, \mathsf{seed}_{\text{Alice}})$, set $pk = pk_1 \| pk_2$, $h_{pk} = \mathrm{SHAKE256}(\mathsf{dom}(\texttt{"PK"}) \| pk,\; 32)$, and $sk = \mathsf{seed}_S \| \mathsf{seed}_{\text{Alice}} \| z_{\text{rej}} \| h_{pk} \| pk$.
2. **`Encaps(pk, seed)`**:
   - Validate exact byte lengths and canonical spare zero-bits on both $pk_1$ and $pk_2$ (note: both production shapes `4×8` and `6×6` plus `Rank-v5-Bal` have `0` spare bits in PK!).
   - Derive $m = \mathrm{SHAKE256}(\mathsf{dom}(\texttt{"M"}) \| \mathsf{seed},\; 32)$ (or `os.urandom(32)`), then split into two independent **128-bit** shares:
     $$(m_1, m_2) \;=\; \mathrm{SHAKE256}\bigl(\mathsf{dom}(\texttt{"Split"}) \| h_{pk} \| m,\; 32\bigr) \;\in\; \{0,1\}^{128} \times \{0,1\}^{128}.$$
   - Cross-bind 256-bit per-leg encryption coins $(\theta_1, \theta_2) = \mathrm{SHAKE256}(\mathsf{dom}(\texttt{"Coins"}) \| h_{pk} \| m_1 \| m_2,\; 64)$.
   - Encrypt:
     - Leg 1 (`LWR-v6-Cat1`): $ct_1 = \mathsf{LWRv6.PKE\_Encrypt}_{16}(pk_1, m_1, \theta_1)$ packs $m_1$ into `32` 4-bit nibbles (`4×8` exact `32` nibbles, `0` tail nibbles; `6×6` `32` payload nibbles + `4` canonical zero-padded tail nibbles).
     - Leg 2 (`Rank-v5-Bal`, $m=151$ trinomial `0x9`): $ct_2 = \mathsf{Rankv5.PKE\_Encrypt}(pk_2, m_2 \| 0^{128}, \theta_2)$. Because $\mu_0 = \mathrm{le\_int}(m_2) < 2^{128} < 2^{151}$ and $\mu_1 = 0$, encoding $[m_2, 0]$ in `Gab[150, 2]` computes $c_i = \mu_0 g_i + 0 \cdot g_i^2 = \mu_0 g_i$, which is **algebraically identical to `Gab[150, 1]`** while enabling 100% verbatim reuse of Phase 5's Safe-Rust `AliquotRankV5Kem` and `GabidulinBitSliced<151, 0x9>`!
   - Output $ct = ct_1 \| ct_2$, $h_{ct} = \mathrm{SHAKE256}(\mathsf{dom}(\texttt{"CT"}) \| ct,\; 32)$, and $ss = \mathrm{SHAKE256}(\mathsf{dom}(\texttt{"SS"}) \| h_{pk} \| m_1 \| m_2 \| h_{ct},\; 32)$.
3. **`Decaps(sk, ct)`**:
   - Compute $h_{ct}$ and $k_{\text{rej}} = \mathrm{SHAKE256}(\mathsf{dom}(\texttt{"Rej"}) \| z_{\text{rej}} \| h_{ct},\; 32)$; reject immediately if $|ct| \ne |ct|_{\text{expected}}$.
   - Deterministically recover $(\hat{m}_1, \mathsf{lwr\_tail\_ok}) = \mathsf{LWRv6.PKE\_Decrypt}_{16}(\mathsf{seed}_S, ct_1)$ and $\hat{\mu}_{32} = \mathsf{Rankv5.PKE\_Decrypt}(\mathsf{seed}_{\text{Alice}}, ct_2)$ with $\hat{m}_2 = \hat{\mu}_{32}[0..16]$ and $\mathsf{rank\_upper\_ok} := (\hat{\mu}_{32}[16..32] == 0^{16})$.
   - Re-derive $(\hat{\theta}_1, \hat{\theta}_2)$, re-encrypt $(\widehat{ct}_1, \widehat{ct}_2)$, compute branchless mask $\mathsf{ok} = (\widehat{ct}_1 == ct_1) \wedge (\widehat{ct}_2 == ct_2) \wedge \mathsf{lwr\_tail\_ok} \wedge \mathsf{rank\_upper\_ok}$, and constant-time select between $k_{\text{valid}}$ and $k_{\text{rej}}$.

### 2.2 Exact Deterministic `DFR = 0` Proof & Rank Sampler Bad-Event Bounds

- **Leg 1 (`Aliquot-LWR-v6-Cat1`):** Changing $(\bar{n}_A, \bar{n}_B)$ from `(8, 8)` to `(4, 8)` or `(6, 6)` does **not** alter $(n = 944, q = 2^{17}, p = 2^{14}, p_v = 2^8, s = 8, B = 4, H_s = H_r = 548)$. By Theorem 5B-1, every coordinate satisfies
  $$|\Delta_{4q}| \;\le\; 2(s - 1)(H_r + H_s) + \frac{2q}{p_v} - 1 \;=\; 2(7)(1096) + 1023 \;=\; \mathbf{16{,}367} \;<\; \mathbf{16{,}384} \;=\; \frac{2q}{16}$$
  with exact margin **`17`** (`0` failures across all 16 nibble values at $\pm \Delta_{\max}$, verified live in Step `[1]`).
- **Leg 2 (`Aliquot-Rank-v5-Bal-128`):** Unchanged from Phase 5 (`m = 151` trinomial `X^151 + X^3 + 1`, `n = 43, k = 44, d = (8, 8, 10), L = (10, 15)`): $\dim_{\mathbb{F}_2}(F_A F_B + F_2) \le 8 \cdot 8 + 10 = \mathbf{74} \le t_{\text{gab}} = \mathbf{74}$ (**exact `DFR = 0`**, holding even on rank-deficient support). Phase 6.1 converts the `U_2 L U_1` sampler in both Python and Rust to a **panic-free total unconditioned sampler** (preventing any panic inside FO re-encryption!) with single-instance **union bound over four marginal probabilities** $p_A + p_B + p_{F_2} + p_{\text{rank}} \approx \mathbf{2^{-139.1947}}$ ($\log_2 = -139.1947$ in the ideal independent-stream model) and explicit multi-query bound $p_A + Q \cdot (p_B + p_{F_2} + p_{\text{rank}})$ across one key and $Q$ fresh independent FO coin strings (`APP-P5B-RANK-SAMPLER-PANIC` closure), while keeping constant-time diagnostic predicates `subspace_contains_one_ct` / `bin_planes_full_rank_ct` available for audit.

### 2.3 Formal Security-Model Boundary: NIST Category 1 vs. Literal `Q128` Query-Count QROM

Following Envoy Audit 1 of `claude-opus-5-5` (`claude_opus_xhigh_hypotheses.md` Part III) and Astra-Max Child 2 (`GAP-P5B-DUAL-QROM-COMBINER`), we state the exact security boundary without any conflation:

1. **Combined Security (No Oracle Compromise):** $(m_1, m_2)$ carries **256 bits** of entropy; both legs independently exceed 128-bit PQ security (LWR: `151.3b C` MATZOV Hybrid-Dual, `151.1b Q` Primal uSVP, `163.7b Q257` GSA Babai-NP Hybrid-Primal; Rank: `151.1b C / 128.7b Q` Re-Optimized Pure-Wiedemann Alice, `131.4b Q` Multi-Row `Zero-E2 s2=2`, `s2=3` prob `2^{-8.09}`, `341b` Dense-$\mathcal{O}_{\text{SVP}}$).
2. **Single-Oracle Compromise ($\mathcal{O}_{\text{SVP}}$ or $\mathcal{O}_{\text{RankAlg}}$):**
   - Suppose $\mathcal{O}_{\text{SVP}}$ breaks Leg 1 in $O(1)$ time, revealing $m_1 \in \{0,1\}^{128}$. To recover $m_2 \in \{0,1\}^{128}$ (and hence $ss$) offline using a Grover oracle that tests $\mathsf{Enc}_1(pk_1, m_1; \theta_1(h_{pk}, m_1, m_2')) \stackrel{?}{=} ct_1$ (or an AEAD known-plaintext test on $ss$), the quantum attacker performs **$\approx \frac{\pi}{4} 2^{64}$ Grover iterations**, each executing a reversible quantum circuit for `SHAKE256` + full unstructured Matrix-LWR encryption (or AEAD).
   - **NIST Category 1 Target Security Estimate:** Under NIST's Category 1 cost metric (reversible quantum gate count / depth compared against exhaustive Grover search on `AES-128`, analogous to `FrodoKEM-640`'s 128-bit $\mu$), `Aliquot-v6-Dual-Cat1` (`43,232 B` LowPK, `-33.51%` vs P4; `43,236 B` Balanced, `-33.50%` vs P4) meets the **target security estimate under the stated reversible-circuit and QROM assumptions** across all 4 oracle regimes ($\mathcal{O}_{\text{Abelian}}, \mathcal{O}_{\text{SVP}}, \mathcal{O}_{\text{CodeAlg}}, \mathcal{O}_{\text{RankAlg}}$), because reversible evaluation of `SHAKE256 + PKE` exceeds a single `AES-128` circuit evaluation (noting that pricing a specific reversible circuit gives a concrete cost comparison rather than an unconditional lower bound over all algorithms or formal NIST validation). Binding `h_pk` and `h_ct` prevents precomputed multi-target rainbow tables across distinct keys/ciphertexts.
   - **Literal `Q128` Query-Count QROM Boundary:** If a deployment demands $\ge 2^{128}$ *raw quantum random-oracle queries* even after $\mathcal{O}_{\text{SVP}}$ or $\mathcal{O}_{\text{RankAlg}}$ completely breaks one leg, `128-bit` per-leg payloads only provide $O(2^{64})$ Grover queries — therefore **Phase 5 `Aliquot-v5-Dual-Balanced-128` (`49,872 B`, 256-bit per-leg payloads) MUST be retained alongside `Aliquot-v6-Dual-Cat1` (`43,232 B`) for literal `Q128` query-count deployments!**
3. **Conditional QROM IND-CCA2 Status:** Exact `DFR = 0` on both legs unconditionally eliminates the decryption-failure error term ($\delta = 0$), while an unconditional concrete QROM split-PRF combiner advantage bound (without classical query lists and with explicit coin-to-ciphertext min-entropy spread) remains classified as **conditional** (matching Phase 5.1 `GAP-P5B-DUAL-QROM-COMBINER`).

---

## 3. Heuristic Operator-Norm Probe of `H2.1` (KeyGen-Certified $\ell_2 / E_8$ Decoding — `0.0 bits/coord Certified`)

### 3.1 Experimental Methodology & Mathematical Scope (`APP-P6-H21-SHOR-SDP-OVERCLAIM` Closure)

In `H2.1`, Opus 5.5 proposed replacing the universal $\forall A$ box bound with a KeyGen-certified $\ell_2$ radius $\kappa$ over 8-column blocks $J$ of `Aliquot-LWR-v5-Bal-128` ($n = 944, \bar{n}_A = 8, q = 2^{17}, p = 2^{14}, s = 8, h = (299, 87, 25), H = 548$) and decoding via the $E_8$ lattice (reference threshold $\kappa^*(E_8) = 0.5000$, $BW_{16} = 0.4205$, $\Lambda_{24} = 0.4080$).

Inside `dual_cat1_proto.py::run_h2_1_kappa_probe`, we generated **`20` real `Aliquot-LWR-v5-Bal-128` keys** using the exact production matrix expander and oblivious CT-sort sampler, and computed **three distinct quantities** per key over `8`-column blocks (`64` random-restart alternating maximizations, `max_iters = 30`):
1. **Feasible Per-Side Lower Estimates (`kappa_B_feasible_lo`, `kappa_S_feasible_lo`):**
   $$\kappa_{B,\text{lo}}(E_B) = \max_{r \in \mathcal{S}} \frac{\|r^T (2 E_B)\|_2}{(s - 1) H \sqrt{8}}, \qquad \kappa_{S,\text{lo}}(S) = \max_{e \in \{-1, +1\}^{944}} \frac{\|e^T S\|_2}{H \sqrt{8}},$$
   each verified on legal vectors in $\mathcal{S}(944; 299, 87, 25)$ and $\{-1,+1\}^{944}$.
2. **Rigorous $S$-Side Spectral Upper Bound (`kappa_S_svd_upper_bound`):** $\|S^T e\|_2 \le \|S\|_2 \sqrt{944} \implies \kappa_{S,\text{svd}} = \frac{\|S\|_2 \sqrt{944}}{H \sqrt{8}}$.
3. **Critical Scope Distinctions:**
   - The two separate-side maximizers $(r^*, e^*)$ need **not** align in the same 8-D output direction, so $\frac{1}{2}(\kappa_{B,\text{lo}} + \kappa_{S,\text{lo}})$ is a **heuristic separate-side midpoint**, NOT an attainable joint lower witness.
   - No Shor-SDP relaxation is solved in this study (multiplying a feasible heuristic lower estimate by $\sqrt{\pi/2}$ does not certify a relaxation optimum), the valid SVD upper bound (`0.62456` median across 20 keys) leaves true values on both sides of `0.50` mathematically open, and `8`-column blocks do not bound `16`- or `24`-dimensional shaping geometries.

### 3.2 Exact Executed Probe Measurements (`results/phase6_h2_4_dual_cat1.json`)

| Measured Metric (`20` Real `LWR-v5-Bal-128` Keys, `64` Restarts Each) | Min | **Median** | Mean | P90 | Max | Mathematical Interpretation |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`kappa_B_feasible_lo`** (`2*E_B` vs 3-tier shell `r`) | `0.37186` | **`0.37780`** | `0.37877` | `0.38510` | `0.39052` | Feasible $E_B$-side lower estimate |
| **`kappa_S_feasible_lo`** (`S` vs `{-1,+1}^944` box `e`) | `0.48577` | **`0.49596`** | `0.49603` | `0.50173` | `0.50984` | Feasible $S$-side lower estimate (reaches `> 0.50` on P90/Max keys) |
| **`kappa_S_svd_upper_bound`** (`||S||_2 * sqrt(944) / (H*sqrt(8))`) | `0.61358` | **`0.62456`** | `0.62501` | `0.63297` | `0.63772` | Rigorous $S$-side spectral **upper** bound (leaves `< 0.50` and `> 0.50` open) |
| **Separate-Side Midpoint Heuristic** *(not a joint lower witness)* | `0.43048` | **`0.43657`** | `0.43740` | `0.44272` | `0.44800` | Heuristic reference only (with $e_V$: `0.47178` median) |
| **Single-Coordinate $\ell_\infty$ Ratio (`E_B` / `S`)** | — | — | **`0.91955` / `1.00000`** | — | — | Exact single-coordinate $\ell_\infty$ bounds |

**Defensible Engineering Verdict (`DEFERRED_0_0_BITS_PER_COORD_CERTIFIED_UNDER_HEURISTIC_PROBE`):**
- **Certified Deterministic Compression Gain in This Study:** **`0.0 bits/coord certified under heuristic probe`**.
- **Engineering Decision:** We defer Voronoi / $E_8$ KeyGen shaping on lack of any demonstrated deterministic compression gain relative to KeyGen certification complexity, while explicitly withdrawing any formal Shor-SDP impossibility claim or 16/24-D impossibility claim. To certify a positive gain in future work, one must produce a verified joint upper certificate strictly below threshold; to prove an obstruction, one must supply an attainable joint lower witness or a proved lower bound on the specified relaxation for the target dimension.

---

## 4. Safe-Rust Integration (`H4.4` `Noise_XX` Handshake) & Live Verification Ledger

### 4.1 Safe-Rust Implementation (`h4_4_noise_xx_rs`) & Measured vs. Projected Decaps Latency
`Aliquot-v6-Dual-Cat1` is implemented in `#![no_std]` `#![forbid(unsafe_code)]` Safe Rust inside `phase6_frontier/h4_4_noise_xx_rs`:
1. **Leg 2 (`Rank-v5-Bal-128`):** Reuses `AliquotRankV5Kem` (`m = 151, 0x9`, 320-way bit-sliced Karatsuba, panic-free total sampler) with `mu32 = [m2[0..16], 0u8; 16]` and `ct_eq_u8_slice(&mu32_hat[16..32], &[0u8; 16])`.
2. **Leg 1 (`LWR-v6-Cat1`):** Implements `nbar_a=4, nbar_b=8` (`LowPK`) and `nbar_a=6, nbar_b=6` (`Balanced`) with `pke_encrypt_m16_ct` / `pke_decrypt_m16_ct` and branchless zero-tail checks.
3. **Suite-ID Combiner & Parity:** Uses `b"AliquotV6Cat1-" || tag || b"|" || suite_id || b"|"` and passes 100% bit-exact parity against all three vectors in [`results/phase6_h2_4_dual_cat1.json`](../../results/phase6_h2_4_dual_cat1.json).
4. **Measured vs. Projected Safe-Rust CT Decaps Latency (`APP-P6-BENCH-LITERAL-GATES` distinction):**
   - **Measured (`phase6_frontier/h4_4_noise_xx_rs`, [`results/phase6_h4_4_noise_xx_benchmarks.json`](../../results/phase6_h4_4_noise_xx_benchmarks.json)):** **`8.268 ms` mean (`8.106 ms` median)** on `LowPK` and **`8.263 ms` mean (`8.214 ms` median)** on `Balanced` using 4-way batched `Keccak-4x` (`923.28 ns` / 4-lane permutation, `Gabidulin-151 decode_ct = 2.996 ms`; `decaps_under_7ms_target: false` on both profiles because full FO re-encryption expands `A` on the fly).
   - **Projected Optimization Target:** Further cache-tiled matrix expansion / pre-expanded `A` caching projects `~6.5–6.9 ms`; those `< 7 ms` figures are engineering targets, not current `h4_4_noise_xx_rs` measurements.

### 4.2 Executed Self-Verification Ledger (`python phase6_frontier/h2_4_dual_cat1/dual_cat1_proto.py`, Exit `0`, `47.83 s`)
- **Adversarial Worst-Case `DFR = 0` (`Z_{4q}`):** `3/3` Cat-1 LWR profiles PASS across all 16 nibbles at $\pm \Delta_{\max}$ (`4,063 < 4,096` Toy; `16,367 < 16,384` LowPK & Balanced).
- **Cross-Profile Suite-ID Isolation:** `PASS` (`LowPK` vs `Balanced` under identical root seed produce distinct `z_rej` and distinct Rank PK).
- **End-to-End Round-Trip, Bit-Sliced Parity & Active CCA2 Tampers:**
  - `Aliquot-v6-Dual-Cat1-Toy`: `1,104 B PK / 1,964 B CT` (`3,068 B`), `8/8` RT, `5/5` tampers, `BIT-EXACT` bit-sliced parity.
  - `Aliquot-v6-Dual-Cat1-LowPK`: **`14,977 B PK / 28,255 B CT` (`43,232 B`, `-13.31%` vs P5)**, `2/2` RT, `4/4` tampers (`LWR flip0`, `LWR V-tail`, `Rank flip-last`, `trunc`), `BIT-EXACT` bit-sliced parity (`ss = a6a80663...53d4b720`).
  - `Aliquot-v6-Dual-Cat1-Balanced`: **`18,281 B PK / 24,955 B CT` (`43,236 B`, `-13.31%` vs P5)**, `2/2` RT, `4/4` tampers (incl. `6×6` `V`-tail nibble tamper!), `BIT-EXACT` bit-sliced parity (`ss = abed115a...3296c54`).
- **Phase 5.1 Regression Parity (`axis5b_kem_design.py`):** `5/5` Phase 5 Dual parity vectors (`Toy`, `CompactPK`, `LowPK`, `Balanced`, `StdE2`) remain **100% bit-exact** after adding explicit `1 not in F` & full-rank `E_2` runtime assertions.
- **Ruff Lint (`E,W,F,B,C4,I,PIE,RET,RUF,SIM,PERF,UP,A`):** `0` warnings across both `axis5b_kem_design.py` and `dual_cat1_proto.py`.
