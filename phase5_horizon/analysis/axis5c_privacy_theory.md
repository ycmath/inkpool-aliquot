# Phase 5.1 & Phase 6 — Axis 5C Mathematical Monograph: Zero-Ring, Zero-Lattice, Zero-Trapdoor, Abort-Free Post-Quantum Privacy Stack (`InkPool-LRS-Tensor-128` [`H3.4`] & `InkPool-Blind-Sign-128`)

> **Executable Reference & Self-Test Suite:** [`axis5c_privacy_design.py`](axis5c_privacy_design.py)  
> **Million-Member ($R = 2^{20}$) Benchmark & Falsification Suite:** [`h34_lrs_tensor_bench.py`](../../phase6_frontier/h3_4_lrs_tensor/h34_lrs_tensor_bench.py) · [`phase6_h3_4_lrs_tensor.json`](../../results/phase6_h3_4_lrs_tensor.json)  
> **Lineage & Inherited Defenses:** Built on Phase 3 [`Colloid-VRF-128`](../../phase3_paradigm/prototype/python/colloid_vrf.py) (Theorems P3-3A/3B + Phase 5.1 Rectangular-$A_3$ Erratum below) and Phase 4 [`InkPool-v4-MQ2-VOLE-Sign-128`](../../phase4_leap/prototype/python/inkpool_v4_sign.py) (Theorems P4-2A/2B).  
> **Charter Invariants:** **0** algebraic cyclotomic rings ($x^n+1, x^r-1$ forbidden), **0** Euclidean lattices, **0** secret algebraic trapdoors, **0** rejection-sampling aborts, **128-bit** post-quantum security.

---

## 1. Executive Summary & Foundational Zero-Days Confronted

Designing post-quantum privacy protocols (**Linkable Ring Signatures** and **Blind Signatures**) under the strict InkPool Charter—**zero cyclotomic rings, zero lattices, zero secret algebraic trapdoors, and zero rejection-sampling aborts**—exposes eight deep algebraic and side-channel traps that destroy naive constructions, all resolved and live-verified in [`axis5c_privacy_design.py`](axis5c_privacy_design.py) and [`h34_lrs_tensor_bench.py`](../../phase6_frontier/h3_4_lrs_tensor/h34_lrs_tensor_bench.py):

1. **Zero-Day `ZD-P5C-MQ-DIFFCOLL` (Differential-Linearization Double-Spend on Determined $\mathbb{F}_2$-MQ Public Keys):**
   - For a determined $n = m = 168$ quadratic map $F_{\text{CRS}}: \mathbb{F}_2^{168} \to \mathbb{F}_2^{168}$, the directional derivative $D_\delta F_{\text{CRS}}(s) = B_Q(s, \delta) \oplus F_{\text{CRS}}(\delta)$ is $\mathbb{F}_2$-affine in $s$ with $\operatorname{rank} \le n - 1$, allowing $\mathbb{F}_2$ Gaussian elimination to recover $s_0 \neq s_1 = s_0 \oplus \delta$ with $F_{\text{CRS}}(s_0) = F_{\text{CRS}}(s_1)$ in **`1` trial (`~5 ms` live)** (`100%` double-spend evasion).
2. **Lemma P5C-1 (Overdetermined vs. Under-Dimensioned `53 B` MQ2 Trade-Off):**
   - Expanding output length to `53 B` ($m = 424$ bits) at $n = 168$ collapses Boolean Hybrid-XL to **`115.39 bits` C / `87.34 bits` Q (`< 128 bits`)**.
   - **Exact Resolution (`n = 264 -> m = 424`, Exact `53 B` PK):** Lifting $s \in \mathbb{F}_2^{264}$ (`33 B`, `132.0-bit` Grover floor) with $\mathsf{pk} = F_{\text{CRS}}(s) \in \mathbb{F}_2^{424}$ (**`53 B` exact**) and $k = G_{\text{CRS}}(s) \in \mathbb{F}_2^{256}$ simultaneously achieves:
     - **Dinur (2021) preimage hardness:** **`196.92 bits`** classical (`132.0 bits` Grover);
     - **Boolean Hybrid-XL ($\omega = 2.0$, zero row-weight factor):** **`208.39 bits`** classical and **`135.34 bits` Quantum**;
     - **Joint QUAD-PRG Decisional Security** $(F_{\text{CRS}}(s), G_{\text{CRS}}(s)) \approx_c (U_{424}, U_{256})$ ($n = 264, m = 680$): **`167.77 bits` classical** and **`130.44 bits >= 128 bits` Quantum**;
     - **Malicious-PK Collision Resistance:** $m - (n - 1) = 424 - 263 = \mathbf{161.0\text{ bits}}$ against `ZD-P5C-MQ-DIFFCOLL`, **`212.0 bits`** birthday (`141.3 bits` Q-BHT);
     - **Honest-PK Unconditional Uniqueness:** $\Pr[\exists s' \neq s_0 : F_{\text{CRS}}(s') = F_{\text{CRS}}(s_0)] \le 2^{264 - 424} = \mathbf{2^{-160} \ll 2^{-128}}$.
3. **CRITICAL Zero-Day `ZD-P5C-LRS-A3-SINGULAR` (Square-$A_3$ Left-Nullspace Key Recovery & $\mathrm{GL}_{256}$ LPN Trap in `Mod232`):**
   - In `Mod232` tags $I = A_3(\mathsf{scope})\mathbf{z}_2((M_x k) \oplus v_x) \oplus C_3(\mathsf{scope})k$, a random square $A_3 \in \mathbb{F}_2^{256 \times 256}$ (`w_3 = 129`) is **singular with probability $\approx 71.1\%$** (`226/315 = 71.75%` live). Any $v^T A_3 = \mathbf{0}$ annihilates `Mod232` identically, leaking noise-free linear equations $(v^T C_3) k = v^T I$ and recovering **all `256/256` bits of $k$ in `315` random scopes** (`< 128` chosen scopes!).
   - **LPN Patch Trap:** Constraining $A_3 \in \mathrm{GL}_{256}(\mathbb{F}_2)$ **still fails**, because exact 10-bit `Mod232` has $\Pr[z_{2,i} = 0] = \frac{683}{1024} \approx \frac{2}{3}$ (`bias = -1/3`), so $A_3^{-1} I = \mathbf{z}_2 \oplus (A_3^{-1} C_3) k$ leaks `256` LPN equations/scope at $\eta = 341/1024$!
   - **Dual Cure:** (a) In `InkPool-LRS`, **drop `Mod232` completely** in favor of a **2-lane, 3-round, coupled-$\mathrm{GL}_{256}(\mathbb{F}_2)$ per-round-scope-tweaked `Rain-128` Davies–Meyer tag (`774` bits vs `2,816` bits)**; (b) in standalone Phase 3 [`Colloid-VRF`](../../phase3_paradigm/prototype/python/colloid_vrf.py), **retire/block** square `256 × 256` `COLLOID_VRF_128` by default in both Python and Rust and introduce versioned rectangular **`COLLOID_VRF_128_V2`** ($256 \times 1024$, `Section 3.0`, while recommending `Rain256-DM` for production VRF deployment pending an overlapping-input fixed-weight piling-up proof).
4. **Merkle-in-ZK Scaling Wall (`Lemma H3-M`) $\to$ `H3.4` Implicit-Wire 4D Tensor One-Hot Selector (`3,890 B < 3.9 KB` at $R = 2^{20}$):**
   - Hashing 512 bits/level with 3-round `RainJive-256` costs `2,061` witness bits/level (`28,148 B` at $R = 1024$; extrapolated **`48,756 B`** Merkle comparator at $R = 2^{20}$). Replacing Merkle paths with a **degree-4 implicit-wire $32^4$ tensor one-hot selector (`128` witness bits)** and **two independently weighted `GF(2^128)` QuickSilver lanes (`GF(2^128) x GF(2^128)`)** shrinks signatures to **`3,890 B` constant for ALL $2 \le R \le 1{,}048{,}576$ (`12.53×` smaller than the extrapolated `48,756 B` comparator at $R = 2^{20}$, `7.24×` smaller at $R = 1024$!)** with full **`251.19 b >= 128 b` Stage-1 union** (`APP-P6-H34-STAGE1-CHI128` closed!).
5. **Envoy Pairwise Orthogonality & Non-Full Ring Zero-Slot Guards (`0` Extra Witness Bits, `0` Extra Bytes):**
   - Over $\mathrm{char}(\mathbb{F}_{2^{128}}) = 2$, $\bigoplus_{a=0}^{31} e^{(d)}_a = 1$ allows odd-weight-3 vectors $e^{(d)}$, enabling 3-key XOR forgeries $\mathsf{pk}_0 \oplus \mathsf{pk}_1 \oplus \mathsf{pk}_2 = F_{\text{CRS}}(s^*)$ (`passes = True` live when unpatched!), while $F_{\text{CRS}}(\mathbf{0}) = \mathbf{0}$ enables out-of-bounds $i \ge R$ forgeries if $[R, 2^{20})$ is unconstrained. Adding the `1,984` degree-2 equations $e^{(d)}_a \cdot e^{(d)}_b = 0$ ($a < b$) and $\le 4$ prefix bound guards ($i < R$) blocks both with **`100%` (`64/64`) rejection** and **`0 B` overhead**.
6. **Even-Order Degree-4 $B_3$ Deanonymization Trap, Two-Lane `GF(2^128) x GF(2^128)` 3-VOLE-Mask HVZK (`Lemma P5C-4`), & Immutable Ring Tensor:**
   - Because tensor order $4$ is even in characteristic 2 ($\bigoplus_{d=0}^3 \Delta \mathsf{PK}_\pi = 0$), the unmasked $X^3$-coefficient equals the Verifier-computable 4-fiber sum $B_3 = \bigoplus_{d=0}^3 \bigoplus_{a=0}^{B-1} Q^{(d)}_a \mathsf{PK}_{\pi[d \leftarrow a]}$, identifying $\pi$ with **`100%` (`16/16`) accuracy**! Masking BOTH independently weighted `GF(2^128)` QuickSilver lanes $(B_0^{(\ell)}..B_3^{(\ell)})$ ($\ell \in \{0, 1\}$, product algebra $\mathbb{F}_{2^{128}} \times \mathbb{F}_{2^{128}}$ — NOT a single field $\mathbb{F}_{2^{256}}$) via `6` independent VOLE correlations (`96 B` `A_1..A_3`) + `256-bit` widened `H_chk` (`251.19 b` complete Stage-1 union) + oblivious Four-Russians scan (`CT-P5C-LRS-SIGNER-IDX-LOAD` closed) + immutable `bytes`-backed digest-bound `PrecomputedRingTensor` (`APP-P5C-PRECOMP-TENSOR-MUT` closed) achieves full HVZK and $\ge 128$-bit multi-witness soundness at **`3,890 B < 3.9 KB` exact**.
7. **Zero-Day `ZD-P5C-RAIN128-EVENMANSOUR-CARRYRESET` (Round-0-Only WOTS Slot Tweaking + Carry-Reset):**
   - In multi-slot Davies–Meyer WOTS ($Q_{\max} = 256$), Round-0-only slot tweaking collapses all slots into $\pi_i(U) \oplus U = Y_{\mathsf{idx},i} \oplus c_{0,i} \oplus t_{\mathsf{idx}}$; targeting checksum bit 6 (`chain 142`) across $\mathbb{E}[M] = 199.63$ slots with $\mathrm{wt}_H(h^*) = 63$ ($C^* = 192 = \texttt{11000000}_2$) breaks classical OMUF in $2^{120.37} < 2^{128}$. Injecting round-distinct $t_{r, \mathsf{idx}} = M_{\text{slot}, r} \cdot \mathrm{bits}(\mathsf{idx})$ across **all 3 rounds** $r \in \{0, 1, 2\}$ restores **`128.0-bit` classical OMUF** at `0` byte/gate cost.
8. **Lemma P5C-2 (ROS/Wagner Immunity in `InkPool-Blind-Sign-128`):**
   - 2-move Fischlin `Commit -> Sign_iss -> User-VOLEitH` over a **`53 B` Signer PK** (`32 B` `BlindReq`, `2,594 B` `BlindResp`, `0` aborts) eliminates Benhamouda et al. (EUROCRYPT 2021) ROS attacks completely.

---

## 2. Shared Algebraic & Arithmetization Foundation Over $\mathbb{F}_{2^{128}}$

### 2.1 Total Abort-Free Nyberg Inversion Gadget Over $\mathbb{F}_{2^{128}}$

Let $\mathbb{F}_{2^{128}} = \mathbb{F}_2[X] / (X^{128} + X^7 + X^2 + X + 1)$ (`0x87`).

**Lemma P5C-3 (Deterministic Zero-Abort Total Nyberg S-Box Gadget).** *For any input $X \in \mathbb{F}_{2^{128}}$, introduce witness wires $(Y \in \mathbb{F}_{2^{128}},\; z \in \mathbb{F}_2)$ (`129` witness bits) and enforce the three constraints over $\mathbb{F}_{2^{128}}$:*
$$E_1:\; X \cdot Y \oplus z \oplus 1 = 0, \qquad E_2:\; X \cdot z = 0, \qquad E_3:\; Y \cdot z = 0.$$
*Then for **every** $X \in \mathbb{F}_{2^{128}}$ (including $X = 0$), there exists a **unique** valid witness $(Y, z) \in \mathbb{F}_{2^{128}} \times \mathbb{F}_2$, namely $Y = X^{2^{128}-2}$ and $z = \mathbf{1}_{[X = 0]}$.*

**Proof.** Since $z \in \{0, 1\} \subset \mathbb{F}_{2^{128}}$: if $X \neq 0$, $E_2 \implies z = 0$ and $E_1 \implies Y = X^{-1} = X^{2^{128}-2}$; if $X = 0$, $E_1 \implies z = 1$ and $E_3 \implies Y = 0 = 0^{2^{128}-2}$. *(Note on Subfield-TCitH Compatibility: because $\gcd(128, 136) = 8 \implies \mathbb{F}_{2^{128}} \not\subseteq \mathbb{F}_{2^{136}}$, native $\mathbb{F}_{2^{128}}$ Nyberg gates require QuickSilver over $\mathbb{F}_{2^{128}}$, whereas $\mathbb{F}_{2^{136}}$ TCitH requires substituting $\mathbb{F}_{2^{136}}$ `Rain-136` S-boxes at `137` bits/S-box.)* $\blacksquare$

### 2.2 Degree-4 QuickSilver 3-VOLE-Mask HVZK (`Lemma P5C-4`)

**Lemma P5C-4 (Even-Order $B_3$ Deanonymization Obstruction & 3-VOLE-Mask Degree-4 HVZK).** *In a degree-4 QuickSilver system over $\mathbb{F}_{2^{128}}$ proving $\bigoplus_{i=0}^{R-1} (\prod_{d=0}^3 e^{(d)}_{i_d}) \mathsf{PK}_i = F_{\text{CRS}}(s)$, let $P(X) = B_0 \oplus B_1 X \oplus B_2 X^2 \oplus B_3 X^3$ be the $\chi$-batched constraint polynomial evaluated on $P_{w}(X) = V_w \oplus w X$:*
1. *Because $4$ is even in characteristic 2, for any one-hot index $\pi = (\pi_0, \pi_1, \pi_2, \pi_3)$, substituting $V^{(d)}_a = Q^{(d)}_a \oplus e^{(d)}_a \Delta$ into $B_3 = \bigoplus_{d=0}^3 \bigoplus_{a=0}^{B-1} V^{(d)}_a \mathsf{PK}_{\pi[d \leftarrow a]}$ cancels $\bigoplus_{d=0}^3 \Delta \mathsf{PK}_\pi = 0$, leaving $B_3 = \bigoplus_{d=0}^3 \bigoplus_{a=0}^{B-1} Q^{(d)}_a \mathsf{PK}_{\pi[d \leftarrow a]}$, which allows the Verifier to identify $\pi$ deterministically with probability $1.0$.*
2. *Given **three** independent VOLE correlations $Q^*_r = V^*_r \oplus U^*_r \Delta$ ($r \in \{1, 2, 3\}$), setting*
   $$A_0 = B_0 \oplus V^*_1, \quad A_1 = B_1 \oplus U^*_1 \oplus V^*_2, \quad A_2 = B_2 \oplus U^*_2 \oplus V^*_3, \quad A_3 = B_3 \oplus U^*_3$$
   *satisfies $A_0 = (Q_{\text{poly}} \oplus Q^*_1 \oplus Q^*_2 \Delta \oplus Q^*_3 \Delta^2) \oplus A_1 \Delta \oplus A_2 \Delta^2 \oplus A_3 \Delta^3$ identically, and $(A_1, A_2, A_3)$ is computationally indistinguishable from $U_{384}$ given $(\Delta, Q_{\text{wit}}, Q^*_{1..3})$.*

**Proof.** Sequential conditioning from top degree down: $U^*_3$ masks $B_3$ uniformly; conditioning on $(A_3, Q^*_3)$ fixes $(U^*_3, V^*_3)$ while leaving $(U^*_1, U^*_2)$ independent pseudorandom; $U^*_2$ masks $B_2 \oplus V^*_3$; conditioning on $(A_2, Q^*_2)$ fixes $(U^*_2, V^*_2)$ while leaving $U^*_1$ independent pseudorandom to mask $B_1 \oplus V^*_2$; and $A_0$ is uniquely determined by the verification equation. $\blacksquare$

---

## 3. Phase 3 `Colloid-VRF-128` Formal Erratum & Protocol 1: `InkPool-LRS-Tensor-128` (`H3.4`)

### 3.0 Formal Phase 6.1 Erratum & Production Deprecation of Phase 3 `Colloid-VRF-128` (`APP-P3-COLLOID-PROD-UNPATCHED`)

In standalone Phase 3 [`Colloid-VRF`](../../phase3_paradigm/prototype/python/colloid_vrf.py) ([`colloid_vrf.rs`](../../phase3_paradigm/prototype/inkpool_v3_rs/src/colloid_vrf.rs)), square $256 \times 256$ `COLLOID_VRF_128` (`m2_units = 256, w3_odd = 129, r_out_bits = 256`) is **formally retired/deprecated and blocked by default** in both Python (`ColloidVRF.__init__` raises `ValueError` unless `allow_retired_square_for_audit=True`) and Rust (`#[deprecated]`, `ColloidVrf::new` asserts/panics on the retired square profile unless historical audit replay uses `new_retired_legacy_audit_only`), and superseded by the versioned rectangular profile **`COLLOID_VRF_128_V2`** (`m2_units = 1,024, d2_degree = 10, w3_odd = 513, r_out_bits = 256`, default in `ColloidVRF()`):
- **Live Production-Constructor Full-Rank Verification:** Instantiating `ColloidVRF(COLLOID_VRF_128_V2)` directly and checking `_derive_public_circuit(pk, alpha)` across `16` distinct scopes yields **`16/16` full row-rank `256 × 1,024` `A_3` matrices** (`0` left-kernel equations; identical live test in Rust `colloid_vrf::tests::test_colloid_vrf_128_v2_rectangular_production_roundtrip_and_full_rank_a3`).
- **Exact Uniform-Matrix Probability Bounds (Correcting Phase 5.1's `<-530` Typo):** For an idealized matrix with independent uniform binary rows $A_3 \in \mathbb{F}_2^{256 \times 1024}$:
  - Exact full-row-rank probability is $\prod_{j=0}^{255}(1 - 2^{j - 1024}) > 1 - 2^{-768}$.
  - Exact minimum-distance volume union exponent for weight $\le 80$ is:
    $$\log_2\!\left(2^{-768}\sum_{w=0}^{80}\binom{1024}{w}\right) \;=\; \mathbf{-367.2714} \qquad (\text{correcting Phase 5.1's typo } {< -530}).$$
- **Explicit Distributional & Overlapping-Input Caveats (Recommending `Rain256-DM` for Production VRFs):**
  1. *Fixed-weight row law:* `COLLOID_VRF_128_V2` samples fixed-weight-`513` rows rather than i.i.d. uniform binary rows; transferring the `-367.2714` uniform-matrix minimum-distance bound to the fixed-weight-`513` distribution requires a separate fixed-weight analysis.
  2. *Overlapping-input `Mod232` dependency:* Each 10-bit `Mod232` unit has `683/1024` zeros $\implies$ exact single-unit Walsh bias `|683/1024 - 341/1024| = 171/512`. Under an **independence heuristic**, `81` independent units damp the bias to $(171/512)^{81} = \mathbf{2^{-128.154}}$. However, because the `1,024` `Mod232` units reuse 10-element subsets of the same `256` input coordinates, minimum row-space Hamming weight alone does not formally justify multiplying individual unit biases. Accordingly, for production VRF deployment we recommend adopting **`Rain256-DM`** (as in `InkPool-LRS-Tensor-128`) rather than relying solely on `Mod232`.

### 3.1 Formal Specification of `InkPool-LRS-Tensor-128` (`INKPOOL_LRS_128`, `3,890 B < 3.9 KB` up to $R = 2^{20}$)

Fix public CRS maps expanded via `SHAKE256`:
- Unstructured quadratic key-and-PRF generator $(F_{\text{CRS}}, G_{\text{CRS}}): \mathbb{F}_2^{264} \to \mathbb{F}_2^{424} \times \mathbb{F}_2^{256}$;
- `Rain256-DM` linkability tag engine ($r_{\text{tag}} = 3$ rounds, `2` $\mathbb{F}_{2^{128}}$ Nyberg S-boxes/round = `774` witness bits, dense invertible $M_0, M_1, M_2 \in \mathrm{GL}_{256}(\mathbb{F}_2)$ via `U_2 L U_1`).

**Algorithms (`InkPool-LRS-Tensor-128`):**
1. **`LRS.KeyGen()`:** Sample $s \xleftarrow{\$} \mathbb{F}_2^{264}$; evaluate $(\mathsf{pk}, k) = (F_{\text{CRS}}(s), G_{\text{CRS}}(s))$; output **`pk` (`53 B` exact)** and $\mathsf{sk} = (\mathsf{sk}_{\text{master}}, \mathsf{seed}_s, \mathsf{pk})$ (`117 B`).
2. **`LRS.Sign(sk, pi, R, scope, m)`:**
   - Validate canonical distinct-PK ring $\mathcal{R} = (\mathsf{pk}_0, \dots, \mathsf{pk}_{R-1})$ ($2 \le R \le 32^4 = 1{,}048{,}576$, encapsulated inside an immutable digest-verified `PrecomputedRingTensor`) and check $\mathsf{pk}_\pi = \mathsf{pk}_{\text{own}}$ via an **oblivious full-ring linear scan** (`0` secret-indexed memory loads, closing `CT-P5C-LRS-SIGNER-IDX-LOAD`).
   - Derive **per-round scope tweaks** $(T_0(\mathsf{scope}), T_1(\mathsf{scope}), T_2(\mathsf{scope})) \in (\mathbb{F}_2^{256})^3$ from `SHAKE256("InkPool-LRS-Tensor-Scope|" || crs_dom || scope)` and evaluate the deterministic **`32 B` linkability tag**:
     $$I \;=\; M_2\Bigl(S\bigl(M_1(S(M_0(S(k \oplus T_0(\mathsf{scope}))) \oplus T_1(\mathsf{scope}))) \oplus T_2(\mathsf{scope})\bigr)\Bigr) \;\oplus\; k \;\in\; \mathbb{F}_2^{256}.$$
   - Encode $\pi = \sum_{d=0}^3 \pi_d 32^d$ into four 32-bit one-hot vectors $e^{(d)}_a = \mathbf{1}_{[a = \pi_d]}$ (`128` bits total), forming the **`1,166`-bit (`146 B`) explicit witness** $w = (s \;(264\text{b}) \| e^{(0..3)} \;(128\text{b}) \| \mathsf{wit}_{\text{Rain256}} \;(774\text{b}))$.
   - Prove in **one zero-abort degree-4 VOLEitH QuickSilver proof over two independently weighted `GF(2^128)` lanes (`GF(2^128) x GF(2^128)`, product algebra with zero divisors rather than a single field)** (`tau = 7, K = [17^3, 16^4], B_chal = 115, T_open = 104, w_grind = 15, h_chk = 256 b, n_qs_lanes = 2, n_qs_masks = 6 [768 b], A_1..A_3 = 96 B`) over implicit degree-2 $(F_{\text{CRS}}(s), G_{\text{CRS}}(s))$:
     1. **Strict Integer One-Hotness (`2,116` eqs, `0` extra bytes):** For $d \in \{0..3\}$: $\bigoplus_{a=0}^{31} e^{(d)}_a \oplus 1 = 0$ (`deg 1`), $e^{(d)}_a(e^{(d)}_a \oplus 1) = 0$ (`deg 2`), and **Envoy Pairwise Orthogonality** $e^{(d)}_a \cdot e^{(d)}_b = 0$ for all $0 \le a < b < 32$ (`1,984` `deg 2` eqs).
     2. **Non-Full Ring Prefix Bound ($R < 2^{20}$, $\le 4$ eqs of `deg <= 4`, `0` extra bytes):** For $R = \sum_{d=0}^3 q_d 32^d$, forbid lexicographic prefixes $> (q_3, q_2, q_1, q_0)$ and $\ge q_0$ at $d=0$.
     3. **Degree-4 Implicit-Wire Tensor Key Binding (`4` packed $\mathbb{F}_{2^{128}}$ `deg 4` eqs):** $\bigoplus_{i=0}^{R-1} \bigl(\prod_{d=0}^3 e^{(d)}_{i_d}\bigr) \mathsf{PK}_i \oplus F_{\text{CRS}}(s) = 0$, evaluated via **8-bit Four-Russians LUT** on $i_0$ (`0` $\mathbb{F}_{2^{128}}$ muls!) + associative contraction on $(i_1, i_2, i_3)$ (`135,296` $\mathbb{F}_{2^{128}}$ muls at $R = 2^{20}$) + 5-point Vandermonde interpolation on `{0, 1, X, X + 1, X^2}`.
     4. **`Rain256-DM` Tag Verification (`20` eqs of `deg <= 3`):** Round-0 Nyberg gates on $K_\ell \oplus T_{0,\ell}$ (`deg 3`), Rounds 1–2 Nyberg gates (`deg 2`), and feedforward $M_2(Y_2) \oplus K \oplus I = 0$ (`deg 2`).
   - Output **`sig = I (32 B) || Proof_Deg4VOLEitH (3,858 B) = 3,890 B` (`3.80 KiB < 3.9 KB` exact for ALL $2 \le R \le 2^{20}$!)**.
3. **`LRS.Verify(R, scope, m, sig)` & `LRS.Link(sig_1, sig_2)`:** Verify distinct canonical PKs (and `PrecomputedRingTensor` digest integrity), run 2-lane degree-4 VOLEitH verification (`contract_ring_tensor_eval`), and link via `hmac.compare_digest(sig_1[:32], sig_2[:32])`.

### 3.2 Exact Security Reductions (Theorem P5C-1 — Updated for 2-Lane `InkPool-LRS-Tensor-128`)

**Theorem P5C-1 (Anonymity, Chosen-Key Linkability, Unforgeability & Non-Frameability of `InkPool-LRS-Tensor-128`).**
1. **Computational Anonymity (Multi-Scope Active Signing Oracle):**
   - *Hybrid 1 (2-Lane 3-Mask Degree-4 VOLEitH HVZK, `Lemma P5C-4`):* Circuit topology, wire count (`1,166` bits), and proof size (`3,890 B`) are 100% independent of $\pi$ and $R$; `d_0` is masked by $u_0$, and both lanes' $(A_1^{(\ell)}, A_2^{(\ell)}, A_3^{(\ell)})$ are masked by $(U^{*(\ell)}_1, U^{*(\ell)}_2, U^{*(\ell)}_3)$ (`6` VOLE masks).
   - *Hybrid 2 (QUAD-PRG Indistinguishability):* Replace $(\mathsf{pk}_{i_b}, k_{i_b})$ with uniform $(\mathsf{pk}^*_{i_b}, k^*_{i_b}) \xleftarrow{\$} \mathbb{F}_2^{424} \times \mathbb{F}_2^{256}$ (`167.77b` C / **`130.44b >= 128b` Q**).
   - *Hybrid 3 (`Rain256-DM` Concrete Related-Scope PRF Assumption):* Because $M_0, M_1, M_2 \in \mathrm{GL}_{256}(\mathbb{F}_2)$ couple both 128-bit lanes across 6 Nyberg S-boxes (`768` vars, `3,840` `5m`-XSL eqs $\implies$ **`301.05b` XSL**) and round-distinct tweaks $T_{0..2}(\mathsf{scope})$ enter inside non-linear inversions (defeating the single-permutation Even–Mansour shift), we assume related-scope PRF security of this concrete 3-round tweakable family so $I^*$ is indistinguishable from $U_{256}$.
2. **Chosen-Key Linkability (Zero Merkle-Collision Surface & Complete `251.19 b` Stage-1 Union!):**
   - Stage-1 consistency uses a **`256-bit` widened `H_chk`** AND **two independently weighted `GF(2^128)` batching lanes $(\chi^{(0)}, \chi^{(1)}) \in \mathbb{F}_{2^{128}}^{N_{\text{eq}}} \times \mathbb{F}_{2^{128}}^{N_{\text{eq}}}$** (joint annihilation $2^{-128} \cdot 2^{-128} = 2^{-256}$ via independent lane batching over the product algebra $\mathbb{F}_{2^{128}} \times \mathbb{F}_{2^{128}}$), bounding the complete Stage-1 union (both repetition-pair `H_chk` collisions AND per-candidate residual annihilation) across $\tau = 7$ by:
     $$\binom{7}{2} \cdot 2^{-256} + 7 \cdot 2^{-256} \;=\; 28 \cdot 2^{-256} \;=\; \mathbf{2^{-251.1926}} \qquad (\text{closing }\texttt{APP-P6-H34-STAGE1-CHI128}!).$$
     Stage-2 degree-4 soundness satisfies $4 / 2^{115 + 15} = \mathbf{2^{-128.00}}$ exact (`128f`: $\tau = 11$, Stage-1 union `249.96 b`, Stage-2 `128.00 b`).
   - By strict integer one-hotness ($e^{(d)}_a e^{(d)}_b = 0 \land \bigoplus_a e^{(d)}_a = 1$) and prefix guards ($i < R$), every extracted witness selects a **unique integer index $\pi^{(a)} \in \{0, \dots, R-1\}$ as an exact algebraic identity** $F_{\text{CRS}}(s^{(a)}) = \mathsf{pk}_{\pi^{(a)}}$ (**zero Merkle hash collision term!**). Across $R + 1$ distinct tags on size-$R$ ring $\mathcal{R}$, Pigeonhole forces $F_{\text{CRS}}(s^{(a)}) = F_{\text{CRS}}(s^{(b)})$ with $s^{(a)} \neq s^{(b)}$ (`161.0b` DiffColl, `212.0b` Birthday)!
3. **Unforgeability & Non-Frameability:**
   - Forging on an honest ring of size $R \le 2^{20}$ directly extracts $s^*$ with $F_{\text{CRS}}(s^*) = \mathsf{pk}_{\pi^*}$ for $\pi^* \in [0, R)$, inverting $(264 \to 424)$ $\mathbb{F}_2$-MQ (`196.92b` Dinur; even subtracting $\log_2(2^{20}) = 20$ multi-target bits leaves **`176.92b` classical** / **`122–135b` Q**!). Framing an honest user requires either inverting $F_{\text{CRS}}$ (`196.92b`), finding a second preimage on $G_{\text{CRS}}$ (`256b`), or colliding 256-bit `Rain256-DM` (`128.0b` birthday). $\blacksquare$

---

## 4. Protocol 2: `InkPool-Blind-Sign-128` (Abort-Free, ROS-Immune PQ Blind Signature)

### 4.1 Formal Specification & Trapdoorless Lower Bound

**Theorem P5C-2A (Trapdoorless Blind-Issuance Circuit Lower Bound & `Lemma H3-W`).** *In any single-prover 0-ring, 0-lattice, 0-trapdoor Fischlin blind signature (`Commit -> Sign_iss -> User-VOLEitH`) at security level $\lambda = 128$ bits, witness-ownership dichotomy (`Lemma H3-W`) forces the Signer's contribution to be a publicly verifiable certificate inside the User's witness binding $\ge \lambda$ bits of post-committed eTCR digest $h = H(R_{\text{iss}}, \mathsf{com})$ via non-linear aggregation.* *(Escaping this single-prover wall via interactive 2PC signing is explored in Phase 6 `H3.1` `InkPool-Blind-2PC-128`.)*

**Construction (`InkPool-Blind-Sign-128`, `PK = 53 B`, `0` Aborts, `2` Moves):**
1. **`Blind.KeyGen()` (`PK = 53 B`):**
   - Sample `sk_seed, x_mq_seed` $\xleftarrow{\$} \{0,1\}^{256}$. Evaluate `InkPool-v4-MQ2` identity $y_{\text{mq}} = F_{\text{MQ2}}(x_{\text{mq}}) \in \mathbb{F}_2^{168}$ (`21 B`) and $\mathsf{pk\_seed} = \mathrm{SHAKE256}(\text{"InkPool-Blind-PKSeed|"} \| \mathsf{crs\_dom} \| y_{\text{mq}}, 32)$.
   - For each one-time slot $\mathsf{idx} \in \{0, \dots, 2^{D_{\text{iss}}} - 1\}$ ($D_{\text{iss}} = 8 \implies Q_{\max} = 256$): expand $R_{\text{iss, idx}} \in \{0,1\}^{256}$ and $144$ chain seeds $X_{\text{idx}, 0..143} \in \mathbb{F}_{2^{128}}^{144}$; evaluate 3-round **per-round slot-and-chain-tweaked** `Rain-128`
     $$Y_{\mathsf{idx}, i} = M_2\Bigl(S\bigl(M_1(S(M_0(S(X_{\mathsf{idx}, i} \oplus c_{0,i} \oplus t_{0,\mathsf{idx}})) \oplus c_{1,i} \oplus t_{1,\mathsf{idx}})) \oplus c_{2,i} \oplus t_{2,\mathsf{idx}}\bigr)\Bigr) \oplus X_{\mathsf{idx}, i}, \qquad t_{r, \mathsf{idx}} := M_{\text{slot}, r} \cdot \mathrm{bits}(\mathsf{idx}) \in \mathbb{F}_2^{128}$$
     for $r \in \{0, 1, 2\}$; compress $(R_{\text{iss, idx}} \| Y_{\text{idx}, 0..143})$ via `16-to-2` 2-round `RainWide` into $\mathsf{leaf}_{\text{idx}} \in \{0,1\}^{256}$; and aggregate into $\mathsf{root}_{\text{iss}} \in \{0,1\}^{256}$ (`32 B`) via address-tweaked 3-round `RainJive-256`. Output **`pk_S = y_mq (21 B) || root_iss (32 B)` (`53 B` exact)**.
2. **`Blind.UserBlind(pk_S, m)` (`BlindReq = 32 B`):** Sample $r_{\text{blind}} \xleftarrow{\$} \{0,1\}^{256}$, compute $m_{\text{dig}} = \mathrm{SHAKE256}(\text{"InkPool-Blind-Msg|"} \| \mathsf{pk}_S \| m, 32)$, and output **`com = RainJive256(m_dig, r_blind)` (`32 B`)**.
3. **`Blind.SignerSign(sk_S, com)` (`BlindResp = 2,594 B`, `0` Aborts):** Allocate $\mathsf{idx} \leftarrow \mathsf{next\_idx}++$; compute `136-bit` eTCR $h = \mathrm{RainJive}_{256}(R_{\text{iss, idx}}, \mathsf{com})_{[0..135]}$ and `8-bit` bitwise-NOT checksum $C = 255 - \operatorname{wt}_H(h)$, forming $\mathbf{b} = (h \| C) \in \{0,1\}^{144}$; reveal $S_i = X_{\text{idx}, i}$ if $b_i = 1$ else $Y_{\text{idx}, i}$ (`2,594 B`).
4. **`Blind.UserUnblind(user_state, blind_resp)` & `Blind.Verify(pk_S, m, Sigma)`:** Verify `blind_resp` out-of-circuit before outputting, then emit a fresh local VOLEitH QuickSilver proof $\Sigma$ (`3,138` $\mathbb{F}_{2^{128}}$ mul gates + `4` linear eqs, `164,162` witness bits = `20,521 B`, **`Sig = 166,364 B`** at $\tau = 8$ / `228,199 B` at $\tau = 11$).

### 4.2 Exact Security Reductions (Theorem P5C-2B: Malicious-Signer Blindness & ROS-Immune OMUF)

**Theorem P5C-2B.**
1. **Malicious-Signer Blindness:** Pre-unblind out-of-circuit verification eliminates selective-failure witness oracles; VOLEitH HVZK removes all witness dependence from $(\Sigma(m_0), \Sigma(m_1))$; and `RainJive-256` PRF hiding masks $(m_0, m_1)$ inside $(\mathsf{com}_0, \mathsf{com}_1)$.
2. **Concurrent ROS-Immune OMUF (`128.0b` Classical, NIST Category 1 Quantum):** Across $Q \le 256$ concurrent queries, $Q + 1$ valid signatures on distinct messages extract $Q + 1$ distinct commitments $\mathsf{com}^*_a$, forcing either (Case A) inversion of an unqueried `Rain-128` chain ($C^* \ge 119 > 0 \implies \mathbf{b}^* \neq \mathbf{0}$), (Subcase B1) a `136-bit` post-committed eTCR collision across $Q \le 256$ slots ($2^{136}/256 = \mathbf{2^{128.0}}$), or (Subcase B2) inversion of a per-round slot-tweaked 3-round `Rain-128` chain ($M = 1$ target per $(i, \mathsf{idx})$ via non-linear $t_{1,\mathsf{idx}}, t_{2,\mathsf{idx}}$, closing `ZD-P5C-RAIN128-EVENMANSOUR-CARRYRESET` $\implies$ **`128.0 bits` classical**; `166.64b` `5m`-XSL / `167.6b` Yang–Zheng–Yang *ASIACRYPT 2025*; NIST Cat-1 WOTS quantum security). $\blacksquare$

---

## 5. Master Parameter, Gate-Count & Bandwidth Summary Table

| Protocol / Variant | Ring / Cap | `PK` (B) | Tag / Comm (B) | Witness (`bits` / `B`) | Constraints / Mul Work | Constant `Sig` (B / KiB) | ROM / Alg Security Floor | Aborts |
| :--- | :---: | ---: | :---: | ---: | ---: | ---: | :---: | :---: |
| `TRAP_MQ2_168x168_LRS` | Any $R$ | `53` | `32` | — | — | — | **`1.0 b` DiffColl (`5 ms` kill!)** | — |
| `TRAP_MQ2_168_to_424` | Any $R$ | `53` | `32` | — | — | — | **`115.39 b` C / `87.34 b` Q (`<128b`)** | — |
| `ZD_Mod232_Square256_A3` | Any $R$ | `53` | `32` | — | — | — | **`0 b` (`315` scopes exact `256b` $k$ rec!)** | — |
| `TRAP_Tensor_NoOrthogonality` | $R \ge 4$ | `53` | `32` | — | — | — | **`0 b` (char-2 weight-3 XOR forgery!)** | — |
| `TRAP_Deg4_UnmaskedB3` | Even order | `53` | `32` | — | — | — | **`0 b` (`16/16` exact $\pi$ deanonymization!)** | — |
| `ZD_Rain128_Round0Only_SlotTweak` | $Q_{\max}=256$ | `53` | `Req 32 / Resp 2,594` | — | — | — | **`120.37 b` Even–Mansour + CarryReset** | — |
| *Extrapolated P5 Merkle-LRS ($R=8/64/1024/2^{20}$)* | *Merkle $O(\log R)$* | *`53`* | *`Tag = 32`* | *`1,437..5,816 B`* | *`O(\log R)` S-boxes* | *`13,724..48,756 B` (extrapolated at $2^{20}$)* | *Retired for `H3.4`* | *`0`* |
| **`InkPool-LRS-Tensor-128` ($R = 8$)** | $R = 8$ | **`53`** | `Tag = 32` | **`1,166 b` / `146 B`** | `2,146` 2-lane deg-4 eqs | **`3,890 B` (`3.80 KiB`, `-71.7%`)** | **`251.19 b` S1 / `128.0 b` S2 / `161.0 b` DiffColl / `130.44 b` Q** | **`0`** |
| **`InkPool-LRS-Tensor-128` ($R = 64$)** | $R = 64$ | **`53`** | `Tag = 32` | **`1,166 b` / `146 B`** | `2,146` 2-lane deg-4 eqs | **`3,890 B` (`3.80 KiB`, `-80.5%`)** | **`251.19 b` S1 / `128.0 b` S2 / `161.0 b` DiffColl / `130.44 b` Q** | **`0`** |
| **`InkPool-LRS-Tensor-128` ($R = 1024$)** | $R = 1024$ | **`53`** | `Tag = 32` | **`1,166 b` / `146 B`** | `2,146` 2-lane deg-4 eqs | **`3,890 B` (`3.80 KiB`, `-86.2%`)** | **`251.19 b` S1 / `128.0 b` S2 / `161.0 b` DiffColl / `130.44 b` Q** | **`0`** |
| **`InkPool-LRS-Tensor-128` ($R = 2^{20}$)** | **$R = 1{,}048{,}576$** | **`53`** | `Tag = 32` | **`1,166 b` / `146 B`** | `2,142` eqs (`135,296` 4R muls) | **`3,890 B` (`3.80 KiB`, `12.53×`!)** | **`251.19 b` S1 / `128.0 b` S2 / `161.0 b` DiffColl / `130.44 b` Q** | **`0`** |
| `InkPool-LRS-128f` ($2 \le R \le 2^{20}$) | `tau=11` fast | `53` | `Tag = 32` | `1,166 b` / `146 B` | `2,142..2,146` 2-lane eqs | **`5,162 B` (`5.04 KiB` constant)** | `249.96 b` S1 / `128.0 b` S2 / `161.0 b` DiffColl / `130.44 b` Q | `0` |
| **`InkPool-Blind-Sign-128`** | $Q_{\max} = 256$ | **`53`** | `Req 32 / Resp 2,594` | `164,162 b` / `20,521 B` | **`3,138`** (+`4` lin) | **`166,364 B` (`162.46 KiB`)** | **`128.0 b` ROM & OMUF (Cat-1 Q)** | **`0`** |
| `InkPool-Blind-Sign-128f` | `tau=11` fast | `53` | `Req 32 / Resp 2,594` | `164,162 b` / `20,521 B` | `3,138` (+`4` lin) | `228,199 B` (`222.85 KiB`) | `128.0 b` ROM & OMUF (Cat-1 Q) | `0` |
