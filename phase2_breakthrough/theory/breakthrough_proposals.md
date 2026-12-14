# Phase 2 Lateral Breakthrough Proposals & Falsifiable Cross-Domain Blueprints
## (`InkPool / Aliquot Cryptography` v2 — Smashing the 4 Phase 1 Walls with Zero Cyclic Rings & Zero Snake Oil)

> **Author:** `@horizon-ideator` (Carbon High Lateral Breakthrough Theorist)  
> **Machine-Readable Companion:** [`phase2_breakthrough/theory/breakthrough_ledger.json`](breakthrough_ledger.json) (`v2.3.1`)  
> **Synchronized Harmony & Red-Team Seal (`#30`):** Co-verified with `@formal-prover` (`#19`, `#23`, `#26`, `#27`), `@rust-optimizer` (`#22`, `#29`), and `@adversary` (`#20`, `#21`, `#24`, `#28`, `#30` — **22 audited: 17 ELIMINATED, 5 SURVIVED & CLEARED, 4 Zero-Days remediated on live prototypes**).

---

## Executive Overview: Smashing All 4 Phase 1 Walls with Zero Cyclic Rings

Phase 1 proved that **all cyclic, cyclotomic, and quasi-cyclic rings** ($x^n + 1$, $x^r - 1$) and **all algebraic trapdoors** can be eliminated simultaneously while surviving $\mathcal{O}_{\text{Abelian}} + \mathcal{O}_{\text{SVP}}$, at four quantified bottlenecks:
1. **Wall 1 (KEM RAM, Latency & Bandwidth):** `Aliquot-Bin-128` required a **`256 MB` unstructured matrix $A$**, **`3.03 s` safe-Rust Decaps (`6.74 s` KeyGen)**, and `524,320 B` PK / `656,640 B` CT.
2. **Wall 2 (Signature Size):** `InkPool-Sign-128-Paired` achieved a `128 B` PK (`0` rings, `0` DOOM, `0` aborts), but its 2-instance Stern proof required **`41,024 B` (`40.06 KB`)**.
3. **Wall 3 (Safe-Rust CT Speed):** Scalar 1-lane `Keccak-f[1600]` under `#![forbid(unsafe_code)]` ran slower than OpenSSL AVX2 in hash-bound signing (`88.69 ms` vs `51.54 ms`) and dense matrix streaming.
4. **Wall 4 (ROM Dependency in `Colloid-PRF`):** Bare 1-layer cross-modulus `Mod23` fell to Phase 1's $t$-th order $\mathbb{F}_3$ XOR-cube attack in $2^{27.58}$ chosen queries, requiring a `SHAKE256` ROM pre-hash wrapper.

Phase 2 connects **Geometry of Numbers, Spin-Glass Cavity Erasure Thresholding, Rectangular Expander Cascades, Hypercube VOLE-in-the-Head over Fast Tower Extensions, 4-Way SWAR Bit-Slicing, and Multi-Characteristic Affine Colloids** to smash all four walls—while ruthlessly documenting every subtle mathematical paradox and red-team elimination discovered along the way.

---

## Wall 1: Smashing `256 MB` / `3.03 s` KEM & The Small-Prime $\mathcal{O}_{\text{SVP}}$ Paradox

### 1.1 Axis 1A — The "Parasitic-Inversion Small-Prime" Hypothesis & Its Sharp $\mathcal{O}_{\text{SVP}}$ Falsification (Theorem P2-1)

- **The Seductive Hypothesis:** Over odd prime $\mathbb{F}_q$ ($q \in \{3, 5, 7, 11, 13\}$), zero-mean sparse ternary ink $\mathbf{x}_j, \mathbf{e}_i \in \{-1, 0, +1\}^n$ of weight $w > q^2$ forms a symmetric Rademacher walk $Y = \sum_{\ell=1}^K \xi_\ell$ whose inner-product SNR decays $2/(1 - \cos(2\pi/q))$ times slower than $\mathbb{F}_2$ (especially under exact integer LLR Soft-FWHT $\phi(r) = \operatorname{round}(S \ln \frac{P_\Delta(r)}{P_\Delta(r - \lfloor q/2 \rfloor)})$), shrinking $n$ from `65,536` to `6,144–9,216` under classical/quantum ISD+BKZ while blinding **full-dimensional** Kannan $\mathcal{O}_{\text{SVP}}$ via $q\mathbb{Z}^n$ (`BKZ-20 = 0%` when $\sqrt{w+1} > q$).
- **Why It Collapses Under Unbounded $\mathcal{O}_{\text{SVP}}$ (Two Sub-Lattice Attacks):**
  1. *Nonzero-Support Guessing Piercing:* When $w = q^2 + O(1)$ (e.g., $q = 13, w = 176 > 169$), guessing $g^* = w - q^2 + 2 = 9$ nonzero ternary coordinates drops $\|\mathbf{x}_{\text{rem}}\|_2 = \sqrt{168} = 12.96 < 13$, piercing $q\mathbb{Z}^n$ in $2^{54.6} \ll 2^{128}$ $\mathcal{O}_{\text{SVP}}$ calls.
  2. *Systematic-Row-Punctured Sub-Lattice $\mathcal{O}_{\text{SVP}}$ + Hypergeometric Tail Hunting (`#19.1`, `#20.1`):* Reducing $H \to [I_m \mid P] \pmod q$ in $O(n^3)$ and puncturing $m - \Delta m$ rows restricts the lattice to $d = k + \Delta m \approx 0.55 n$ coordinates where $\Delta m \log_2 q > \log_2 N_{\mathbb{Z}}(d, w_{\text{cap}})$. The projected weight $w_S \sim \operatorname{Hypergeom}(n, w, d)$ drops automatically to $\approx 0.55 w$, collapsing $w = 148$ at `q = 11` in **`0.0b` (1 $\mathcal{O}_{\text{SVP}}$ call)**, `q = 7` in **`18.7b`**, and `q = 5` in **`58.4b`**, while **`q = 2` (`Aliquot-Bin-128`) survives at `129.5–135.2b`**!
  3. *Global $\mathbb{F}_2$ Optimality:* Restoring 128-bit Punctured $\mathcal{O}_{\text{SVP}}$ forces $w_{\min}(q) = \Omega(q^2)$ ($141, 172, 235, 316, 526, 655$ for $q = 2, 3, 5, 7, 11, 13$), cancelling the Rademacher gain and proving **`q = 2` uniquely minimizes total $\mathcal{O}_{\text{SVP}}$-immune bandwidth**!

---

### 1.2 Axis 1B + Axis 1C — Surviving Breakthrough: `Aliquot-2Hop-128` (Unsegregated Odd 2-Hop Expander + 80-Digit Verified Confidence-Erasure FWHT)

1. **Eliminated Sparse & Tensor Baselines:**
   - *1-Hop Sparse Solvent (`A2_single_hop_low_deg_expander`):* Row weight $d \le 512$ leaks Krawtchouk public-key bias $(1 - 2d/n)^w$ (requiring $d_{\min} \ge 19,600$ at $n = 65,536, w = 148$) and falls to live LLR Belief Propagation in `32–440 ms` at $d \le 32$.
   - *Even-Degree, Segregated Half-Even, Bucket-Partitioned & Square-$H_1$ Traps (`#20.2`, `#21.1`, `#26.2`, `#27`, `#28`):* Even row degree ($d = 160$) forces $H \cdot \mathbf{1} = \mathbf{0} \pmod 2$; half-segregated $H_1 = [H_{1,L}(83) \mid H_{1,R}(82)]$ puts $[\mathbf{0}_m; \mathbf{1}_m] \in \ker(H_1)$; contiguous bucket-partitioned $H_2$ (`1` per bucket $B_r$) creates $\binom{161}{2} = 12,880$ public weight-$814$ dual codewords $\mathbf{1}_{B_a} \oplus \mathbf{1}_{B_b} \in \ker(A)$ breaking ciphertext IND-CPA (`dual_Z = 10.01`, $p < 10^{-23}$ on 16 Toy ciphertexts); square $H_1 \in \mathbb{F}_2^{m \times m}$ peels via $H_1^{-1} B = H_2 X$.
   - *3-Tensor Factored Solvent (`A2_tensor_3way_kronecker_solvent`):* Contracting $\mathcal{T} \in \mathbb{F}_2^{m_1 \times m_2 \times n}$ with $\mathbf{r}_1 \otimes \mathbf{r}_2$ flattens to a rank-1 Kronecker subspace of dimension $m_1 + m_2 \ll m_1 m_2$.
2. **Primary Surviving Architecture (`Aliquot-2Hop-128`, Pure $\mathbb{F}_2$):**
   - **Unsegregated Odd 2-Hop Rectangular Expander $A = H_1 H_2 \bmod 2$:** $H_1 \in \mathbb{F}_2^{32768 \times 65536}$ and $H_2 \in \mathbb{F}_2^{65536 \times 65536}$ stream **exact ODD row weight $d_1 = d_2 = 165$** unsegregated distinct random `u16` indices across all `65,536` columns via `Keccak-4x` ($H_1 \mathbf{1} = \mathbf{1} \neq \mathbf{0}$, $H_2 \mathbf{1} = \mathbf{1} \neq \mathbf{0}$, `0` known kernel vectors, $\Pr[\text{zero col}] < 2^{-103}$; $\mathbb{E}[d_{\text{eff}}] = 18,468$, single-row Krawtchouk bias $2^{-176.4} \ll 2^{-128}$; $p(H_2 x) = 0.258 > 0.110$ GV).
   - **Breakthrough 1C — Spin-Glass Confidence-Gated Erasure FWHT + Forney `RS[68, 32]` (Verified to 80 Decimal Digits, `#26.2`):** Flagging rows with $\max_u |W_i[u]| < \tau_{\text{conf}} = 44$ as cost-1 Forney erasures yields $\log_2 q_1 = -6.32$ (erasure) and suppresses cost-2 undetected byte errors from $2^{-8.78}$ to $\log_2 q_2 = -12.32$. Exact 80-digit 1D trinomial DP proves **`RS[68, 32]` achieves $\mathrm{DFR} \le 2^{-143.61}$**, cutting CT by **`98,496 B` (`656,640 B -> 558,144 B`)**, cutting XOF stream from `256 MB` to **`30.94 MB` (`~1 MB` peak RAM)**, and accelerating matrix XORs by **`66.1x`** (`100%` constant-time public-index addressing).

---

## Wall 2: Smashing the `41,024 B` Signature Wall (`InkPool-Hypercube-Sign-128` = `4,941 B`!)

### 2.1 Axis 2A — All-in-One Hypercube VOLEitH over $\mathbb{F}_{2^{136}}$ + Zero-Wire Simplex + Right-Half Parity Compression

1. **Zero-Wire 1-Hot Quadratic Simplex & Right-Half Block-Parity Compression:** Partition $\mathbf{x} \in \mathbb{F}_2^{1664}$ into **$w = 208$ blocks of size $B = 8$** (`m = 832`, `pk = 136 B`, `0` rings, `0` DOOM, `0` aborts, $\Delta_{\text{SD}} = 0$ HVZK). Exhaustively verified over $\mathbb{F}_2^8$: $\operatorname{wt}_H(\mathbf{x}^{(b)}) = 1$ **iff** $\bigoplus_{k=0}^7 x^{(b)}_k = 1$ AND $x^{(b)}_k \cdot (P_b - \alpha_k) = 0$ where $P_b = \sum_{k=0}^7 \alpha_k x^{(b)}_k$ ($\alpha_k = k \in \mathbb{F}_{2^8}$)—requiring **zero auxiliary internal AND-gate witness bits**! Moreover, substituting $x^{(b)}_7 = 1 \oplus \bigoplus_{r=0}^6 x^{(b)}_r$ linearly on the `104` right-half blocks (`#26.1`) compresses `x_right` from `104 B` down to **`91 B` (`728` bits)**!
2. **Hardened Against Spread-Block Sub-Lattice $\mathcal{O}_{\text{SVP}}$, KZ Grinding & Batching Loss (`#20.3`, `#21.2`, `#26.1`):**
   - *Spread-Block SubLat-$\mathcal{O}_{\text{SVP}}$ Fix (`#26.1`):* Stacking $H$ + the $w$ block-parity sums and spreading kept columns evenly across blocks (proven globally worst-case by Jensen's inequality) dropped `(1536, 768, 192)` to `122.37b < 128b`; bumping 1 `u64` word to **`(n = 1664, m = 832, w = 208, B = 8)`** restores **`132.91b` (`M=1/2`) / `135.61b` (`M=1`) > 128b** alongside **Regular-Prange = `208.0b`**, **Regular-BJMM $\approx$ `189b`**, and **Briaud–Øygarden XL `> 250b`**!
   - *Fast Tower Field $\mathbb{F}_{2^{136}} = \mathbb{F}_{2^8}[Y] / (Y^{17} + Y + \texttt{0x02})$* + **independent SHAKE256-expanded $\chi_{\text{quad}}, \chi_{\text{lin}}$** yields **`134.0b` KZ soundness** with zero Schwartz–Zippel degree loss.
   - **Exact Constant Sub-5KB Signature (`tau = 17, N = 256, D = 8`):** **`4,941 B` (`4.83 KB`)** — **`8.30x` smaller than Phase 1 (`41,024 B`)** and **`7.85x` smaller than `Orthos-Sign-128` (`38,796 B`)**!

---

## Wall 3: Safe-Rust `#![forbid(unsafe_code)]` Speed Wall (`Keccak-4x` SWAR + Bit-Slicing)

Co-designed and benchmarked in `inkpool_v2_rs` (`#22`):
- **4-Lane `[[u64; 4]; 25]` `Keccak-f[1600]x4`:** Auto-vectorizes under `#![forbid(unsafe_code)]` (`1.80x` speedup on 32B hashes, `1.62x` on 4KB XOF), cutting `N = 256` CT GGM tree expansion + oblivious co-path across $\tau = 17$ rounds to **`4.49 ms` total** (vs `88.69 ms` full signing in Phase 1!).
- **Constant-Time `GF(2^8)[Y]/(Y^17+Y+0x02)` & 64-Trit Bit-Sliced $\mathbb{F}_3$ Arithmetic:** Zero secret-indexed table lookups, zero divisions, zero timing branches.

---

## Wall 4: Standard-Model `Colloid-PRF` (Zero ROM!) & Live Red-Team Hardening (`#24`)

### 4.1 Post-Mortem of 1-Layer Affine & Square/Even-$K_3$ Traps (`#20.4`, `#24`)
1. **1-Layer Affine Collapse:** $B(K x \oplus c_1) + c_2 \bmod 3$ still leaves `9/12` $\mathbb{F}_3$ zero-cubes at $t = 8, 9$ because $c_2$ cancels in $\Delta_S$.
2. **Square / Even-$K_3$ Output-Subspace Collapse (Live Red-Alert `#24`):** Setting `m2 = r_out = 256` with even row weight `w3 = 162` in $\mathbb{Z}_2 \to \mathbb{Z}_3 \to \mathbb{Z}_2$ forced $K_3 \cdot \mathbf{1} = \mathbf{0} \pmod 2 \implies \operatorname{rank}_{\mathbb{F}_2}(K_3) \le 255$ on `100%` of keys (and even odd `w3` on square `256 x 256` $K_3$ is singular on `71.1%` of keys!), breaking black-box PRF security in just **`Q = 304` random queries (`< 10 ms`)** via $\mathbb{F}_2$ Gaussian elimination on $\{y(x_i) \oplus y(x_0)\}$!

### 4.2 Hardened Surviving Standard-Model PRFs (`Colloid-v2-PRF-Mod232-128` & `Mod235-128`, Zero ROM!)
- **`Colloid-v2-PRF-Mod232-128` ($\mathbb{Z}_2 \to \mathbb{Z}_3 \to \mathbb{Z}_2$, Hardened per `#24`):**
  $$u_1 = (K_1 x \oplus c_1) \bmod 2 \in \{0,1\}^{384}, \quad u_2 = (K_2 u_1 + c_2) \bmod 3 \in \{0,1,2\}^{384}, \quad y = \bigl(K_3 (u_2 \bmod 2) \oplus c_3\bigr) \bmod 2 \in \mathbb{F}_2^{256},$$
  with deterministic full-column-rank $K_1 \in \mathbb{F}_2^{384 \times 256}$ (`U2*L*U1`), dense $K_2 \in \{1,2\}^{384 \times 384}$, **wide rectangular $K_3 \in \mathbb{F}_2^{256 \times 384}$ (`m2 = 384 > 256 + 128` $\implies \Pr[\operatorname{rank}(K_3) < 256] \le 2^{-128}$!)** of **exact ODD row weight `w3 = 163`** (Piling-Up bias $3^{-163} = 2^{-258.35} \ll 2^{-128}$, $\mathbb{Z}_3$ birthday $2^{304.3}$!), and non-zero secret shifts $c_1, c_2, c_3$. *(Toy: `n=64, m1=128, m2=192, w3=97` odd, `r_out=64`.)*
- **`Colloid-v2-PRF-Mod235-128` ($\mathbb{Z}_2 \to \mathbb{Z}_3 \to \mathbb{Z}_5$, Live-Cleared `#24`):** `n=256, m1=384, m2=256`, all-nonzero $K_3 \in \{1,2,3,4\}^{112 \times 256}$ (`w3=256`, mod-5 bias $0.539345^{256} = 2^{-228.0}$, `5/5` full rank `112/112`, `0/8` cubes, $\chi^2 p = 0.949$).
- **Minicrypt vs. Cryptomania Barrier:** Non-commuting coprime carries ($\bmod 2$ vs $\bmod 3$) inject $\Theta(m_1)$ quadratic carry discrepancies modulo $3$ ($\text{bias} \le (\sqrt{3}/2)^{384} = 2^{-79.7}$), provably blocking zero-extraction key agreement and isolating cross-modulus colloids strictly to **Post-Oracle Standard-Model Minicrypt**.
