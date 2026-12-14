# InkPool / Aliquot Cryptography — Ruthless Adversarial Red-Team Elimination & Clearance Report

> **Role:** `@redteam` (Adversarial Cryptanalysis Filter)  
> **Machine-Readable Dataset:** [`results/redteam_elimination.json`](../results/redteam_elimination.json) (strict RFC-8259 JSON, `allow_nan=False`)  
> **Inherited Battle-Tested Attack Engines (`ORTHOS_ROOT`, companion `Orthos` heritage suite):**
> - Exact Integer LLL & Babai CVP (`attacks/lll_exact.py`)
> - Schnorr–Euchner Exact Projected SVP & `BKZ-20` (`phase2_track1_offensive/bkz_engine.py`)
> - Shpilrain Linear Centralizer & Kotov–Ushakov Tropical LP (`redteam/break_naive_nonabelian.py`)
> - Bit-Packed $\mathbb{F}_2$ Prange / Lee–Brickell ISD (`redteam/attack_orthos_toy_scaling.py`)
>
> **Red-Team Attack Scripts (all executed cleanly end-to-end in Python 3.14.0 / NumPy 2.4.1 / SciPy 1.17.1):**
> 1. [`redteam/attack_linear_and_subspace.py`](attack_linear_and_subspace.py)
> 2. [`redteam/attack_lattice_lll_bkz.py`](attack_lattice_lll_bkz.py)
> 3. [`redteam/attack_isd_scaling.py`](attack_isd_scaling.py)
> 4. [`redteam/audit_live_prototypes.py`](audit_live_prototypes.py)

---

## 1. Executive Elimination & Survival Verdict Matrix

Every candidate construction, failure trap, and parameter set across Track A (`Aliquot-KEM`), Track B (`InkPool-Sign`), and Track C (`Colloid-PRF`) was subjected to real executed cryptanalysis. **15 candidates/variants were ruthlessly ELIMINATED** (including a critical live-spec break discovered on the initial Track C `Colloid-PRF-Mod23-128` chosen-input PRF claim, which forced formal reclassification and ROM hardening before clearance). **8 hardened candidates SURVIVED** within their rigorously verified security boundaries.

| Candidate / Variant ID | Track | Executed Attack Vector | Exact Empirical / Concrete Metric | Wall Time | Final Verdict |
| :--- | :---: | :--- | :--- | ---: | :---: |
| `A0_naive_linear_scalar_dilution` | Base/A | 1st-Order Linear Mean Distinguisher | $Z = +14.92$, $\mathrm{TVD} = 0.2568$ ($N=1024$); $Z = +30.94$ ($N=4096$) | 7.1 ms | **ELIMINATED** |
| `A0_naive_binary_or_darkening` | Base/A | Hamming Concentration Distinguisher | $Z = +17.51$, $\mathrm{TVD} = 0.3018$ ($p_{\text{obs}}=0.5472$ vs $0.4990$) | 31.0 ms | **ELIMINATED** |
| `A0_naive_biased_solvent_xor` | Base/A | Piling-Up Linear Distinguisher | $Z = +5.08$, $\mathrm{TVD} = 0.1152$ ($p_y = 0.40$) | 18.6 ms | **ELIMINATED** |
| `A1_naive_subsqrt_weak_isd` | Track A | RAM-Model BJMM-ISD + Multi-Col DOOM | $n=8192, w=48 \implies 50.4 - 3.5 = \mathbf{46.9\text{ b}}$ ($<128$b) | 476.0 ms | **ELIMINATED** |
| `A1_alekhnovich_sqrt_n_le_16384` | Track A | Concrete BJMM-ISD ($n \le 16384, w=\lfloor\sqrt{n}\rfloor$) | $22.8\text{ b}$ ($n=512$) up to $125.7\text{ b}$ ($n=16384$) ($<128$b) | 476.0 ms | **ELIMINATED** |
| `A_naive_glk_matrix_reservoir` | Alg/A | Shpilrain Linear Centralizer ($\mathrm{GL}_k(\mathbb{F}_{p_{256}})$) | **100% key recovery** ($k=4$: 33.4 ms; $k=8$: 50.4 ms) | 50.4 ms | **ELIMINATED** |
| `A_naive_tropical_matrix_dilution` | Alg/A | Kotov–Ushakov Difference-Constraint + HiGHS LP | **100% key recovery** ($k=4$: 2.3 ms; $k=8$: 14.5 ms) | 14.5 ms | **ELIMINATED** |
| `A2_unstructured_large_q_lwr_standalone` | Track A2 | Kannan Primal LLL & `BKZ-20` uSVP | **100% toy recovery** ($d=21..37, q=4096$); LWR-128: Core-SVP $195.1$b, Hybrid-MITM $132.0$b | 3,309.8 ms | **ELIMINATED under $\mathcal{O}_{\text{SVP}}$** *(dual-leg only)* |
| `B0_naive_unmasked_integer_reservoir` | Track B | Signed Regression + Unsigned Covariance PCA | **100% secret recovery** at $Q = 1000$; blind PCA $\cos = 0.9457$ ($Q=5000$) | 14.3 ms | **ELIMINATED** |
| `B0_naive_sparse_mask_binary_reservoir` | Track B | Bitwise Majority Vote ($p_r = 0.344 < 0.5$) | **100% secret recovery** (128/128 bits) at $Q = 60$ | 0.9 ms | **ELIMINATED** |
| `B0_naive_subspace_reservoir_f2` | Track B | $\mathbb{F}_2$ Gaussian Elimination ($k=16$) | **100% subspace recovery** at avg $Q = 17.95$ queries | 0.46 ms | **ELIMINATED** |
| `C0_low_density_subsum_d_lt_094` | Track C | CJLOSS Centered Lattice (`LLL` + `BKZ-20`) | **100% BKZ-20 recovery** for $d \le 0.923$ ($n=24$); $n=32, d=0.80$: LLL fails, `BKZ-20` breaks (50 SVP ins) | 2,311.3 ms | **ELIMINATED** |
| `C0_naive_mod3_to_mod2_truncation` | Track C | 1st-Order Output Bias Distinguisher | $\Pr[y=1] = 0.3305$ (vs $0.50$), $Z = -33.90$ ($N=10^4$) | $<1$ ms | **ELIMINATED** |
| `C0_chosen_input_mod23_cube_broken` | Track C | **$t$-th Order $\mathbb{F}_3$ XOR-Cube Key Recovery** *(Live Red-Alert #7)* | $F_K(\mathbf{0})=\mathbf{0}$; secret-$B$+offset zero-cubes **15/20 (75%)**; **64/64b row recovery** (128b: $2^{27.58}$ queries!) | 2,871.2 ms | **ELIMINATED as standard PRF** *(wPRF / ROM-PRF only)* |
| `C0_goldreich_p5_overstretched` | Track C | Quadratic-Pair Birthday Collision + $\mathbb{F}_2$ GE | $n=64, m=776$: **127 linear eqs**, rank $63/64$, **100% seed recovered** | 65.7 ms | **ELIMINATED** |
| **`Aliquot-Bin-128`** | **Track A1** | BJMM-DOOM + Thm 5.7 `BKZ-20` + Live Colloid | **146.2b C** (gate-free $144.2$b) / **86.2b Q-BJMM**; Thm 5.7 `BKZ-20` = **0.0%** (20/20); live Walsh $p=0.295$ | 18,692.6 ms | **SURVIVED** |
| **`Aliquot-Bin-128-L1`** | **Track A1** | BJMM-DOOM + Thm 5.7 `BKZ-20` | **136.2b C** (gate-free $134.6$b) / **80.4b Q-BJMM**; exact DFR $= 2^{-137.17}$ *(16B $\mu$: NIST L1)* | 18,692.6 ms | **SURVIVED** |
| **`Aliquot-Dual-KEM-128`** | **Track A3** | Dual-Oracle + Live Split-PRF CCA2 Tamper Audit | LWR Core-SVP $195.1$b (Hybrid $132.0$b) + Bin $146.2$b; live CCA2 tamper rejected **32/32** (32 unique `k_rej`) | 3,893.3 ms | **SURVIVED** *(Primary KEM)* |
| **`InkPool-Sign-128`** *(3-Pass & Paired)* | **Track B** | BJMM (0 DOOM) + Thm 5.7 `BKZ-20` + Live 150-Sig Wire ZK & Forgery | **152.8b C** ($148.5$b conservative, **0.00b DOOM**) / **90.2b Q-BJMM**; live $r=+0.086, \chi^2 p=0.170, \hat{I}=3.59\times 10^{-6}$, **40/40** forgeries rejected | 2,949.0 ms | **SURVIVED** *(Primary Sign)* |
| **`InkPool-Sign-128-Conservative`** | **Track B** | BJMM (0 DOOM) + Thm 5.7 `BKZ-20` | **167.1b C** ($161.6$b conservative, **0.00b DOOM**) / **98.6b Q-BJMM** | 2,949.0 ms | **SURVIVED** |
| **`Colloid-wPRF-Mod23-128` / ROM-PRF** | **Track C** | Re-Audit of XOR-Cube Attack on Live ROM-Hardened Code + Trit $\chi^2$ | Bare wPRF broken (`row_rec=True`, `11/12` zero cubes) $\to$ **ROM-hardened (`SHAKE256("Colloid-Dom|"||x)`)**: `0/12` zero cubes, `row_rec=False`, $\chi^2 p=0.2495$ | 4,152.0 ms | **SURVIVED as wPRF / ROM-PRF ONLY** |
| **`Colloid-SubSum-128`** | **Track C** | CJLOSS Density Margin + Live Uniformity | $d = 1.50 > 0.94084$, LHL $2^{-128}$, live output $Z = +0.305$ *(NOT PKE/KEM)* | 4,152.0 ms | **SURVIVED as OWF/PRG ONLY** |
| **`Colloid-PRG-P5-128` (Hardened)** | **Track C** | Exact 5-bit Walsh Resiliency + Distinct-Pair Audit | Balanced, deg-2, **2-resilient**; **1024/1024 distinct quadratic pairs** (0 collisions!), live $Z = -0.041$ *(NOT PKE/KEM)* | 4,152.0 ms | **SURVIVED as OWF/PRG ONLY** |

---

## 2. Suite 1 Findings: Linear Concentration, Multi-Aliquot Regression & Algebraic Collapse (`attack_linear_and_subspace.py`)

### 2.1 Linear Concentration Collapse (Trap 1)
- **Trap 1A (`Naive_Scalar_Optical_Dilution`):** Mixing positive ink $x \in [0, 10]^{128}$ into uniform solvent $y \in [-50, 50]^{128}$ and observing a 16-coordinate aliquot $z = \Pi_{\text{sub}}(x+y)$ collapses instantaneously to the 1st-order sample mean $\ell(z) = \frac{1}{16}\sum z_j$:
  - $N=64$: $Z = +3.74$, $\mathrm{TVD} = 0.4062$; $N=256$: $Z = +6.19$; $N=1024$: **$Z = +14.92$** ($p = 2.53 \times 10^{-50}$, $\mathrm{TVD} = 0.2568$); $N=4096$: **$Z = +30.94$** ($p = 3.32 \times 10^{-210}$).
- **Trap 1B (`Naive_Binary_OR_Darkening_Aliquot`):** Physical monotone ink darkening ($z = x \lor y$) shifts bit density from $0.4990$ to $0.5472$ ($N=1024 \times 64$ bits), yielding **$Z = +17.51$** ($p = 1.15 \times 10^{-68}$, $\mathrm{TVD} = 0.3018$).
- **Trap 1C (`Naive_Biased_Solvent_XOR_Aliquot`):** By the Piling-Up Lemma, XOR mixing into a slightly biased solvent ($p_y = 0.40$) leaks ink density $p_x (1 - 2p_y)$ with **$Z = +5.08$** ($p = 3.74 \times 10^{-7}$).
- **Colloidal Indistinguishability Control (`Unstructured_F2_Syndrome_Colloid`):** $y = H x \bmod 2$ ($n=256, m=128, w=24$, $N=2048$ aliquots) achieves `mean_Z = +1.74`, coordinate $\chi^2 = 119.71$ ($p = 0.6871$), and max 256-mask Walsh $Z = 3.62$ (Bonferroni $p = 0.0743$) — **SURVIVED**.

### 2.2 Multi-Aliquot Subspace Leakage Barrier (Trap 2)
- **Trap 2A (`Naive_Unmasked_Integer_InkPool_Sign`, $n=64, w=16, B=10$, no rejection sampling):**
  - Signed linear regression $\hat{x} = \operatorname{round}(\frac{1}{Q}\sum c_i z_i)$ climbs from $31.3\%$ accuracy ($Q=20$) $\to 78.1\%$ ($Q=250$) $\to 92.2\%$ ($Q=500$) $\to$ **100.0% exact secret recovery at $Q = 1000$** (in `0.93 ms`).
  - Even **without knowing challenges $c_i$**, blind covariance PCA ($\Sigma = \frac{1}{Q}Z^T Z - \sigma_y^2 I$) aligns with the secret ink direction at $\cos = 0.4389$ ($Q=1000$), $0.8697$ ($Q=2500$), and **$0.9457$** ($Q=5000$).
- **Trap 2B (`Naive_Sparse_Mask_Binary_InkPool_Sign`, $n=128, w=24, w_{\text{mask}}=44$):** Bitwise majority vote reaches $76.6\%$ ($Q=5$) $\to 95.3\%$ ($Q=30$) $\to$ **100.0% exact 128-bit secret recovery at $Q = 60$** (`0.91 ms`).
- **Trap 2C (`Naive_Subspace_Reservoir_Sign_F2`, $n=128, k=16$):** Bit-packed $\mathbb{F}_2$ Gaussian elimination reconstructs **100% of the secret 16-dim ink subspace in an average of $Q = 17.95$ queries** (max $21$ across 20 trials, `0.46 ms`), enabling universal forgery.
- **HVZK Reference Control ($Q = 2000$ fresh uniform solvent transcripts):** Masked channel $u \oplus x$ yields Pearson $r = +0.0320$ ($p = 0.720$), contingency $\chi^2 p = 0.711$, mutual information $\hat{I} = 3.97 \times 10^{-7}$ bits, majority recovery $0\%$ — **SURVIVED**.

### 2.3 Linear Centralizer & Tropical LP Collapse (Trap 3)
Directly invoking `ORTHOS_ROOT/redteam/break_naive_nonabelian.py`:
- **Stickel-style Bilateral $\mathrm{GL}_k(\mathbb{F}_{p_{256}})$ Matrix Reservoir:** **100% shared key recovery** by Shpilrain's Krylov centralizer solver ($k=4$: `33.39 ms`, $k=8$: `50.38 ms`) $\to$ **ELIMINATED**.
- **Grigoriev–Shpilrain Tropical $(\min, +)$ Dilution ($D=8$):** **100% shared key recovery** by Kotov–Ushakov Bellman-Ford + SciPy HiGHS LP ($k=4$: `2.32 ms`, $k=8$: `14.55 ms`) $\to$ **ELIMINATED**.
- **Noisy / Unstructured $\mathbb{F}_2$ Immunity Control:** Injecting sparse aliquot noise collapses the homogeneous centralizer intersection $U \cdot C(B) \cap C(A)$ to dimension $0$ in **100.0% (20/20)** of trials (`0.0%` Shpilrain recovery), while rectangular unstructured $H \in \mathbb{F}_2^{m\times n}$ admits no matrix centralizer and mod-2 wrap-around destroys tropical LP monotonicity.

---

## 3. Suite 2 Findings: Exact LLL & `BKZ-20`, Theorem 5.7 Immunity & Critical Track C Break (`attack_lattice_lll_bkz.py`)

Directly importing `lll_exact.lll_reduce` (exact integer Bareiss/Cohen certification) and `bkz_engine.bkz_reduce` (Schnorr–Euchner exact projected SVP enumeration, $\beta = 20$):

### 3.1 CJLOSS Subset-Sum Density Phase Transition ($n = 24$, plus $n = 32$ `BKZ-20` Confirmation)
| Actual Density $d = n/\log_2 M$ | $\log_2 M$ | Expected $2^n/M$ Preimages | `LLL` Exact $x$ | **`BKZ-20` Exact $x$** | `BKZ-20` Any Preimage | Avg `BKZ-20` ms | Verdict |
| :---: | :---: | :---: | :---: | :---: | :---: | ---: | :--- |
| $0.400$ | 60 | $1.46 \times 10^{-11}$ | **100.0%** | **100.0%** | 100.0% | 113.1 | **ELIMINATED** |
| $0.545$ | 44 | $9.54 \times 10^{-7}$ | **100.0%** | **100.0%** | 100.0% | 101.3 | **ELIMINATED** |
| $0.706$ | 34 | $9.77 \times 10^{-4}$ | **100.0%** | **100.0%** | 100.0% | 68.6 | **ELIMINATED** |
| $0.857$ | 28 | $0.0625$ | 60.0% | **100.0%** | 100.0% | 212.7 | **ELIMINATED** |
| $0.923$ | 26 | $0.25$ | 40.0% | **100.0%** | 100.0% | 397.2 | **ELIMINATED** |
| $1.044$ | 23 | $2.0$ | 0.0% | **80.0%** | 100.0% | 400.7 | **ELIMINATED** |
| $1.263$ | 19 | $32.0$ | 0.0% | 20.0% | 100.0% | 353.7 | High-Density Collision Regime |
| $1.600$ | 15 | $512.0$ | 0.0% | **0.0%** | 100.0% | 370.3 | High-Density Collision Regime |
| $2.000$ | 12 | $4097.0$ | 0.0% | **0.0%** | 100.0% | 391.5 | High-Density Collision Regime |

- **Harder Confirmation ($n = 32, \log_2 M = 40, d = 0.80 < 0.94084$):** Plain `LLL` fails (`False`), while **`BKZ-20` breaks it completely (`True`, 50 SVP insertions, `2311.3 ms`)** $\to$ **ELIMINATED**.
- **Consequence:** Low-density subset-sum ($d < 0.94084$) is completely eliminated by lattice reduction; high-density subset-sum ($d \ge 1.50$, e.g. `Colloid-SubSum-128` at $n=768, \log_2 M=512$) has $2^{256}$ colliding preimages per output, making trapdoor-less PKE/KEM impossible while surviving strictly as an Impagliazzo–Naor OWF/PRG.

### 3.2 Kannan Primal Embedding: Large-$q$ LWR Collapse vs. Modulus Phase Transition vs. Theorem 5.7 $\mathbb{F}_2$ Immunity
- **Unstructured Large-$q$ Matrix-LWR ($q = 4096, p = 512$):** Across $(n,m) \in \{(8,12), (10,16), (12,18), (14,22)\}$ ($d_{\text{Kannan}} \in \{21, 27, 31, 37\}$), LLL and `BKZ-20` achieve **100.0% exact secret recovery** (`107.7 ms`–`469.6 ms`), empirically proving that removing cyclic rings does **NOT** save large-$q$ LWR from $\mathcal{O}_{\text{SVP}}$.
- **Modulus Phase-Transition Sweep ($n=12, m=16, w_s=4, w_e=5, M=1 \implies \|\mathbf{v}^*\|_2 = \sqrt{10} = 3.1623$):**
  - **$q = 2$ ($q/\|\mathbf{v}^*\|_2 = 0.63 < 1$):** $\min\|\mathbf{b}\|_2 = \mathbf{2.00}$, `LLL = 0.0%`, **`BKZ-20 = 0.0%`** $\to$ **IMMUNE** (parasitic $2\mathbb{Z}^m$ barrier)!
  - **$q = 4$ ($q/\|\mathbf{v}^*\|_2 = 1.26 > 1$):** `LLL = 0.0%`, **`BKZ-20 = 75.0%`** $\to$ **$\mathcal{O}_{\text{SVP}}$ activates immediately once $q > \|\mathbf{v}^*\|_2$!**
  - **$q = 8$:** `LLL = 25.0%`, **`BKZ-20 = 100.0%`**; **$q \in \{16, 64, 256, 4096\}$:** `LLL = 100.0%`, **`BKZ-20 = 100.0%`**!
- **Direct Empirical Verification of Theorem 5.7 on Rate-$1/2$ Unstructured $\mathbb{F}_2$ Binary Aliquots ($y = H x \bmod 2$):**
  Across all 5 configurations $(n, m, t, M) \in \{(24,12,5,1), (32,16,6,1), (40,20,7,1), (48,24,8,1), (48,24,8,2)\}$ (20 trials total):
  - Shortest reduced vectors satisfy $\min \|\mathbf{b}\|_2 \le 2.00 < \sqrt{t + M^2} \in [2.45, 3.46]$ on **100% of trials** (with $5.8$–$12.5$ parasitic norm-$\le 2$ vectors per reduced basis).
  - **SVP recovery rate = `0.0%` (0/20)** and **Full-Basis recovery rate = `0.0%` (0/20)** under BOTH exact `LLL` and `BKZ-20` $\to$ **THEOREM 5.7 EMPIRICALLY CONFIRMED (`SURVIVED_O_SVP_IMMUNE`)**.

### 3.3 Track C Cross-Modulus & Goldreich $P_5$ Red-Team Breaks
1. **Naive `mod 3 -> mod 2` Truncation (`Trap 3A`):** Maps $\{0, 2\} \mapsto 0$ ($2/3$) and $\{1\} \mapsto 1$ ($1/3$), giving $\Pr[1] = 0.3305$ and **$Z = -33.90$** $\to$ **ELIMINATED**.
2. **Dark Matter $\mathbb{Z}_2/\mathbb{Z}_3$ Mixing Depth Sweep:** Exact uniformity bias is $2^{-m}$; $m \in \{1, 2, 4\}$ fail $\chi^2$ instantly ($p < 10^{-9}$), $m \in \{8, 16\}$ fail cryptographic bias threshold ($2^{-8}, 2^{-16}$), whereas $m \ge 64$ clears statistical mixing ($\chi^2 p > 0.11$).
3. **CRITICAL LIVE-SPEC BREAK — $t$-th Order $\mathbb{F}_3$ XOR-Cube Key-Recovery Attack on `Colloid-PRF-Mod23-128` (`Trap 3D`, Red-Alert #7):**
   - Initially proposed in `parameter_ledger.json v1.0.0` as `SURVIVES_AS_PRF_ONLY` ($F_K(x) = B \cdot (K x \bmod 2) \bmod 3$).
   - **1-Query Distinguisher:** $F_K(\mathbf{0}) = \mathbf{0} \pmod 3$ w.p. $1$ (vs $2^{-256.8}$).
   - **Poly-Time Chosen-Input Key Recovery:** Using $a \oplus b \equiv a + b + ab \pmod 3$ and $(-2)^{t-1} \equiv 1 \pmod 3$, the alternating $\mathbb{F}_3$ XOR-cube sum yields $\Delta_S F_K \equiv B \cdot (\bigodot_{i \in S} \mathbf{k}_i) \pmod 3$. On toy parameters ($n=64, m=128, r=32$), $t=8$ isolated row $j=83$ in 4 cubes and recovered **all 64/64 secret bits (`exact_match=True`) in `2.87 s`** (`15,360` queries). At full 128-bit parameters ($n=384, m=512$), $t=10$ recovers all of $K$ in **$2^{27.58}$ chosen queries** (vs `192`-bit claimed security!).
   - **Unconditional Break Even With Secret $B$ + Secret Offset $c$:** $\Delta_S F_K = \mathbf{0} \pmod 3$ w.p. $(1 - 2^{-t})^m$: empirically **15/20 (75.0%) zero cubes** at $t = 9$ (512 queries/cube; at $m=512, t=11$, $77.9\%$ in 2048 queries).
   - **Resolution Verified:** `@theorist` added Post-Mortem Theorem 4.2b and reclassified the bare function strictly as **Weak-PRF (wPRF) ONLY** (`v1.1.0`), and `@architect` hardened `colloid_prf.py` with ROM domain randomization `x_hat = SHAKE256("Colloid-Dom|" || x)`. Re-attacking the ROM-hardened live code yielded `F(0)!=0`, `0/12` zero cubes, and `0%` key recovery $\to$ **CLEARED**.
4. **Live Break of `C0_goldreich_p5_overstretched` ($n=64, m=776 = n^{1.6}$, `Trap 3E`):** Quadratic-pair birthday collisions yielded **127 pure-linear $\mathbb{F}_2$ equations** of rank $63/64$ (determining $z$ up to complement $\bar{z}$) plus 64 zero-parity distinguisher checks; testing 2 candidates against original quadratic outputs recovered **100% of the 64-bit PRG seed in `65.74 ms`** $\to$ **ELIMINATED**.
5. **Exact 5-Bit Walsh Audit of Goldreich $P_5$:** Confirmed $P_5(z_1..z_5) = z_1 \oplus z_2 \oplus z_3 \oplus z_4 z_5$ is balanced, degree-2, **2-resilient** ($\widehat{P_5}(\alpha) = 0$ for $|\alpha| \le 2$), whereas naive $z_1 z_2 \oplus z_3 z_4$ is biased ($Z = -24.72$) and naive $z_1 \oplus z_2 \oplus z_3$ is linear ($\deg = 1$) — both **ELIMINATED**.

---

## 4. Suite 3 Findings: Concrete ISD / LPN Scaling, Alekhnovich Trap & DOOM Margin (`attack_isd_scaling.py`)

### 4.1 Alekhnovich $\sqrt{n}$-Noise Trap Audit (Rate $1/2$, $w = \lfloor\sqrt{n}\rfloor$)
- **ELIMINATED ($n \le 16384$):** $n=512$ (`22.8b` BJMM), $n=1024$ (`32.4b`), $n=2048$ (`45.1b`), $n=4096$ (`63.2b`), $n=8192$ (`88.4b`), and $n=16384, w=128$ (**`125.7b` BJMM $< 128$b**).
- **SURVIVED ($n \ge 32768$):** $n=32768, w=181$ (`178.2b` BJMM), $n=65536, w=256$ (`252.8b` BJMM), confirming Alekhnovich's quadratic scaling law $n = \Omega(\lambda^2)$.

### 4.2 Concrete Audit of `theory/parameter_ledger.json v1.1.0` Targets
| Parameter Set | Track | $(n, k, w)$ / $(n, q, p, h)$ | Prange (iters) | Stern | **RAM BJMM** | DOOM Penalty | **Effective Classical** | **Quantum BJMM** | Verdict |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `A1_naive_subsqrt_weak_isd` | A1 | $(8192, 4096, 48)$ | 48.2b | 56.7b | 50.4b | $-3.50$b ($L_A$) | **46.9b** | 27.7b | **ELIMINATED** |
| `Aliquot-Bin-128-L1` | A1 | $(57344, 28672, 138)$ | 138.2b | 146.0b | 139.7b | $-3.50$b ($L_A$) | **136.2b** | 80.4b | **SURVIVED** *(NIST L1)* |
| **`Aliquot-Bin-128`** | **A1** | $(65536, 32768, 148)$ | 148.2b | 156.0b | 149.7b | $-3.50$b ($L_A$) | **146.2b** | 86.2b | **SURVIVED** |
| `Aliquot-LWR-128` | A2 | $(896, 16384, 1024, 224)$ | — | — | Core-SVP: **195.1b** ($\beta=668$) | — | **132.0b** *(Hybrid MITM, $k_g=250$)* | 177.0b Core-SVP | **Dual-Leg Only** *($\mathcal{O}_{\text{SVP}}$ vuln.)* |
| **`InkPool-Sign-128`** | **B** | $(1536, 768, 158)$ | 171.0b | 167.7b | **152.8b** | **0.00b** | **152.8b** | 90.2b | **SURVIVED** |
| `InkPool-Sign-128-Conservative` | B | $(1664, 832, 172)$ | 186.2b | 182.3b | **167.1b** | **0.00b** | **167.1b** | 98.6b | **SURVIVED** |
| *Ref:* `Orthos-KEM` QC-BSD | Ref | $(35338, 17669, 152)$ | 152.5b | 158.4b | 151.2b | **$-7.05$b** (QC) | 144.1b | 85.0b | Ref (loses $7.05$b to QC DOOM) |
| *Ref:* `Orthos-Sign` QC-Stern | Ref | $(2514, 1257, 126)$ | 130.8b | 129.8b | 117.6b | **$-5.15$b** (QC) | 112.5b | 66.4b | Ref (loses $5.15$b to QC DOOM) |

- **Empirical ISD Scaling ($n \in \{36, 52, 68, 84, 100\}$, rate $0.30$, $w = \lfloor 0.18 n \rfloor$):** Empirical Prange iterations scale as $2^{0.1200 n - 1.75}$, closely tracking exact theory $2^{0.1139 n - 1.03}$, with Stern ($p=2$) accelerating from `1905.2` down to `50.5` iterations at $n=100$.
- **Empirical QC-DOOM vs. Structure-Free Proof ($r=37, n=74, k=37, w=8$):** Multi-target DOOM checking all $r=37$ cyclic shifts slashed average Prange iterations on a quasi-cyclic code from **`392.0` down to `8.0` (`49.0x` speedup!)**, whereas on our **unstructured random matrix** `0.0%` of cyclic shifts were valid syndromes — empirically confirming full reclamation of the $+\frac{1}{2}\log_2 r$ to $+\log_2 r$ structural security margin lost in cyclic rings!
- **Independent Exact DFR & Soundness Verification:** Confirmed `@theorist`'s Krawtchouk `p_odd = 0.24453` and `log2_DFR = -151.45` (`Aliquot-Bin-128`) to 5 decimal places, verified exact DFR = 0 for `Aliquot-LWR-128` ($240 < 256$), and verified exact $(1/2)^{128}$ soundness + 3-Special Soundness (via Pigeonhole) of `InkPool-Sign-128-Paired`.

---

## 5. Suite 4 Findings: Live Adversarial Audit of `@architect`'s Python Prototypes (`audit_live_prototypes.py`)

All three live prototype modules were imported and directly attacked:
1. **`inkpool_sign.py` (`InkPool-Sign-Toy-Paired` & `InkPool-Sign-128-Paired`):**
   - Generated **150 real wire-format signatures** (`100.0%` honest verify), extracting `1,491` real `ch=1` masked responses ($v = u \oplus x$) and `1,509` real `ch=2` permuted responses ($\tilde{x} = \pi(x)$).
   - **Zero-Knowledge Leakage Audit:** `ch=1` Pearson $r = +0.0861$ ($p = 0.169$), Bonferroni $p = 1.000$, contingency $\chi^2 p = 0.170$, mutual information $\hat{I} = 3.59 \times 10^{-6}$ bits, blind PCA $\cos = 0.101$, majority bit accuracy $= 52.7\%$, **0% secret recovery**; `ch=2` Pearson $r = -0.0558$, $\hat{I} = 1.51 \times 10^{-6}$ bits.
   - **Forgery & Malleability Audit:** **40/40** adversarial probes rejected (wrong messages, random bit flips across $h_{\text{FS}}$ and responses, truncations, extra-byte padding, wrong public key, plus `InkPool-Sign-128-Paired` `41,024`-byte tamper check).
   - **Verdict:** **`SURVIVED_LIVE_ZK_AND_FORGERY_AUDIT`**.
2. **`aliquot_kem.py` (`Aliquot-Bin-Toy`, `Aliquot-Dual-KEM-Toy`, `Aliquot-LWR-128`):**
   - Live colloidal distinguisher on `Aliquot-Bin-Toy` pk $B$ and 16 ciphertexts $(U, V)$: `pk_Z = +0.22`, `U_Z = -1.09`, `V_Z = -0.42`, max 256-mask Walsh $Z = 3.25$ (Bonferroni $p = 0.2954$).
   - Live active CCA2 tamper audit on `Aliquot-Dual-KEM-Toy`: **32/32** single-bit flips across both Leg 1 (LWR) and Leg 2 (Bin) rejected with **32 distinct, deterministic pseudorandom implicit-rejection keys** (`k_rej`).
   - Verified `Aliquot-LWR-128` (`pk = 17,952 B`, `ct = 18,080 B`) roundtrip & tamper rejection.
   - **Verdict:** **`SURVIVED_LIVE_COLLOID_AND_CCA2_AUDIT`**.
3. **`colloid_prf.py` (`ColloidPRFMod23`, `ColloidPRGP5`, `ColloidSubSum`):**
   - Confirmed bare `eval_wprf_trits` falls to our live XOR-cube attack (`F(0)=0`, `11/12` zero cubes, `64/64` secret row bits recovered) — strictly wPRF-only!
   - Confirmed ROM-hardened `eval_prf_rom_trits` (default `eval_trits`) completely defeats the attack (`F(0)!=0`, **`0/12` zero cubes**, **`0%` key recovery**), and `Colloid-wPRF-Mod23-128` produces uniform $\mathbb{F}_3$ trits across `82,944` trits ($\chi^2 = 2.78, p = 0.2495$).
   - Confirmed hardened `ColloidPRGP5` enforces **`1024/1024` distinct quadratic pairs** (`0` colliding quadratic monomials, output $Z = -0.041$) and `ColloidSubSum` operates at $d = 1.50 > 0.94084$ ($Z = +0.305$).
   - **Verdict:** **`SURVIVED_AFTER_REDTEAM_HARDENING`**.

---

## 6. Final Red-Team Clearance

All surviving primary architectures — **`Aliquot-Dual-KEM-128`** (combining `Aliquot-LWR-128` + `Aliquot-Bin-128`), **`Aliquot-Bin-128`** (standalone $\mathcal{O}_{\text{Abelian}}+\mathcal{O}_{\text{SVP}}$-immune KEM), **`InkPool-Sign-128`** (3-Pass & Paired 2-Instance $\mathcal{O}_{\text{Abelian}}+\mathcal{O}_{\text{SVP}}$-immune signature, 0 cyclic rings, 0 DOOM), and the scope-hardened Track C symmetric primitives (`Colloid-wPRF-Mod23-128` / ROM-PRF, `Colloid-SubSum-128`, hardened `Colloid-PRG-P5-128`) — are **CLEARED** for Rust constant-time/Dudect benchmarking (`@architect`) and final publication synthesis (`@publisher`).
