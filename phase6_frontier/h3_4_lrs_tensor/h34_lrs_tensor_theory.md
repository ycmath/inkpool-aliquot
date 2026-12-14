# Phase 6 Flagship `H3.4` — `InkPool-LRS-Tensor-128` (`3,890 B < 3.9 KB` Constant Signature up to $R = 2^{20} = 1{,}048{,}576$, `Stage-1 = 251.19 b`)

> **Executable Benchmark & Falsification Suite:** [`h34_lrs_tensor_bench.py`](h34_lrs_tensor_bench.py)  
> **Core Engine:** [`axis5c_privacy_design.py`](../../phase5_horizon/analysis/axis5c_privacy_design.py) · **Axis 5C Monograph:** [`axis5c_privacy_theory.md`](../../phase5_horizon/analysis/axis5c_privacy_theory.md)  
> **Verified JSON Ledger:** [`phase6_h3_4_lrs_tensor.json`](../../results/phase6_h3_4_lrs_tensor.json)

---

## 1. Axiom Shift & Dual Breakthrough (`12.53×` Million-Member Compression + `ZD-P5C-LRS-A3-SINGULAR` & `APP-P6-H34-STAGE1-CHI128` Closure)

By **Lemma H3-M**, any Merkle-in-VOLEitH ring membership circuit using a 3-round 4-lane algebraic compression function requires $\ge 12$ Nyberg S-boxes per tree level ($\approx 2{,}061$ witness bits/level), making the **extrapolated** million-member ($R = 2^{20}$) Merkle-LRS comparator $\mathbf{48{,}756\text{ B}}$ (`28,148 B` at $R = 1024$). Simultaneously, external audit (`ZD-P5C-LRS-A3-SINGULAR`) proved that square $256 \times 256$ `Mod232` output matrices $A_3(\mathsf{scope})$ are singular with probability $71.1\%$, leaking exact $\mathbb{F}_2$-linear equations $(v^T C_3) k = v^T I$ across $\approx 316$ scopes (while invertible square $\mathrm{GL}_{256}$ still leaks $\eta = 341/1024 \approx 1/3$ LPN samples).

`InkPool-LRS-Tensor-128` resolves **both** problems in one stroke while preserving **0 cyclotomic rings, 0 lattices, 0 secret trapdoors, and 0 rejection aborts**:
1. **Implicit-Wire 4D Tensor One-Hot Selector ($32^4 = 2^{20}$):** Replaces the $O(\log R)$ Merkle path with four radix-$32$ one-hot vectors $(e^{(0)}, e^{(1)}, e^{(2)}, e^{(3)}) \in (\{0, 1\}^{32})^4$ (**`128` explicit witness bits total for ANY $2 \le R \le 1{,}048{,}576$!**), keeping $\mathsf{pk}_\pi = F_{\text{CRS}}(s)$ and $k = G_{\text{CRS}}(s)$ as **0-bit implicit degree-2 polynomials** in $s \in \mathbb{F}_2^{264}$.
2. **2-Lane Coupled-$\mathrm{GL}_{256}(\mathbb{F}_2)$ `Rain-256-DM` Per-Round-Scope-Tweaked Tag (`774` bits):** Replaces `Mod232` (`2,816` bits) with 3 rounds of 2-lane total Nyberg inversion (`Lemma P5C-3`) mixed across all 256 bits via $M_0, M_1, M_2 \in \mathrm{GL}_{256}(\mathbb{F}_2)$ (`U_2 L U_1`, $\det = 1$) and per-round scope tweaks $T_0(\mathsf{scope}), T_1(\mathsf{scope}), T_2(\mathsf{scope}) \in \mathbb{F}_2^{256}$ (assuming related-scope PRF security of this concrete 3-round tweakable family).

---

## 2. Five Critical Soundness, Zero-Knowledge & Engineering Guards Built Into `InkPool-LRS-Tensor-128`

1. **Envoy Pairwise Orthogonality Guard (`1,984` `0`-Byte Degree-2 Constraints):**
   Over $\mathbb{F}_{2^{128}}$ ($\mathrm{char} = 2$), $\bigoplus_{a=0}^{31} e^{(d)}_a = 1$ only enforces *odd* Hamming weight (`1, 3, 5, ...`), allowing a weight-3 XOR forgery $\mathsf{pk}_{i_0} \oplus \mathsf{pk}_{i_1} \oplus \mathsf{pk}_{i_2} = F_{\text{CRS}}(s^*)$. Enforcing $e^{(d)}_a \cdot e^{(d)}_b = 0$ for all $0 \le a < b < 32$ and $d \in \{0..3\}$ inside QuickSilver adds **0 witness bits and 0 wire bytes** while proving strict integer one-hotness (`64/64` weight-3 forgeries rejected live).
2. **Non-Full Ring Prefix Bound Guard (`0 <= i < R`, Blocking $F_{\text{CRS}}(\mathbf{0}) = \mathbf{0}$ Out-of-Bounds Forgery):**
   Because $F_{\text{CRS}}(\mathbf{0}) = \mathbf{0}$ has zero constant term, zero-padding $[R, 2^{20})$ without bounding $i < R$ would let $s = \mathbf{0}$ forge at $i = R$. Writing $R = \sum_{d=0}^3 q_d 32^d$ adds $\le 4$ prefix constraints forbidding $i \ge R$ with **0 witness bits and 0 wire bytes** (`64/64` OOB attempts rejected live).
3. **Two Independently Weighted `GF(2^128)` Lanes (`GF(2^128) x GF(2^128)`) 3-VOLE-Mask Degree-4 QuickSilver HVZK (`APP-P6-H34-STAGE1-CHI128` Closure):**
   - Note on Algebra: H3.4 batches over **two independently weighted $\mathbb{F}_{2^{128}}$ lanes ($\mathbb{F}_{2^{128}} \times \mathbb{F}_{2^{128}}$)** — a product algebra with zero divisors, **not** a single extension field $\mathbb{F}_{2^{256}}$ (unlike `H3.1`, which constructs an irreducible quadratic extension). The $256$-bit joint residual annihilation exponent follows directly from independent per-lane batching over $\mathbb{F}_{2^{128}}$.
   - For an even tensor order ($4$), the four $\Delta \cdot \mathsf{PK}_\pi$ diagonal terms cancel in characteristic 2 ($\bigoplus_{d=0}^3 \Delta \mathsf{PK}_\pi = 0$), so an unmasked $X^3$-coefficient leaks a Verifier-computable fiber sum (`16/16` hits in live audit). Masking each of the two independently weighted $\mathbb{F}_{2^{128}}$ QuickSilver lanes $(A_0^{(\ell)}, A_1^{(\ell)}, A_2^{(\ell)}, A_3^{(\ell)})$ ($\ell \in \{0, 1\}$) with **three** independent VOLE masks ($6$ VOLE masks = `768` bits = `96 B` wire `A_1..A_3`) makes $(A_1, A_2, A_3)$ uniformly masked via a unit-determinant upper-triangular affine bijection (`0/16` leaks!).
   - Sampling **two independent 128-bit batching weight vectors** $(\chi^{(0)}, \chi^{(1)}) \in \mathbb{F}_{2^{128}}^{N_{\text{eq}}} \times \mathbb{F}_{2^{128}}^{N_{\text{eq}}}$ drops the per-candidate residual annihilation probability from $2^{-128}$ to **$2^{-128} \cdot 2^{-128} = 2^{-256}$**, lifting the complete Stage-1 multi-witness union bound from `125.0 b` to **`251.19 b >= 128.0 b`**!
4. **`256-Bit` Widened `H_chk` (`32 B`) + `tau = 7`, `K = [17^3, 16^4]`, `t_open = 104`, `w_grind = 15` (`3,890 B < 3.9 KB` Exact):**
   With $\tau = 7$ (`B_chal = 115`, `t_open = 104`, `w_grind = 15`), the complete Stage-1 union covering **both** `256-bit H_chk` repetition-pair collisions and 2-lane residual annihilation is:
   $$-\log_2\!\left(\binom{7}{2} 2^{-256} + 7 \cdot 2^{-256}\right) \;=\; -\log_2\!\left(28 \cdot 2^{-256}\right) \;=\; \mathbf{251.1926\text{ bits}} \;\ge\; 128\text{ bits},$$
   while Stage-2 degree-4 soundness is $4 / 2^{115 + 15} = 2^{-\mathbf{128.00}}$ exact, at constant wire size (`R = 2 .. 1,048,576`):
   $$|\sigma| \;=\; 32_{\text{tag}} + 16_{\text{salt}} + 4_{\text{nonce}} + 32_{c_2} + 146_{d_0} + 32_{\tilde{u}} + 96_{A_{1..3}^{(0,1)}} + 6 \times 274_{c_{\text{corrs}}} + 104 \times 16_{\text{cover}} + 7 \times 32_{\text{coms}} \;=\; \mathbf{3{,}890\text{ B}} \;\;(< 3.9\text{ KB}).$$
   *(Fast profile `InkPool-LRS-Tensor-128f`: $\tau = 11, K = [11^{11}], t_{\text{open}} = 107, w_{\text{grind}} = 9$, Stage-1 union **`249.96 b`**, Stage-2 **`128.00 b`**, wire **`5,162 B`**.)*
5. **Immutable `bytes`-Backed Digest-Bound `PrecomputedRingTensor` (`APP-P5C-PRECOMP-TENSOR-MUT` Closure):**
   In both Python (immutable `_pk_blocks_bytes` `bytes` backing + C-level `readonly=1` `np.frombuffer` view rejecting `flags.writeable = True` + `_validate_ring_tensor` returning a fresh verified copy on import) and Rust (private fields + `verify_digest` + read-only getters), `PrecomputedRingTensor` binds its stored `ring_digest` immutably to its owned ring bytes.
