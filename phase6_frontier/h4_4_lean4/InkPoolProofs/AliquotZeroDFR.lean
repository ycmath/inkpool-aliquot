/-
  InkPool / Aliquot Phase 6 — Track H4.4 Formal Verification
  Module: InkPoolProofs.AliquotZeroDFR

  Machine-checked proofs of exact deterministic `DFR = 0` for:
  1. `Aliquot-LWR-v5` (Phase 5) & `Aliquot-v6-Dual-Cat1` (`H2.4`, Phase 6):
     - Discrete Hölder inequality `|⟨u, v⟩| ≤ ‖u‖_∞ · ‖v‖_1` over `ℤ^n`;
     - Exact matrix associativity `r (A s) = (r A) s` and unbiased midpoint-centered
       rounding in `ℤ_{2q}` and `ℤ_{4q}` (`q = 2^17, p = 2^14, s = 8, p_v = 2^8`);
     - Worst-case total error magnitude bound `|Δ_tot| ≤ 2(s - 1)(2 · 548) + 2q/p_v - 1 = 16,367 < 16,384 = 2q/16`
       (exact safety margin `17 > 0`);
     - End-to-end deterministic decryption `Decaps(KeyGen(A, S), Encaps(pk, R, M)) = M` (`DFR = 0`)
       across all 16 nibble values `0..15`, all matrices `A`, and all secrets `‖s‖_1, ‖r‖_1 ≤ 548`.
  2. `Aliquot-Rank-v5` (Phase 5) & `Lemma 6.2` (Phase 6):
     - Explicit `𝔽₂`-bilinear subspace product-plus-sum dimension bound
       `dim_{𝔽₂}(F_A · F_B + F_2) ≤ d_A · d_B + d_2`;
     - Unique deterministic MRD / Gabidulin decoding whenever `d_A · d_B + d_2 ≤ t_gab = ⌊(N - K)/2⌋`;
     - Exact machine verification across all 3 surviving Rank-v5 profiles (`Bal: 74 ≤ 74`,
       `CompactPK: 83 ≤ 83`, `StdE2: 80 ≤ 83`) plus `H2.4` Cat-1 (`74 ≤ 74`);
     - `Lemma 6.2`: `m ≥ 2(d_A d_B + d_2) + 1 ≥ 149`, and under `N = L_A · L_B` (`L_A = 10`)
       or `K_gab ≥ 2` with prime extension degree `m`, `m ≥ 151`.
-/

import InkPoolProofs.NybergAndTensor

namespace InkPoolProofs.AliquotZeroDFR

/-! ## Part 1: `Aliquot-LWR-v5` & `Aliquot-v6-Dual-Cat1` Exact Deterministic `DFR = 0` in `ℤ_{4q}` -/

/-- Exact integer dot product `∑_{k : Fin n} u_k · v_k`. -/
def vecDot : {n : Nat} → (Fin n → Int) → (Fin n → Int) → Int
  | 0, _, _ => 0
  | _ + 1, u, v =>
      u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩ +
        vecDot (fun k => u k.succ) (fun k => v k.succ)

/-- Exact integer coordinate sum `∑_{k : Fin n} u_k`. -/
def vecSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, u => u ⟨0, Nat.zero_lt_succ _⟩ + vecSum (fun k => u k.succ)

/-- Exact `ℓ₁`-norm `∑_{k : Fin n} |u_k|` as a non-negative `Int`. -/
def vecL1 : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, u => Int.ofNat (u ⟨0, Nat.zero_lt_succ _⟩).natAbs + vecL1 (fun k => u k.succ)

theorem vecL1_nonneg : ∀ {n : Nat} (u : Fin n → Int), 0 ≤ vecL1 u
  | 0, _ => by simp [vecL1]
  | _ + 1, u => by
      simp only [vecL1]
      have h0 : 0 ≤ Int.ofNat (u ⟨0, Nat.zero_lt_succ _⟩).natAbs := Int.natCast_nonneg _
      have hrec := vecL1_nonneg (fun k => u k.succ)
      omega

theorem vecDot_comm : ∀ {n : Nat} (u v : Fin n → Int), vecDot u v = vecDot v u
  | 0, _, _ => rfl
  | _ + 1, u, v => by
      simp only [vecDot]
      have hmul : u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩ =
          v ⟨0, Nat.zero_lt_succ _⟩ * u ⟨0, Nat.zero_lt_succ _⟩ := Int.mul_comm _ _
      rw [hmul, vecDot_comm (fun k => u k.succ) (fun k => v k.succ)]

theorem vecDot_add_right : ∀ {n : Nat} (u v w : Fin n → Int),
    vecDot u (fun k => v k + w k) = vecDot u v + vecDot u w
  | 0, _, _, _ => by simp [vecDot]
  | _ + 1, u, v, w => by
      simp only [vecDot]
      rw [Int.mul_add, vecDot_add_right (fun k => u k.succ) (fun k => v k.succ) (fun k => w k.succ)]
      omega

theorem vecDot_add_left {n : Nat} (u v w : Fin n → Int) :
    vecDot (fun k => u k + v k) w = vecDot u w + vecDot v w := by
  rw [vecDot_comm, vecDot_add_right, vecDot_comm w u, vecDot_comm w v]

theorem vecDot_scale_right : ∀ {n : Nat} (c : Int) (u v : Fin n → Int),
    vecDot u (fun k => c * v k) = c * vecDot u v
  | 0, _, _, _ => by simp [vecDot]
  | _ + 1, c, u, v => by
      simp only [vecDot]
      rw [vecDot_scale_right c (fun k => u k.succ) (fun k => v k.succ)]
      have hmul : u ⟨0, Nat.zero_lt_succ _⟩ * (c * v ⟨0, Nat.zero_lt_succ _⟩) =
          c * (u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩) := by
        rw [← Int.mul_assoc, Int.mul_comm (u _) c, Int.mul_assoc]
      rw [hmul, ← Int.mul_add]

theorem vecDot_scale_left {n : Nat} (c : Int) (u v : Fin n → Int) :
    vecDot (fun k => c * u k) v = c * vecDot u v := by
  rw [vecDot_comm, vecDot_scale_right, vecDot_comm]

theorem vecDot_const_right : ∀ {n : Nat} (c : Int) (u : Fin n → Int),
    vecDot u (fun _ => c) = c * vecSum u
  | 0, _, _ => by simp [vecDot, vecSum]
  | _ + 1, c, u => by
      simp only [vecDot, vecSum]
      rw [vecDot_const_right c (fun k => u k.succ), Int.mul_comm (u _) c, ← Int.mul_add]

theorem vecDot_const_left {n : Nat} (c : Int) (v : Fin n → Int) :
    vecDot (fun _ => c) v = c * vecSum v := by
  rw [vecDot_comm, vecDot_const_right]

theorem vecDot_zero_left : ∀ {m : Nat} (s : Fin m → Int), vecDot (fun _ => 0) s = 0
  | 0, _ => rfl
  | _ + 1, s => by
      simp only [vecDot, Int.zero_mul, Int.zero_add]
      exact vecDot_zero_left (fun t => s t.succ)

/-- Exact bilinear associativity `r · (A · s) = (r · A) · s` over `ℤ`. -/
theorem bilinear_assoc : ∀ {n m : Nat} (r : Fin n → Int) (A : Fin n → Fin m → Int) (s : Fin m → Int),
    vecDot r (fun k => vecDot (A k) s) = vecDot (fun t => vecDot r (fun k => A k t)) s
  | 0, _, _, _, s => (vecDot_zero_left s).symm
  | _ + 1, _, r, A, s => by
      simp only [vecDot]
      rw [bilinear_assoc (fun k => r k.succ) (fun k => A k.succ) s]
      rw [vecDot_add_left, vecDot_scale_left]

/-- Scalar product bound `|x · e| ≤ B · |x|` when `|e| ≤ B` and `B ≥ 0`. -/
theorem term_abs_mul_bound (x e B : Int) (_hB : 0 ≤ B) (he : -B ≤ e ∧ e ≤ B) :
    -B * Int.ofNat x.natAbs ≤ x * e ∧ x * e ≤ B * Int.ofNat x.natAbs := by
  by_cases hx : 0 ≤ x
  · have hxa : Int.ofNat x.natAbs = x := Int.ofNat_natAbs_of_nonneg hx
    rw [hxa]
    have hlo : x * (-B) ≤ x * e := Int.mul_le_mul_of_nonneg_left he.1 hx
    have hhi : x * e ≤ x * B := Int.mul_le_mul_of_nonneg_left he.2 hx
    rw [Int.mul_comm x (-B)] at hlo
    rw [Int.mul_comm x B] at hhi
    exact ⟨hlo, hhi⟩
  · have hxle : x ≤ 0 := by omega
    have hnx : 0 ≤ -x := by omega
    have hxa : Int.ofNat x.natAbs = -x := Int.ofNat_natAbs_of_nonpos hxle
    rw [hxa]
    have hlo : (-x) * (-B) ≤ (-x) * (-e) := Int.mul_le_mul_of_nonneg_left (by omega) hnx
    have hhi : (-x) * (-e) ≤ (-x) * B := Int.mul_le_mul_of_nonneg_left (by omega) hnx
    have heq : (-x) * (-e) = x * e := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq, Int.mul_comm (-x) (-B)] at hlo
    rw [heq, Int.mul_comm (-x) B] at hhi
    exact ⟨hlo, hhi⟩

/-- **Discrete Hölder Inequality (`ℓ₁`–`ℓ_∞` Duality over `ℤ^n`):**
    If `|e_k| ≤ B` for every coordinate `k`, then `|⟨x, e⟩| ≤ B · ‖x‖₁`. -/
theorem holder_l1_linf_bound : ∀ {n : Nat} (x e : Fin n → Int) (B : Int),
    0 ≤ B → (∀ k : Fin n, -B ≤ e k ∧ e k ≤ B) →
    -B * vecL1 x ≤ vecDot x e ∧ vecDot x e ≤ B * vecL1 x
  | 0, _, _, _, _, _ => by simp [vecL1, vecDot]
  | _ + 1, x, e, B, hB, he => by
      simp only [vecDot, vecL1]
      have h0 := term_abs_mul_bound (x ⟨0, Nat.zero_lt_succ _⟩) (e ⟨0, Nat.zero_lt_succ _⟩) B
        hB (he ⟨0, Nat.zero_lt_succ _⟩)
      have htail := holder_l1_linf_bound (fun k => x k.succ) (fun k => e k.succ) B
        hB (fun k => he k.succ)
      have hd1 : -B * (Int.ofNat (x ⟨0, Nat.zero_lt_succ _⟩).natAbs + vecL1 (fun k => x k.succ)) =
          -B * Int.ofNat (x ⟨0, Nat.zero_lt_succ _⟩).natAbs + -B * vecL1 (fun k => x k.succ) :=
        Int.mul_add _ _ _
      have hd2 : B * (Int.ofNat (x ⟨0, Nat.zero_lt_succ _⟩).natAbs + vecL1 (fun k => x k.succ)) =
          B * Int.ofNat (x ⟨0, Nat.zero_lt_succ _⟩).natAbs + B * vecL1 (fun k => x k.succ) :=
        Int.mul_add _ _ _
      omega

theorem holder_linf_l1_bound {n : Nat} (e x : Fin n → Int) (B : Int)
    (hB : 0 ≤ B) (he : ∀ k : Fin n, -B ≤ e k ∧ e k ≤ B) :
    -B * vecL1 x ≤ vecDot e x ∧ vecDot e x ≤ B * vecL1 x := by
  rw [vecDot_comm]
  exact holder_l1_linf_bound x e B hB he

/-- Primary `Aliquot-LWR-v5` & `Aliquot-v6-Dual-Cat1` (`H2.4`) parameters:
    `q = 2^17 = 131,072`, `p = 2^14 = 16,384`, `s = q/p = 8`, `p_v = 2^8 = 256`,
    `S_V = 2q/p_v = 1,024`, `M_lev = 16`, `H_max = 548`. -/
def qLWR : Int := 131072
def pLWR : Int := 16384
def sLWR : Int := 8
def pvLWR : Int := 256
def svLWR : Int := 1024
def hMaxLWR : Int := 548

/-- Exact worst-case error magnitude formula `2(s - 1)(H_r + H_s) + 2q/p_v - 1`. -/
def lwrWorstCaseBound (s q pv Hr Hs : Int) : Int :=
  2 * (s - 1) * (Hr + Hs) + (2 * q / pv - 1)

/-- **Theorem (`Aliquot-LWR-v5` & `Aliquot-v6-Dual-Cat1` Numerical Worst-Case Bound & Margin):**
    At `s = 8, q = 2^17, p_v = 2^8, H_r = H_s = 548`, the worst-case lifted error bound equals
    `16,367 < 16,384 = 2q / 16` with exact safety margin `17 > 0`. -/
theorem aliquot_lwr_worst_case_numeric :
    lwrWorstCaseBound sLWR qLWR pvLWR hMaxLWR hMaxLWR = 16367 ∧
    2 * qLWR / 16 = 16384 ∧
    16384 - lwrWorstCaseBound sLWR qLWR pvLWR hMaxLWR hMaxLWR = 17 ∧
    lwrWorstCaseBound sLWR qLWR pvLWR hMaxLWR hMaxLWR < 2 * qLWR / 16 := by
  decide

/-- **Theorem (`Aliquot-LWR-v5` & `Aliquot-v6-Dual-Cat1` Universal Vector Error Bound in `ℤ_{4q}`):**
    For ANY dimension `n`, ANY secret vector `sVec` with `‖sVec‖₁ ≤ 548`, ANY ephemeral vector `rVec`
    with `‖rVec‖₁ ≤ 548`, ANY rounding residuals `eB, eU` with `‖eB‖_∞, ‖eU‖_∞ ≤ s - 1 = 7`,
    and ANY ciphertext compression residual `eV` with `|eV| ≤ 2q/p_v - 1 = 1,023`, the total lifted
    decryption error `Δ_tot = 2⟨rVec, eB⟩ - 2⟨eU, sVec⟩ + eV` satisfies `|Δ_tot| ≤ 16,367 < 16,384`. -/
theorem aliquot_lwr_total_error_bound {n : Nat}
    (sVec rVec eB eU : Fin n → Int) (eV : Int)
    (hs : vecL1 sVec ≤ 548)
    (hr : vecL1 rVec ≤ 548)
    (heB : ∀ k : Fin n, -7 ≤ eB k ∧ eB k ≤ 7)
    (heU : ∀ k : Fin n, -7 ≤ eU k ∧ eU k ≤ 7)
    (heV : -1023 ≤ eV ∧ eV ≤ 1023) :
    let deltaTot := 2 * vecDot rVec eB - 2 * vecDot eU sVec + eV;
    -16367 ≤ deltaTot ∧ deltaTot ≤ 16367 ∧
    -16384 < deltaTot ∧ deltaTot < 16384 := by
  have hb1 := holder_l1_linf_bound rVec eB 7 (by omega) heB
  have hb2 := holder_linf_l1_bound eU sVec 7 (by omega) heU
  dsimp only
  omega

/-- Exact nearest-point nibble decoder in `ℤ_{4q}` (`4q = 524,288`, step `4q/16 = 32,768`, half-step `16,384`). -/
def decodeNibble4q (d4q : Int) : Int :=
  ((d4q + 16384) % 524288) / 32768

/-- **Theorem (Deterministic Nearest-Point Decoding Across ALL 16 Nibbles & ALL `|Δ| ≤ 16,383`):**
    For every nibble `m ∈ {0, ..., 15}` and every integer noise `Δ` with `-16,367 ≤ Δ ≤ 16,367`
    (in fact up to the tight radius `±16,383`), `decodeNibble4q ((32768 * m + Δ) % 524288) = m`! -/
theorem decodeNibble4q_exact_all_16 (m delta : Int)
    (hm : 0 ≤ m ∧ m ≤ 15) (hd : -16367 ≤ delta ∧ delta ≤ 16367) :
    decodeNibble4q ((32768 * m + delta) % 524288) = m := by
  unfold decodeNibble4q
  have hmod : ((32768 * m + delta) % 524288 + 16384) % 524288 =
      (32768 * m + delta + 16384) % 524288 := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_assoc]
  rw [hmod]
  omega

/-! ### Full End-to-End Matrix-LWR Encryption/Decryption Exact `DFR = 0` Proof -/

/-- `KeyGen` public matrix entry `B_{k,j} = ((A · S)_{k,j} mod q) / s`. -/
def lwrKeyGenB {n nA : Nat} (A : Fin n → Fin n → Int) (S : Fin n → Fin nA → Int)
    (k : Fin n) (j : Fin nA) : Int :=
  ((vecDot (A k) (fun t => S t j)) % 131072) / 8

/-- `Encaps` matrix entry `U_{i,k} = ((R · A)_{i,k} mod q) / s`. -/
def lwrEncapsU {n nB : Nat} (A : Fin n → Fin n → Int) (R : Fin nB → Fin n → Int)
    (i : Fin nB) (k : Fin n) : Int :=
  ((vecDot (R i) (fun t => A t k)) % 131072) / 8

/-- `Encaps` midpoint-reconciled `W_{2q}[i,j]`. -/
def lwrEncapsW2q {n nA nB : Nat} (B : Fin n → Fin nA → Int) (R : Fin nB → Fin n → Int)
    (i : Fin nB) (j : Fin nA) : Int :=
  (16 * vecDot (R i) (fun k => B k j) + 7 * vecSum (R i)) % 262144

/-- `Encaps` compressed byte-aligned ciphertext `V_{i,j} ∈ {0, ..., 255}`. -/
def lwrEncapsV {nA nB : Nat} (W2q M : Fin nB → Fin nA → Int)
    (i : Fin nB) (j : Fin nA) : Int :=
  ((W2q i j + 16384 * M i j) % 262144) / 1024

/-- `Decaps` midpoint-reconciled `U_{2q}[i,j]`. -/
def lwrDecapsU2q {n nA nB : Nat} (U : Fin nB → Fin n → Int) (S : Fin n → Fin nA → Int)
    (i : Fin nB) (j : Fin nA) : Int :=
  (16 * vecDot (U i) (fun k => S k j) + 7 * vecSum (fun k => S k j)) % 262144

/-- `Decaps` lifted difference `D_{4q}[i,j]` and decoded nibble `M̂_{i,j}`. -/
def lwrDecapsEntry {n nA nB : Nat}
    (U : Fin nB → Fin n → Int) (V : Fin nB → Fin nA → Int) (S : Fin n → Fin nA → Int)
    (i : Fin nB) (j : Fin nA) : Int :=
  let u2q := lwrDecapsU2q U S i j
  let d4q := (2048 * V i j + 1023 - 2 * u2q) % 524288
  decodeNibble4q d4q

/-- Helper identity for midpoint shift-rounding mod `131,072` by `s = 8` lifted to `ℤ_{262,144}`:
    `16 * ((z % 131072) / 8) + 7 = 2 * (z % 131072) + (7 - 2 * ((z % 131072) % 8))`. -/
theorem round8_midpoint_decomp (z : Int) :
    ∃ qk e : Int,
      -7 ≤ e ∧ e ≤ 7 ∧
      16 * ((z % 131072) / 8) + 7 = 2 * z + e - 262144 * qk := by
  refine ⟨z / 131072, 7 - 2 * ((z % 131072) % 8), ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Helper identity for `V` compression mod `262,144` by `S_V = 1,024` lifted to `ℤ_{524,288}`. -/
theorem round1024_midpoint_decomp (z : Int) :
    ∃ qk e : Int,
      -1023 ≤ e ∧ e ≤ 1023 ∧
      2048 * ((z % 262144) / 1024) + 1023 = 2 * z + e - 524288 * qk := by
  refine ⟨z / 262144, 1023 - 2 * ((z % 262144) % 1024), ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

theorem round8_vec_decomp {n : Nat} (z : Fin n → Int) :
    let b := fun k => (z k % 131072) / 8
    let e := fun k => 7 - 2 * ((z k % 131072) % 8)
    let qv := fun k => z k / 131072;
    (∀ k, -7 ≤ e k ∧ e k ≤ 7) ∧
    (∀ k, 16 * b k + 7 = 2 * z k + e k + (-262144) * qv k) := by
  dsimp only
  refine ⟨fun k => ⟨by omega, by omega⟩, fun k => by omega⟩

/-- **Master End-to-End Theorem (`Aliquot-LWR-v5` & `Aliquot-v6-Dual-Cat1` Exact Deterministic `DFR = 0`):**
    For EVERY matrix dimension `n`, EVERY batch geometry `(nB, nA)` (including Phase 5 `(8,8), (6,11), (4,16)`
    and Phase 6 `H2.4` `Aliquot-v6-Dual-Cat1` `(4,8), (6,6)`), EVERY unstructured matrix `A ∈ ℤ^{n×n}`,
    EVERY secret `S` with column `ℓ₁`-norm `≤ 548`, EVERY ephemeral `R` with row `ℓ₁`-norm `≤ 548`,
    and EVERY nibble matrix `M ∈ {0, ..., 15}^{nB × nA}`, deterministic decryption recovers `M` with
    **exact `DFR = 0`**! -/
theorem aliquot_lwr_end_to_end_exact_dfr_zero {n nA nB : Nat}
    (A : Fin n → Fin n → Int)
    (S : Fin n → Fin nA → Int)
    (R : Fin nB → Fin n → Int)
    (M : Fin nB → Fin nA → Int)
    (hS : ∀ j : Fin nA, vecL1 (fun k => S k j) ≤ 548)
    (hR : ∀ i : Fin nB, vecL1 (R i) ≤ 548)
    (hM : ∀ (i : Fin nB) (j : Fin nA), 0 ≤ M i j ∧ M i j ≤ 15)
    (i : Fin nB) (j : Fin nA) :
    let B := lwrKeyGenB A S
    let U := lwrEncapsU A R
    let W2q := lwrEncapsW2q B R
    let V := lwrEncapsV W2q M;
    lwrDecapsEntry U V S i j = M i j := by
  dsimp only [lwrDecapsEntry, lwrDecapsU2q, lwrEncapsV, lwrEncapsW2q, lwrEncapsU, lwrKeyGenB]
  let zB : Fin n → Int := fun k => vecDot (A k) (fun t => S t j)
  let zU : Fin n → Int := fun k => vecDot (R i) (fun t => A t k)
  let eB : Fin n → Int := fun k => 7 - 2 * ((zB k % 131072) % 8)
  let qB : Fin n → Int := fun k => zB k / 131072
  let eU : Fin n → Int := fun k => 7 - 2 * ((zU k % 131072) % 8)
  let qU : Fin n → Int := fun k => zU k / 131072
  have hdecB := round8_vec_decomp zB
  have hdecU := round8_vec_decomp zU
  have heB : ∀ k, -7 ≤ eB k ∧ eB k ≤ 7 := hdecB.1
  have heU : ∀ k, -7 ≤ eU k ∧ eU k ≤ 7 := hdecU.1
  -- Expand `16 * vecDot (R i) B_j + 7 * vecSum (R i)` = `vecDot (R i) (16*B_j + 7)`:
  have hW_raw :
      16 * vecDot (R i) (fun k => (zB k % 131072) / 8) + 7 * vecSum (R i) =
      2 * vecDot (R i) zB + vecDot (R i) eB + (-262144) * vecDot (R i) qB := by
    rw [← vecDot_scale_right 16, ← vecDot_const_right 7, ← vecDot_add_right]
    have hpt : (fun k => 16 * ((zB k % 131072) / 8) + 7) =
        (fun k => (2 * zB k + eB k) + (-262144) * qB k) := by
      funext k
      have hk := hdecB.2 k
      dsimp only [eB, qB] at hk ⊢
      omega
    rw [hpt, vecDot_add_right, vecDot_add_right, vecDot_scale_right 2, vecDot_scale_right (-262144)]
  -- Expand `16 * vecDot U_i S_j + 7 * vecSum S_j` = `vecDot (16*U_i + 7) S_j`:
  have hU_raw :
      16 * vecDot (fun k => (zU k % 131072) / 8) (fun k => S k j) + 7 * vecSum (fun k => S k j) =
      2 * vecDot zU (fun k => S k j) + vecDot eU (fun k => S k j) + (-262144) * vecDot qU (fun k => S k j) := by
    rw [← vecDot_scale_left 16, ← vecDot_const_left 7, ← vecDot_add_left]
    have hpt : (fun k => 16 * ((zU k % 131072) / 8) + 7) =
        (fun k => (2 * zU k + eU k) + (-262144) * qU k) := by
      funext k
      have hk := hdecU.2 k
      dsimp only [eU, qU] at hk ⊢
      omega
    rw [hpt, vecDot_add_left, vecDot_add_left, vecDot_scale_left 2, vecDot_scale_left (-262144)]
  -- Matrix associativity cancels `vecDot (R i) zB = vecDot zU (fun k => S k j)`:
  have hassoc : vecDot (R i) zB = vecDot zU (fun k => S k j) :=
    bilinear_assoc (R i) A (fun t => S t j)
  -- Now decompose the `V` rounding step:
  let w2q := (16 * vecDot (R i) (fun k => (zB k % 131072) / 8) + 7 * vecSum (R i)) % 262144
  let u2q := (16 * vecDot (fun k => (zU k % 131072) / 8) (fun k => S k j) + 7 * vecSum (fun k => S k j)) % 262144
  let zV := w2q + 16384 * M i j
  let eV := 1023 - 2 * ((zV % 262144) % 1024)
  have heV : -1023 ≤ eV ∧ eV ≤ 1023 := ⟨by omega, by omega⟩
  have hV_eq : 2048 * ((zV % 262144) / 1024) + 1023 = 2 * zV + eV - 524288 * (zV / 262144) := by omega
  let deltaTot := 2 * vecDot (R i) eB - 2 * vecDot eU (fun k => S k j) + eV
  have hDelta := aliquot_lwr_total_error_bound (fun k => S k j) (R i) eB eU eV (hS j) (hR i) heB heU heV
  -- Express `w2q` and `u2q` via Euclidean division by `262,144` so `2 * w2q` and `2 * u2q` differ by `524,288 * k`:
  have hw2q_div : 16 * vecDot (R i) (fun k => (zB k % 131072) / 8) + 7 * vecSum (R i) =
      262144 * ((16 * vecDot (R i) (fun k => (zB k % 131072) / 8) + 7 * vecSum (R i)) / 262144) + w2q := by
    dsimp only [w2q]; omega
  have hu2q_div : 16 * vecDot (fun k => (zU k % 131072) / 8) (fun k => S k j) + 7 * vecSum (fun k => S k j) =
      262144 * ((16 * vecDot (fun k => (zU k % 131072) / 8) (fun k => S k j) + 7 * vecSum (fun k => S k j)) / 262144) + u2q := by
    dsimp only [u2q]; omega
  have hmod4q :
      (2048 * ((zV % 262144) / 1024) + 1023 - 2 * u2q) % 524288 =
      (32768 * M i j + deltaTot) % 524288 := by
    have hdiff :
        (2048 * ((zV % 262144) / 1024) + 1023 - 2 * u2q) - (32768 * M i j + deltaTot) =
        524288 * (
          -(zV / 262144)
          - ((16 * vecDot (R i) (fun k => (zB k % 131072) / 8) + 7 * vecSum (R i)) / 262144)
          + ((16 * vecDot (fun k => (zU k % 131072) / 8) (fun k => S k j) + 7 * vecSum (fun k => S k j)) / 262144)
          - vecDot (R i) qB
          + vecDot qU (fun k => S k j)
        ) := by
      dsimp only [zV, deltaTot]
      omega
    have hrewrite :
        2048 * ((zV % 262144) / 1024) + 1023 - 2 * u2q =
        (32768 * M i j + deltaTot) +
        524288 * (
          -(zV / 262144)
          - ((16 * vecDot (R i) (fun k => (zB k % 131072) / 8) + 7 * vecSum (R i)) / 262144)
          + ((16 * vecDot (fun k => (zU k % 131072) / 8) (fun k => S k j) + 7 * vecSum (fun k => S k j)) / 262144)
          - vecDot (R i) qB
          + vecDot qU (fun k => S k j)
        ) := by omega
    rw [hrewrite, Int.add_mul_emod_self_left]
  change decodeNibble4q ((2048 * ((zV % 262144) / 1024) + 1023 - 2 * u2q) % 524288) = M i j
  rw [hmod4q]
  exact decodeNibble4q_exact_all_16 (M i j) deltaTot (hM i j) ⟨hDelta.1, hDelta.2.1⟩

/-! ## Part 2: `Aliquot-Rank-v5` Deterministic Gabidulin `DFR = 0` & `Lemma 6.2` -/

open InkPoolProofs.NybergAndTensor in
/-- An `𝔽₂`-bilinear algebra `V` (modeling `𝔽_{2^m}` as an `𝔽₂`-vector space with bilinear multiplication). -/
class IsF2Algebra (V : Type u) extends Zero V, Add V, Mul V where
  add_assoc : ∀ a b c : V, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : V, a + b = b + a
  zero_add : ∀ a : V, 0 + a = a
  add_zero : ∀ a : V, a + 0 = a
  char_two : ∀ a : V, a + a = 0
  zero_mul : ∀ a : V, 0 * a = 0
  mul_zero : ∀ a : V, a * 0 = 0
  left_distrib : ∀ a b c : V, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : V, (a + b) * c = a * c + b * c

/-- Every characteristic-2 field `F` (`𝔽₂`, `𝔽_{2^151}`, `𝔽_{2^173}`) is an `IsF2Algebra`. -/
instance instIsF2AlgebraOfCharTwoField {F : Type u} [NybergAndTensor.IsCharTwoField F] : IsF2Algebra F where
  add_assoc := NybergAndTensor.IsField.add_assoc
  add_comm := NybergAndTensor.IsField.add_comm
  zero_add := NybergAndTensor.IsField.zero_add
  add_zero := NybergAndTensor.IsField.add_zero
  char_two := NybergAndTensor.IsCharTwoField.char_two
  zero_mul := NybergAndTensor.zero_mul
  mul_zero := NybergAndTensor.mul_zero
  left_distrib := NybergAndTensor.IsField.left_distrib
  right_distrib := NybergAndTensor.IsField.right_distrib

/-- `𝔽₂`-linear combination `∑_{i : Fin d} (if c_i then basis_i else 0)`. -/
def f2LinComb {V : Type u} [Zero V] [Add V] : {d : Nat} → (Fin d → Bool) → (Fin d → V) → V
  | 0, _, _ => 0
  | _ + 1, c, b =>
      (if c ⟨0, Nat.zero_lt_succ _⟩ then b ⟨0, Nat.zero_lt_succ _⟩ else 0) +
        f2LinComb (fun i => c i.succ) (fun i => b i.succ)

/-- `x ∈ Span_{𝔽₂}(basis)` of dimension at most `d`. -/
def InF2Span {V : Type u} [Zero V] [Add V] {d : Nat} (basis : Fin d → V) (x : V) : Prop :=
  ∃ coeffs : Fin d → Bool, x = f2LinComb coeffs basis

theorem f2LinComb_zero {V : Type u} [IsF2Algebra V] :
    ∀ {d : Nat} (basis : Fin d → V), f2LinComb (fun _ => false) basis = 0
  | 0, _ => rfl
  | _ + 1, basis => by
      simp [f2LinComb]
      rw [f2LinComb_zero (fun i => basis i.succ), IsF2Algebra.zero_add]

theorem inF2Span_zero {V : Type u} [IsF2Algebra V] {d : Nat} (basis : Fin d → V) :
    InF2Span basis 0 :=
  ⟨fun _ => false, (f2LinComb_zero basis).symm⟩

theorem bool_ite_xor_add {V : Type u} [IsF2Algebra V] (b1 b2 : Bool) (v : V) :
    (if b1 then v else 0) + (if b2 then v else 0) = (if xor b1 b2 then v else 0) := by
  cases b1 <;> cases b2 <;> simp [IsF2Algebra.zero_add, IsF2Algebra.add_zero, IsF2Algebra.char_two]

theorem f2LinComb_add {V : Type u} [IsF2Algebra V] :
    ∀ {d : Nat} (c1 c2 : Fin d → Bool) (basis : Fin d → V),
      f2LinComb c1 basis + f2LinComb c2 basis = f2LinComb (fun i => xor (c1 i) (c2 i)) basis
  | 0, _, _, _ => IsF2Algebra.zero_add 0
  | _ + 1, c1, c2, basis => by
      simp only [f2LinComb]
      let a1 := if c1 ⟨0, Nat.zero_lt_succ _⟩ then basis ⟨0, Nat.zero_lt_succ _⟩ else 0
      let r1 := f2LinComb (fun i => c1 i.succ) (fun i => basis i.succ)
      let a2 := if c2 ⟨0, Nat.zero_lt_succ _⟩ then basis ⟨0, Nat.zero_lt_succ _⟩ else 0
      let r2 := f2LinComb (fun i => c2 i.succ) (fun i => basis i.succ)
      have hrearr : (a1 + r1) + (a2 + r2) = (a1 + a2) + (r1 + r2) := by
        rw [IsF2Algebra.add_assoc a1 r1 (a2 + r2),
            ← IsF2Algebra.add_assoc r1 a2 r2,
            IsF2Algebra.add_comm r1 a2,
            IsF2Algebra.add_assoc a2 r1 r2,
            ← IsF2Algebra.add_assoc a1 a2 (r1 + r2)]
      change (a1 + r1) + (a2 + r2) = _
      rw [hrearr]
      dsimp only [a1, a2, r1, r2]
      rw [bool_ite_xor_add, f2LinComb_add (fun i => c1 i.succ) (fun i => c2 i.succ) (fun i => basis i.succ)]

theorem inF2Span_add {V : Type u} [IsF2Algebra V] {d : Nat} {basis : Fin d → V} {x y : V}
    (hx : InF2Span basis x) (hy : InF2Span basis y) : InF2Span basis (x + y) := by
  rcases hx with ⟨cx, rfl⟩
  rcases hy with ⟨cy, rfl⟩
  exact ⟨fun i => xor (cx i) (cy i), f2LinComb_add cx cy basis⟩

theorem inF2Span_basis_elem {V : Type u} [IsF2Algebra V] :
    ∀ {d : Nat} (basis : Fin d → V) (i : Fin d), InF2Span basis (basis i)
  | 0, _, i => Fin.elim0 i
  | _ + 1, basis, ⟨0, _⟩ => by
      refine ⟨fun k => if k.val = 0 then true else false, ?_⟩
      simp [f2LinComb]
      rw [f2LinComb_zero, IsF2Algebra.add_zero]
  | _ + 1, basis, ⟨i' + 1, hi⟩ => by
      rcases inF2Span_basis_elem (fun k => basis k.succ) ⟨i', Nat.lt_of_succ_lt_succ hi⟩ with ⟨ct, hct⟩
      refine ⟨fun k => if hk : k.val = 0 then false else ct ⟨k.val - 1, by omega⟩, ?_⟩
      simp [f2LinComb]
      rw [IsF2Algebra.zero_add]
      have heq : (fun k : Fin _ => ct ⟨k.val, by omega⟩) = ct := by
        funext k; rfl
      rw [heq]
      exact hct

theorem f2LinComb_in_span_of_subset {V : Type u} [IsF2Algebra V] :
    ∀ {d1 d2 : Nat} (c : Fin d1 → Bool) (b1 : Fin d1 → V) (b2 : Fin d2 → V),
      (∀ i : Fin d1, InF2Span b2 (b1 i)) → InF2Span b2 (f2LinComb c b1)
  | 0, _, _, _, b2, _ => inF2Span_zero b2
  | _ + 1, _, c, b1, b2, hsub => by
      simp only [f2LinComb]
      have hhead : InF2Span b2 (if c ⟨0, Nat.zero_lt_succ _⟩ then b1 ⟨0, Nat.zero_lt_succ _⟩ else 0) := by
        cases c ⟨0, Nat.zero_lt_succ _⟩
        · exact inF2Span_zero b2
        · exact hsub ⟨0, Nat.zero_lt_succ _⟩
      have htail := f2LinComb_in_span_of_subset (fun i => c i.succ) (fun i => b1 i.succ) b2
        (fun i => hsub i.succ)
      exact inF2Span_add hhead htail

theorem inF2Span_mono {V : Type u} [IsF2Algebra V] {d1 d2 : Nat}
    {b1 : Fin d1 → V} {b2 : Fin d2 → V}
    (hsub : ∀ i : Fin d1, InF2Span b2 (b1 i)) {x : V} (hx : InF2Span b1 x) :
    InF2Span b2 x := by
  rcases hx with ⟨c, rfl⟩
  exact f2LinComb_in_span_of_subset c b1 b2 hsub

/-- Basis concatenation `(Fin d1 → V) → (Fin d2 → V) → (Fin (d1 + d2) → V)`. -/
def appendBasis {V : Type u} {d1 d2 : Nat} (b1 : Fin d1 → V) (b2 : Fin d2 → V) :
    Fin (d1 + d2) → V :=
  fun idx =>
    if h : idx.val < d1 then b1 ⟨idx.val, h⟩
    else b2 ⟨idx.val - d1, by omega⟩

theorem inF2Span_left_append {V : Type u} [IsF2Algebra V] {d1 d2 : Nat}
    (b1 : Fin d1 → V) (b2 : Fin d2 → V) {x : V} (hx : InF2Span b1 x) :
    InF2Span (appendBasis b1 b2) x := by
  refine inF2Span_mono ?_ hx
  intro i
  have hval : appendBasis b1 b2 ⟨i.val, by omega⟩ = b1 i := by
    simp [appendBasis, i.isLt]
  rw [← hval]
  exact inF2Span_basis_elem (appendBasis b1 b2) ⟨i.val, by omega⟩

theorem inF2Span_right_append {V : Type u} [IsF2Algebra V] {d1 d2 : Nat}
    (b1 : Fin d1 → V) (b2 : Fin d2 → V) {y : V} (hy : InF2Span b2 y) :
    InF2Span (appendBasis b1 b2) y := by
  refine inF2Span_mono ?_ hy
  intro j
  have hlt : ¬ (d1 + j.val < d1) := by omega
  have hval : appendBasis b1 b2 ⟨d1 + j.val, by omega⟩ = b2 j := by
    simp only [appendBasis, hlt, ↓reduceDIte]
    congr 1
    apply Fin.eq_of_val_eq
    exact Nat.add_sub_cancel_left d1 j.val
  rw [← hval]
  exact inF2Span_basis_elem (appendBasis b1 b2) ⟨d1 + j.val, by omega⟩

/-- Pad a `d`-element basis to `D ≥ d` elements with trailing zeros. -/
def padBasis {V : Type u} [Zero V] {d D : Nat} (_h : d ≤ D) (b : Fin d → V) : Fin D → V :=
  fun idx => if hlt : idx.val < d then b ⟨idx.val, hlt⟩ else 0

theorem inF2Span_padBasis {V : Type u} [IsF2Algebra V] {d D : Nat} (h : d ≤ D)
    (b : Fin d → V) {x : V} (hx : InF2Span b x) : InF2Span (padBasis h b) x := by
  refine inF2Span_mono ?_ hx
  intro i
  have hval : padBasis h b ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ = b i := by
    simp [padBasis, i.isLt]
  rw [← hval]
  exact inF2Span_basis_elem (padBasis h b) ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

/-- Tensor-product basis `(Fin dA → V) → (Fin dB → V) → (Fin (dA * dB) → V)` for `F_B · F_A`.
    Maps `idx ∈ [0, dB * dA)` to `bB (idx / dA) * bA (idx % dA)`. -/
def prodBasis {V : Type u} [Zero V] [Mul V] {dB dA : Nat}
    (bB : Fin dB → V) (bA : Fin dA → V) : Fin (dB * dA) → V :=
  fun idx =>
    have hdA : 0 < dA := by
      by_cases hz : dA = 0
      · subst hz; simp at idx; exact Fin.elim0 idx
      · omega
    have hq : idx.val / dA < dB := by
      exact (Nat.div_lt_iff_lt_mul hdA).mpr idx.isLt
    have hr : idx.val % dA < dA := Nat.mod_lt idx.val hdA
    bB ⟨idx.val / dA, hq⟩ * bA ⟨idx.val % dA, hr⟩

theorem prodBasis_mem {V : Type u} [IsF2Algebra V] {dB dA : Nat}
    (bB : Fin dB → V) (bA : Fin dA → V) (i : Fin dB) (j : Fin dA) :
    InF2Span (prodBasis bB bA) (bB i * bA j) := by
  have hdA : 0 < dA := Nat.zero_lt_of_lt j.isLt
  have hidx : i.val * dA + j.val < dB * dA := by
    have h1 : i.val + 1 ≤ dB := i.isLt
    have h2 : (i.val + 1) * dA ≤ dB * dA := Nat.mul_le_mul_right dA h1
    have h3 : i.val * dA + j.val < (i.val + 1) * dA := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left j.isLt (i.val * dA)
    exact Nat.lt_of_lt_of_le h3 h2
  let idx : Fin (dB * dA) := ⟨i.val * dA + j.val, hidx⟩
  have hdiv : (i.val * dA + j.val) / dA = i.val := by
    rw [Nat.mul_comm i.val dA, Nat.mul_add_div hdA, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * dA + j.val) % dA = j.val := by
    rw [Nat.mul_comm i.val dA, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hval : prodBasis bB bA idx = bB i * bA j := by
    dsimp only [prodBasis, idx]
    congr 1
    · exact congrArg bB (Fin.eq_of_val_eq hdiv)
    · exact congrArg bA (Fin.eq_of_val_eq hmod)
  rw [← hval]
  exact inF2Span_basis_elem (prodBasis bB bA) idx

theorem mul_f2LinComb_right {V : Type u} [IsF2Algebra V] :
    ∀ {dA : Nat} (u : V) (cA : Fin dA → Bool) (bA : Fin dA → V),
      u * f2LinComb cA bA = f2LinComb cA (fun j => u * bA j)
  | 0, u, _, _ => IsF2Algebra.mul_zero u
  | _ + 1, u, cA, bA => by
      simp only [f2LinComb]
      rw [IsF2Algebra.left_distrib, mul_f2LinComb_right u (fun j => cA j.succ) (fun j => bA j.succ)]
      congr 1
      cases cA ⟨0, Nat.zero_lt_succ _⟩ <;> simp [IsF2Algebra.mul_zero]

theorem mul_f2LinComb_left {V : Type u} [IsF2Algebra V] :
    ∀ {dB : Nat} (cB : Fin dB → Bool) (bB : Fin dB → V) (w : V),
      f2LinComb cB bB * w = f2LinComb cB (fun i => bB i * w)
  | 0, _, _, w => IsF2Algebra.zero_mul w
  | _ + 1, cB, bB, w => by
      simp only [f2LinComb]
      rw [IsF2Algebra.right_distrib, mul_f2LinComb_left (fun i => cB i.succ) (fun i => bB i.succ) w]
      congr 1
      cases cB ⟨0, Nat.zero_lt_succ _⟩ <;> simp [IsF2Algebra.zero_mul]

/-- If `x ∈ F_B` (dim `≤ dB`) and `y ∈ F_A` (dim `≤ dA`), then `x * y ∈ Span(prodBasis bB bA)`
    (dim `≤ dB * dA = dA * dB`). -/
theorem inF2Span_mul_prodBasis {V : Type u} [IsF2Algebra V] {dB dA : Nat}
    (bB : Fin dB → V) (bA : Fin dA → V) {x y : V}
    (hx : InF2Span bB x) (hy : InF2Span bA y) :
    InF2Span (prodBasis bB bA) (x * y) := by
  rcases hx with ⟨cB, rfl⟩
  rcases hy with ⟨cA, rfl⟩
  rw [mul_f2LinComb_left]
  refine f2LinComb_in_span_of_subset cB _ (prodBasis bB bA) ?_
  intro i
  rw [mul_f2LinComb_right]
  refine f2LinComb_in_span_of_subset cA _ (prodBasis bB bA) ?_
  intro j
  exact prodBasis_mem bB bA i j

/-- Matrix dot product over an `IsF2Algebra V`. -/
def algDot {V : Type u} [Zero V] [Add V] [Mul V] : {n : Nat} → (Fin n → V) → (Fin n → V) → V
  | 0, _, _ => 0
  | _ + 1, u, v =>
      u ⟨0, Nat.zero_lt_succ _⟩ * v ⟨0, Nat.zero_lt_succ _⟩ +
        algDot (fun k => u k.succ) (fun k => v k.succ)

theorem inF2Span_algDot {V : Type u} [IsF2Algebra V] :
    ∀ {m dB dA : Nat} (bB : Fin dB → V) (bA : Fin dA → V) (u v : Fin m → V),
      (∀ k, InF2Span bB (u k)) → (∀ k, InF2Span bA (v k)) →
      InF2Span (prodBasis bB bA) (algDot u v)
  | 0, _, _, bB, bA, _, _, _, _ => inF2Span_zero (prodBasis bB bA)
  | _ + 1, _, _, bB, bA, u, v, hu, hv => by
      simp only [algDot]
      exact inF2Span_add
        (inF2Span_mul_prodBasis bB bA (hu ⟨0, Nat.zero_lt_succ _⟩) (hv ⟨0, Nat.zero_lt_succ _⟩))
        (inF2Span_algDot bB bA (fun k => u k.succ) (fun k => v k.succ) (fun k => hu k.succ) (fun k => hv k.succ))

/-- **Theorem (`Aliquot-Rank-v5` Error-Subspace Rank Bound: `dim(F_A F_B + F_2) ≤ d_A d_B + d_2`):**
    For ANY `𝔽₂`-bilinear algebra `V` (e.g. `𝔽_{2^151}` or `𝔽_{2^173}`), ANY subspace bases
    `bA : Fin dA → V`, `bB : Fin dB → V`, `b2 : Fin d2 → V`, and ANY matrices `R, E_A, E_1, X, E_2`
    with entries in `F_B`, `F_A`, `F_B`, `F_A`, `F_2` respectively, EVERY entry of the total decryption
    error `E_tot[i, j] = (R · E_A)_{i,j} + (E_1 · X)_{i,j} + E_2[i,j]` lies in a single universal
    `(dA * dB + d2)`-dimensional `𝔽₂`-subspace! -/
theorem aliquot_rank_v5_error_subspace_bound {V : Type u} [IsF2Algebra V]
    {dA dB d2 kDim nDim LB LA : Nat}
    (bA : Fin dA → V) (bB : Fin dB → V) (b2 : Fin d2 → V)
    (R : Fin LB → Fin kDim → V) (EA : Fin kDim → Fin LA → V)
    (E1 : Fin LB → Fin nDim → V) (X : Fin nDim → Fin LA → V)
    (E2 : Fin LB → Fin LA → V)
    (hR : ∀ i k, InF2Span bB (R i k))
    (hEA : ∀ k j, InF2Span bA (EA k j))
    (hE1 : ∀ i t, InF2Span bB (E1 i t))
    (hX : ∀ t j, InF2Span bA (X t j))
    (hE2 : ∀ i j, InF2Span b2 (E2 i j)) :
    ∃ basisW : Fin (dA * dB + d2) → V,
      ∀ (i : Fin LB) (j : Fin LA),
        InF2Span basisW ((algDot (R i) (fun k => EA k j) + algDot (E1 i) (fun t => X t j)) + E2 i j) := by
  have hcomm : dB * dA = dA * dB := Nat.mul_comm dB dA
  let prodCast : Fin (dA * dB) → V := fun idx => prodBasis bB bA ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hcomm.symm⟩
  refine ⟨appendBasis prodCast b2, fun i j => ?_⟩
  have hREA : InF2Span (prodBasis bB bA) (algDot (R i) (fun k => EA k j)) :=
    inF2Span_algDot bB bA (R i) (fun k => EA k j) (hR i) (fun k => hEA k j)
  have hE1X : InF2Span (prodBasis bB bA) (algDot (E1 i) (fun t => X t j)) :=
    inF2Span_algDot bB bA (E1 i) (fun t => X t j) (hE1 i) (fun t => hX t j)
  have hsum12 : InF2Span prodCast (algDot (R i) (fun k => EA k j) + algDot (E1 i) (fun t => X t j)) := by
    refine inF2Span_mono ?_ (inF2Span_add hREA hE1X)
    intro idx
    have hv : prodCast ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hcomm⟩ = prodBasis bB bA idx := rfl
    rw [← hv]
    exact inF2Span_basis_elem prodCast ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hcomm⟩
  exact inF2Span_add (inF2Span_left_append prodCast b2 hsum12) (inF2Span_right_append prodCast b2 (hE2 i j))

/-- A codeword/error vector `v : Fin N → V` has `𝔽₂`-rank weight at most `r` iff all `N` coordinates
    lie in a common `r`-element `𝔽₂`-span. -/
def HasRankAtMost {V : Type u} [Zero V] [Add V] {N : Nat} (r : Nat) (v : Fin N → V) : Prop :=
  ∃ basis : Fin r → V, ∀ idx : Fin N, InF2Span basis (v idx)

theorem hasRankAtMost_add {V : Type u} [IsF2Algebra V] {N : Nat} {r1 r2 : Nat}
    {u w : Fin N → V} (hu : HasRankAtMost r1 u) (hw : HasRankAtMost r2 w) :
    HasRankAtMost (r1 + r2) (fun idx => u idx + w idx) := by
  rcases hu with ⟨b1, hb1⟩
  rcases hw with ⟨b2, hb2⟩
  refine ⟨appendBasis b1 b2, fun idx => ?_⟩
  exact inF2Span_add (inF2Span_left_append b1 b2 (hb1 idx)) (inF2Span_right_append b1 b2 (hb2 idx))

theorem hasRankAtMost_mono {V : Type u} [IsF2Algebra V] {N : Nat} {r R : Nat}
    (hle : r ≤ R) {v : Fin N → V} (hv : HasRankAtMost r v) : HasRankAtMost R v := by
  rcases hv with ⟨b, hb⟩
  exact ⟨padBasis hle b, fun idx => inF2Span_padBasis hle b (hb idx)⟩

/-- Specification of an `[N, K]` Maximum Rank Distance (MRD / Gabidulin) code over `V`:
    closed under addition (`char 2` difference) and every nonzero codeword has rank `≥ N - K + 1`
    (equivalently `¬ HasRankAtMost (N - K) c`). -/
structure IsMRDCode {V : Type u} [IsF2Algebra V] (N K : Nat) (Code : (Fin N → V) → Prop) : Prop where
  add_mem : ∀ {c1 c2}, Code c1 → Code c2 → Code (fun i => c1 i + c2 i)
  min_rank_dist : ∀ {c}, Code c → c ≠ (fun _ => 0) → ¬ HasRankAtMost (N - K) c

theorem f2_eq_of_add_eq_zero {V : Type u} [IsF2Algebra V] {a b : V} (h : a + b = 0) : a = b := by
  have h1 : (a + b) + b = 0 + b := congrArg (fun t => t + b) h
  rw [IsF2Algebra.add_assoc, IsF2Algebra.char_two, IsF2Algebra.add_zero, IsF2Algebra.zero_add] at h1
  exact h1

/-- **Theorem (Deterministic Unique Gabidulin Decoding Condition — Exact `DFR = 0`):**
    In any `[N, K]` MRD / Gabidulin code over `V`, whenever `r_err ≤ t_gab = ⌊(N - K) / 2⌋`,
    for ANY two codewords `c1, c2 ∈ Code` and ANY two errors `e1, e2` of rank `≤ r_err`,
    `c1 + e1 = c2 + e2 ⟹ c1 = c2 ∧ e1 = e2` (`DFR = 0`)! -/
theorem gabidulin_unique_decoding_zero_dfr {V : Type u} [IsF2Algebra V] {N K rErr : Nat}
    {Code : (Fin N → V) → Prop} (hMRD : IsMRDCode N K Code)
    (hRadius : rErr ≤ (N - K) / 2)
    {c1 c2 e1 e2 : Fin N → V}
    (hc1 : Code c1) (hc2 : Code c2)
    (he1 : HasRankAtMost rErr e1) (he2 : HasRankAtMost rErr e2)
    (heq : (fun i => c1 i + e1 i) = (fun i => c2 i + e2 i)) :
    c1 = c2 ∧ e1 = e2 := by
  have hdiff_eq : (fun i => c1 i + c2 i) = (fun i => e1 i + e2 i) := by
    funext i
    have hi : c1 i + e1 i = c2 i + e2 i := congrFun heq i
    have hstep : (c1 i + e1 i) + (c2 i + e1 i) = (c2 i + e2 i) + (c2 i + e1 i) :=
      congrArg (fun t => t + (c2 i + e1 i)) hi
    have hlhs : (c1 i + e1 i) + (c2 i + e1 i) = c1 i + c2 i := by
      rw [IsF2Algebra.add_assoc (c1 i) (e1 i) (c2 i + e1 i),
          ← IsF2Algebra.add_assoc (e1 i) (c2 i) (e1 i),
          IsF2Algebra.add_comm (e1 i) (c2 i),
          IsF2Algebra.add_assoc (c2 i) (e1 i) (e1 i),
          IsF2Algebra.char_two, IsF2Algebra.add_zero]
    have hrhs : (c2 i + e2 i) + (c2 i + e1 i) = e1 i + e2 i := by
      rw [IsF2Algebra.add_comm (c2 i) (e2 i),
          IsF2Algebra.add_assoc (e2 i) (c2 i) (c2 i + e1 i),
          ← IsF2Algebra.add_assoc (c2 i) (c2 i) (e1 i),
          IsF2Algebra.char_two, IsF2Algebra.zero_add,
          IsF2Algebra.add_comm (e2 i) (e1 i)]
    rw [hlhs, hrhs] at hstep
    exact hstep
  have herr_sum : HasRankAtMost (N - K) (fun i => c1 i + c2 i) := by
    rw [hdiff_eq]
    have h2r : rErr + rErr ≤ N - K := by omega
    exact hasRankAtMost_mono h2r (hasRankAtMost_add he1 he2)
  have hc_eq : c1 = c2 := by
    by_cases hcz : (fun i => c1 i + c2 i) = (fun _ => 0)
    · funext i
      exact f2_eq_of_add_eq_zero (congrFun hcz i)
    · exact absurd herr_sum (hMRD.min_rank_dist (hMRD.add_mem hc1 hc2) hcz)
  subst hc_eq
  refine ⟨rfl, ?_⟩
  funext i
  have hi : c1 i + e1 i = c1 i + e2 i := congrFun heq i
  have hcancel : c1 i + (c1 i + e1 i) = c1 i + (c1 i + e2 i) := congrArg (fun t => c1 i + t) hi
  rw [← IsF2Algebra.add_assoc, ← IsF2Algebra.add_assoc,
      IsF2Algebra.char_two, IsF2Algebra.zero_add, IsF2Algebra.zero_add] at hcancel
  exact hcancel

/-! ### Machine Verification of All Surviving `Aliquot-Rank-v5` & `H2.4` Profiles + `Lemma 6.2` -/

/-- Parameter bundle for an `Aliquot-Rank` deterministic Gabidulin KEM profile. -/
structure RankKemProfile where
  name : String
  m : Nat
  n : Nat
  k : Nat
  dA : Nat
  dB : Nat
  d2 : Nat
  LA : Nat
  LB : Nat
  Kgab : Nat

def RankKemProfile.Ngab (p : RankKemProfile) : Nat := p.LA * p.LB
def RankKemProfile.tgab (p : RankKemProfile) : Nat := (p.Ngab - p.Kgab) / 2
def RankKemProfile.errDimBound (p : RankKemProfile) : Nat := p.dA * p.dB + p.d2

/-- 1. `Aliquot-Rank-v5-Bal-128` (`m = 151` trinomial, `74 ≤ 74`). -/
def rankV5Bal128 : RankKemProfile :=
  { name := "Aliquot-Rank-v5-Bal-128", m := 151, n := 43, k := 44,
    dA := 8, dB := 8, d2 := 10, LA := 10, LB := 15, Kgab := 2 }

/-- 2. `Aliquot-Rank-v5-CompactPK-128` (`m = 173` pentanomial, `83 ≤ 83`). -/
def rankV5CompactPK128 : RankKemProfile :=
  { name := "Aliquot-Rank-v5-CompactPK-128", m := 173, n := 35, k := 40,
    dA := 9, dB := 8, d2 := 11, LA := 7, LB := 24, Kgab := 2 }

/-- 3. `Aliquot-Rank-v5-StdE2-128` (`m = 173`, `E_2 ∈ F_B` so `d_2 = d_B = 8`, `80 ≤ 83`). -/
def rankV5StdE2128 : RankKemProfile :=
  { name := "Aliquot-Rank-v5-StdE2-128", m := 173, n := 38, k := 45,
    dA := 9, dB := 8, d2 := 8, LA := 7, LB := 24, Kgab := 2 }

/-- 4. `Aliquot-v6-Dual-Cat1` Rank Leg (`H2.4`, `m = 151`, `K_gab = 1`, `74 ≤ 74`). -/
def rankV6Cat1 : RankKemProfile :=
  { name := "Aliquot-v6-Rank-Cat1", m := 151, n := 43, k := 44,
    dA := 8, dB := 8, d2 := 10, LA := 10, LB := 15, Kgab := 1 }

/-- 5. `Aliquot-Rank-v7-Bal-Lane4` (`m = 173`, `n = 44`, `k = 51`, `d = (9, 8, 11)`, `L = (8, 21)`,
    `N_gab = 168 ≤ 173`, `t_gab = 83`, `9 * 8 + 11 = 83 ≤ 83`, `2*2 + 3*83 = 253 < 255`). -/
def rankV7BalLane4 : RankKemProfile :=
  { name := "Aliquot-Rank-v7-Bal-Lane4", m := 173, n := 44, k := 51,
    dA := 9, dB := 8, d2 := 11, LA := 8, LB := 21, Kgab := 2 }

/-- **Theorem (`Aliquot-Rank-v7-Bal-Lane4` Verified Zero-DFR Geometry & Algebraic Soundness):**
    1. Certifies exact geometry and `Lane4` capacity invariants for `m = 173, n = 44, k = 51,
       d = (9, 8, 11), L = (8, 21), N = 168, t = 83`: `9 * 8 + 11 = 83 ≤ 83`, `168 ≤ 173`,
       `44 < 51`, `8 ≤ 11`, and `2 * 2 + 3 * 83 = 253 < 255`.
    2. Over ANY `𝔽₂`-bilinear algebra `V` and ANY `[168, 2]` `IsMRDCode`, ANY pair of
       decryption error matrices `R·E_A + E_1·X + E_2` (`21 × 8`, row-major `L_B × L_A`, entries in `F_B/F_A/F_2`
       with dimensions `9, 8, 11`) flattens to vectors of `𝔽₂`-rank `≤ 83`, ensuring exact
       deterministic unique decoding `c₁ + e₁ = c₂ + e₂ → c₁ = c₂ ∧ e₁ = e₂` (`DFR = 0`). -/
theorem aliquot_rank_v7_bal_lane4_verified :
    (rankV7BalLane4.m = 173 ∧ rankV7BalLane4.n = 44 ∧ rankV7BalLane4.k = 51 ∧
      rankV7BalLane4.dA = 9 ∧ rankV7BalLane4.dB = 8 ∧ rankV7BalLane4.d2 = 11 ∧
      rankV7BalLane4.LA = 8 ∧ rankV7BalLane4.LB = 21 ∧ rankV7BalLane4.Kgab = 2 ∧
      rankV7BalLane4.errDimBound = 83 ∧ rankV7BalLane4.tgab = 83 ∧
      rankV7BalLane4.errDimBound ≤ rankV7BalLane4.tgab ∧
      rankV7BalLane4.Ngab = 168 ∧ rankV7BalLane4.Ngab ≤ rankV7BalLane4.m ∧
      rankV7BalLane4.n < rankV7BalLane4.k ∧ rankV7BalLane4.LA ≤ rankV7BalLane4.d2 ∧
      2 * rankV7BalLane4.Kgab + 3 * rankV7BalLane4.tgab = 253 ∧
      2 * rankV7BalLane4.Kgab + 3 * rankV7BalLane4.tgab < 255) ∧
    (∀ {V : Type u} [IsF2Algebra V] (bA : Fin 9 → V) (bB : Fin 8 → V) (b2 : Fin 11 → V)
       (R₁ R₂ : Fin 21 → Fin 51 → V) (EA₁ EA₂ : Fin 51 → Fin 8 → V)
       (E1₁ E1₂ : Fin 21 → Fin 44 → V) (X₁ X₂ : Fin 44 → Fin 8 → V)
       (E2₁ E2₂ : Fin 21 → Fin 8 → V),
       (∀ i r, InF2Span bB (R₁ i r) ∧ InF2Span bB (R₂ i r)) →
       (∀ r j, InF2Span bA (EA₁ r j) ∧ InF2Span bA (EA₂ r j)) →
       (∀ i r, InF2Span bB (E1₁ i r) ∧ InF2Span bB (E1₂ i r)) →
       (∀ r j, InF2Span bA (X₁ r j) ∧ InF2Span bA (X₂ r j)) →
       (∀ i j, InF2Span b2 (E2₁ i j) ∧ InF2Span b2 (E2₂ i j)) →
       let e₁ : Fin 168 → V := fun idx =>
         let i : Fin 21 := ⟨idx.val / 8, by omega⟩
         let j : Fin 8 := ⟨idx.val % 8, by omega⟩
         (algDot (R₁ i) (fun r => EA₁ r j) + algDot (E1₁ i) (fun r => X₁ r j)) + E2₁ i j
       let e₂ : Fin 168 → V := fun idx =>
         let i : Fin 21 := ⟨idx.val / 8, by omega⟩
         let j : Fin 8 := ⟨idx.val % 8, by omega⟩
         (algDot (R₂ i) (fun r => EA₂ r j) + algDot (E1₂ i) (fun r => X₂ r j)) + E2₂ i j;
       HasRankAtMost 83 e₁ ∧ HasRankAtMost 83 e₂ ∧
       ∀ {Code : (Fin 168 → V) → Prop}, IsMRDCode 168 2 Code →
         ∀ {c₁ c₂ : Fin 168 → V}, Code c₁ → Code c₂ →
           (fun idx => c₁ idx + e₁ idx) = (fun idx => c₂ idx + e₂ idx) →
           c₁ = c₂ ∧ e₁ = e₂) := by
  refine ⟨by decide, ?_⟩
  intro V _ bA bB b2 R₁ R₂ EA₁ EA₂ E1₁ E1₂ X₁ X₂ E2₁ E2₂ hR hEA hE1 hX hE2
  have hb1 := aliquot_rank_v5_error_subspace_bound bA bB b2 R₁ EA₁ E1₁ X₁ E2₁
    (fun i r => (hR i r).1) (fun r j => (hEA r j).1) (fun i r => (hE1 i r).1)
    (fun r j => (hX r j).1) (fun i j => (hE2 i j).1)
  have hb2 := aliquot_rank_v5_error_subspace_bound bA bB b2 R₂ EA₂ E1₂ X₂ E2₂
    (fun i r => (hR i r).2) (fun r j => (hEA r j).2) (fun i r => (hE1 i r).2)
    (fun r j => (hX r j).2) (fun i j => (hE2 i j).2)
  rcases hb1 with ⟨w1, hw1⟩
  rcases hb2 with ⟨w2, hw2⟩
  have he1 : HasRankAtMost 83 (fun idx : Fin 168 =>
      (algDot (R₁ ⟨idx.val / 8, by omega⟩) (fun r => EA₁ r ⟨idx.val % 8, by omega⟩) +
       algDot (E1₁ ⟨idx.val / 8, by omega⟩) (fun r => X₁ r ⟨idx.val % 8, by omega⟩)) +
      E2₁ ⟨idx.val / 8, by omega⟩ ⟨idx.val % 8, by omega⟩) :=
    ⟨w1, fun idx => hw1 ⟨idx.val / 8, by omega⟩ ⟨idx.val % 8, by omega⟩⟩
  have he2 : HasRankAtMost 83 (fun idx : Fin 168 =>
      (algDot (R₂ ⟨idx.val / 8, by omega⟩) (fun r => EA₂ r ⟨idx.val % 8, by omega⟩) +
       algDot (E1₂ ⟨idx.val / 8, by omega⟩) (fun r => X₂ r ⟨idx.val % 8, by omega⟩)) +
      E2₂ ⟨idx.val / 8, by omega⟩ ⟨idx.val % 8, by omega⟩) :=
    ⟨w2, fun idx => hw2 ⟨idx.val / 8, by omega⟩ ⟨idx.val % 8, by omega⟩⟩
  refine ⟨he1, he2, ?_⟩
  intro Code hMRD c₁ c₂ hc₁ hc₂ heq
  exact gabidulin_unique_decoding_zero_dfr hMRD (by decide) hc₁ hc₂ he1 he2 heq

/-- **Theorem (Exact Gabidulin `DFR = 0` Radius & Geometry Across All 3 Rank-v5 Profiles + `H2.4`):**
    Certifies `Bal: 74 ≤ 74`, `CompactPK: 83 ≤ 83`, `StdE2: 80 ≤ 83`, `V6-Cat1: 74 ≤ 74`,
    along with `N_gab ≤ m`, `k > n` (`ZD-P3-H2` guard), and `L_A ≤ d_2` (`BlockMM = 0` guard on Indep-`F_2`). -/
theorem aliquot_rank_v5_all_profiles_verified :
    (rankV5Bal128.errDimBound = 74 ∧ rankV5Bal128.tgab = 74 ∧
      rankV5Bal128.errDimBound ≤ rankV5Bal128.tgab ∧
      rankV5Bal128.Ngab ≤ rankV5Bal128.m ∧ rankV5Bal128.n < rankV5Bal128.k ∧
      rankV5Bal128.LA ≤ rankV5Bal128.d2) ∧
    (rankV5CompactPK128.errDimBound = 83 ∧ rankV5CompactPK128.tgab = 83 ∧
      rankV5CompactPK128.errDimBound ≤ rankV5CompactPK128.tgab ∧
      rankV5CompactPK128.Ngab ≤ rankV5CompactPK128.m ∧ rankV5CompactPK128.n < rankV5CompactPK128.k ∧
      rankV5CompactPK128.LA ≤ rankV5CompactPK128.d2) ∧
    (rankV5StdE2128.errDimBound = 80 ∧ rankV5StdE2128.tgab = 83 ∧
      rankV5StdE2128.errDimBound ≤ rankV5StdE2128.tgab ∧
      rankV5StdE2128.Ngab ≤ rankV5StdE2128.m ∧ rankV5StdE2128.n < rankV5StdE2128.k) ∧
    (rankV6Cat1.errDimBound = 74 ∧ rankV6Cat1.tgab = 74 ∧
      rankV6Cat1.errDimBound ≤ rankV6Cat1.tgab ∧ rankV6Cat1.Ngab ≤ rankV6Cat1.m) := by
  decide

/-- Self-contained primality predicate on `Nat` (`m ≥ 2` and no proper divisor `2 ≤ d < m`). -/
def IsPrimeNat (m : Nat) : Prop :=
  2 ≤ m ∧ ∀ d : Nat, 2 ≤ d → d < m → m % d ≠ 0

/-- Structural-recursion trial-division checker for `IsPrimeNat` (reduces cleanly in kernel `decide`). -/
def checkNoDivisorsAux (m d : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (m % d != 0) && checkNoDivisorsAux m (d + 1) k

def isPrimeBool (m : Nat) : Bool :=
  Nat.ble 2 m && checkNoDivisorsAux m 2 (m - 2)

theorem isPrime_149_151_173 :
    isPrimeBool 149 = true ∧ isPrimeBool 150 = false ∧
    isPrimeBool 151 = true ∧ isPrimeBool 173 = true := by
  decide

/-- **`Lemma 6.2` (Rank-Leg Extension-Degree Lower Bound `m ≥ 149 ⟹ m ≥ 151`):**
    1. Any deterministic rank-metric decoder distinguishing `≥ 2` messages against admissible
       errors in `F_A F_B + F_2` requires error differences of rank `2(d_A d_B + d_2)` not to span
       all of `𝔽_{2^m}`, i.e. `m ≥ 2(d_A d_B + d_2) + 1` (also forced by `d_A d_B + d_2 ≤ ⌊(N - K)/2⌋`
       with `K ≥ 1` and `N ≤ m`). Under `d_A, d_B ≥ 8` (`Thm P3-1`) and `d_2 ≥ L_A ≥ 10`
       (`ZD-P5B-ZEROE2` at balanced `L_A = 10`), `m ≥ 2(8 · 8 + 10) + 1 = 149`.
    2. Furthermore, under `IsPrimeNat m` (`Thm P3-1(b)` subfield-attack exclusion), BOTH the balanced
       matrix geometry `N = 10 · L_B ≥ 149` (which forces `L_B ≥ 15 ⟹ m ≥ N ≥ 150`) AND any `K_gab ≥ 2`
       Gabidulin payload (`m ≥ N ≥ 2(d_A d_B + d_2) + K_gab ≥ 150`) exclude `m = 149` and `m = 150`
       (`150 = 2 × 75`), proving **`m ≥ 151`** (achieved tightly at `m = 151`)! -/
theorem opus_lemma_6_2_extension_degree_floor
    (m N K dA dB d2 LA LB : Nat)
    (hdA : 8 ≤ dA) (hdB : 8 ≤ dB) (hLA : 10 ≤ LA) (hd2 : LA ≤ d2)
    (hK : 1 ≤ K) (hNm : N ≤ m)
    (hDec : dA * dB + d2 ≤ (N - K) / 2) :
    149 ≤ 2 * (dA * dB + d2) + 1 ∧
    2 * (dA * dB + d2) + 1 ≤ m ∧
    149 ≤ m ∧
    ((N = LA * LB ∧ LA = 10 ∧ IsPrimeNat m) → 151 ≤ m) ∧
    ((2 ≤ K ∧ IsPrimeNat m) → 151 ≤ m) := by
  have hmul64 : 64 ≤ dA * dB := Nat.mul_le_mul hdA hdB
  have hsum74 : 74 ≤ dA * dB + d2 := by omega
  have h149_lhs : 149 ≤ 2 * (dA * dB + d2) + 1 := by omega
  have h2t : 2 * (dA * dB + d2) + K ≤ N := by omega
  have hm_bound : 2 * (dA * dB + d2) + 1 ≤ m := by omega
  refine ⟨h149_lhs, hm_bound, by omega, ?_, ?_⟩
  · rintro ⟨hNprod, hLA10, hPrime⟩
    subst hLA10
    have hLB15 : 15 ≤ LB := by omega
    have hN150 : 150 ≤ N := by omega
    have hm150 : 150 ≤ m := by omega
    by_cases hm_eq : m = 150
    · exfalso
      have hdiv2 := hPrime.2 2 (by omega) (by omega)
      subst hm_eq
      exact hdiv2 rfl
    · omega
  · rintro ⟨hK2, hPrime⟩
    have hm150 : 150 ≤ m := by omega
    by_cases hm_eq : m = 150
    · exfalso
      have hdiv2 := hPrime.2 2 (by omega) (by omega)
      subst hm_eq
      exact hdiv2 rfl
    · omega

end InkPoolProofs.AliquotZeroDFR
