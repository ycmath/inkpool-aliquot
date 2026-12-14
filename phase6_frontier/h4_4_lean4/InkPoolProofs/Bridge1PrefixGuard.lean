/-
  InkPool / Aliquot Phase 6 — Track H4.4 Implementation Bridge 1
  Module: InkPoolProofs.Bridge1PrefixGuard

  Machine-checked proof of the Non-Full-Ring (`1 ≤ R ≤ 32^4 = 1,048,576`) 4D Radix-32
  Lexicographic Prefix Guard Soundness, Completeness, and Out-of-Bounds Rejection for
  `InkPool-LRS-Tensor-128` (`H3.4`).

  Directly matches the concrete circuit implementation in:
  - `phase5_horizon/analysis/axis5c_privacy_design.py:2682-2696`
  - `phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs:3857-3885`
-/

import InkPoolProofs.NybergAndTensor

namespace InkPoolProofs.Bridge1PrefixGuard

open InkPoolProofs.NybergAndTensor

/-- Flat ring index `i₀ + 32 i₁ + 32^2 i₂ + 32^3 i₃ ∈ [0, 1,048,576)` for a 4D radix-32 tuple. -/
def ringIndex32 (i₀ i₁ i₂ i₃ : Fin 32) : Nat :=
  i₀.val + 32 * i₁.val + 1024 * i₂.val + 32768 * i₃.val

theorem ringIndex32_lt_max (i₀ i₁ i₂ i₃ : Fin 32) :
    ringIndex32 i₀ i₁ i₂ i₃ < 1048576 := by
  unfold ringIndex32
  omega

/-- Radix-32 digits of `R` (`R = d₀ + 32 d₁ + 32^2 d₂ + 32^3 d₃` for `R < 32^4`). -/
def digit0 (R : Nat) : Nat := R % 32
def digit1 (R : Nat) : Nat := (R / 32) % 32
def digit2 (R : Nat) : Nat := (R / 1024) % 32
def digit3 (R : Nat) : Nat := (R / 32768) % 32

theorem digit0_lt (R : Nat) : digit0 R < 32 := Nat.mod_lt _ (by decide)
theorem digit1_lt (R : Nat) : digit1 R < 32 := Nat.mod_lt _ (by decide)
theorem digit2_lt (R : Nat) : digit2 R < 32 := Nat.mod_lt _ (by decide)
theorem digit3_lt (R : Nat) : digit3 R < 32 := Nat.mod_lt _ (by decide)

theorem radix32_digits_reconstruct {R : Nat} (hR : R < 1048576) :
    digit0 R + 32 * digit1 R + 1024 * digit2 R + 32768 * digit3 R = R := by
  unfold digit0 digit1 digit2 digit3
  omega

/-- Bit-exact equivalence between arithmetic radix-32 digits and Rust's bit-shift/mask
    extraction (`axis5c_privacy.rs:3859-3865`: `r & 31`, `(r >> 5) & 31`, `(r >> 10) & 31`,
    `(r >> 15) & 31`). -/
theorem radix32_digits_bitmask_eq_rust (R : Nat) :
    (R &&& 31) = digit0 R ∧
    ((R >>> 5) &&& 31) = digit1 R ∧
    ((R >>> 10) &&& 31) = digit2 R ∧
    ((R >>> 15) &&& 31) = digit3 R := by
  have hmod : ∀ x : Nat, (x &&& 31) = x % 32 := by
    intro x
    have h := Nat.and_two_pow_sub_one_eq_mod x 5
    simpa using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [digit0] using hmod R
  · rw [hmod, Nat.shiftRight_eq_div_pow]; rfl
  · rw [hmod, Nat.shiftRight_eq_div_pow]; rfl
  · rw [hmod, Nat.shiftRight_eq_div_pow]; rfl

/-- Exact 4D radix-32 lexicographic characterization of `ringIndex32 i₀ i₁ i₂ i₃ < R`
    for every `R < 32^4`. -/
theorem lex_prefix_4d_radix32_iff (i₀ i₁ i₂ i₃ : Fin 32) {R : Nat} (hR : R < 1048576) :
    ringIndex32 i₀ i₁ i₂ i₃ < R ↔
      (¬ (digit3 R + 1 ≤ i₃.val)) ∧
      (i₃.val = digit3 R → ¬ (digit2 R + 1 ≤ i₂.val)) ∧
      (i₃.val = digit3 R ∧ i₂.val = digit2 R → ¬ (digit1 R + 1 ≤ i₁.val)) ∧
      (i₃.val = digit3 R ∧ i₂.val = digit2 R ∧ i₁.val = digit1 R → ¬ (digit0 R ≤ i₀.val)) := by
  unfold ringIndex32 digit0 digit1 digit2 digit3
  omega

/-! ### Algebraic Tail-Sum & Concrete Prefix-Guard Circuit Semantics -/

/-- Exact field tail sum `∑_{a : Fin n, a ≥ start} e a` matching
    `e_dims_bw[d].xor_range_single_bit(start_forbid, b_rad)` (Rust) and
    `e_dims_bw[d].matmul_f2(tail_mat)` (Python). -/
def finTailSum {F : Type u} [Zero F] [Add F] {n : Nat} (e : Fin n → F) (start : Nat) : F :=
  finSum (fun a : Fin n => if start ≤ a.val then e a else 0)

/-- Predicate stating that `e : Fin n → F` is a strict one-hot selector at index `i`. -/
def IsOneHotAt {F : Type u} [Zero F] [One F] {n : Nat} (e : Fin n → F) (i : Fin n) : Prop :=
  e i = 1 ∧ ∀ j : Fin n, j ≠ i → e j = 0

/-- Canonical one-hot vector at `i : Fin n` over any type with `0, 1`. -/
def oneHotVec {F : Type u} [Zero F] [One F] {n : Nat} (i : Fin n) : Fin n → F :=
  fun a => if a = i then 1 else 0

theorem finSum_eq_single {F : Type u} [IsField F] :
    ∀ {n : Nat} (f : Fin n → F) (i : Fin n),
      (∀ j : Fin n, j ≠ i → f j = 0) → finSum f = f i
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, f, ⟨0, _⟩, hzero => by
      simp only [finSum]
      have htail : finSum (fun j : Fin m => f j.succ) = 0 := by
        apply finSum_eq_zero_of_forall_zero
        intro j
        apply hzero j.succ
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      rw [htail, IsField.add_zero]
  | m + 1, f, ⟨k + 1, hk⟩, hzero => by
      simp only [finSum]
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
        apply hzero ⟨0, Nat.zero_lt_succ m⟩
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      rw [h0, IsField.zero_add]
      have hrec := finSum_eq_single (fun j : Fin m => f j.succ)
        ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        (fun j hj => by
          apply hzero j.succ
          intro h
          apply hj
          apply Fin.eq_of_val_eq
          have hv := congrArg Fin.val h
          simp at hv
          exact hv)
      exact hrec

theorem finTailSum_of_oneHot {F : Type u} [IsField F] {n : Nat}
    {e : Fin n → F} {i : Fin n} (hoh : IsOneHotAt e i) (start : Nat) :
    finTailSum e start = if start ≤ i.val then 1 else 0 := by
  unfold finTailSum
  rw [finSum_eq_single _ i]
  · simp [hoh.1]
  · intro j hj
    split
    · exact hoh.2 j hj
    · rfl

/-- Exact 4D radix-32 non-full-ring prefix guard equations emitted by `InkPool-LRS-Tensor-128`
    (`axis5c_privacy_design.py:2682-2696`, `axis5c_privacy.rs:3857-3885`).
    - When `R < 32^4`: enforces the `≤ 4` lexicographic guard polynomials gated identically by
      `start_forbid < 32` (`d = 3, 2, 1` use `q_d + 1`; `d = 0` uses `q_0`, always `< 32`).
    - When `R ≥ 32^4` (specifically full capacity `R = 32^4 = 1,048,576`): emits `0` guards (`True`). -/
def PrefixGuardCircuitR {F : Type u} [IsField F]
    (e₀ e₁ e₂ e₃ : Fin 32 → F) (R : Nat) : Prop :=
  if R < 1048576 then
    let q₀ : Fin 32 := ⟨digit0 R, digit0_lt R⟩
    let q₁ : Fin 32 := ⟨digit1 R, digit1_lt R⟩
    let q₂ : Fin 32 := ⟨digit2 R, digit2_lt R⟩
    let q₃ : Fin 32 := ⟨digit3 R, digit3_lt R⟩
    (q₃.val + 1 < 32 → finTailSum e₃ (q₃.val + 1) = 0) ∧
    (q₂.val + 1 < 32 → e₃ q₃ * finTailSum e₂ (q₂.val + 1) = 0) ∧
    (q₁.val + 1 < 32 → (e₃ q₃ * e₂ q₂) * finTailSum e₁ (q₁.val + 1) = 0) ∧
    (((e₃ q₃ * e₂ q₂) * e₁ q₁) * finTailSum e₀ q₀.val = 0)
  else
    True

theorem oneHot_eval_eq_ite {F : Type u} [Zero F] [One F] {n : Nat}
    {e : Fin n → F} {i : Fin n} (hoh : IsOneHotAt e i) (q : Fin n) :
    e q = if i.val = q.val then 1 else 0 := by
  by_cases h : i.val = q.val
  · have hfin : q = i := Fin.eq_of_val_eq h.symm
    subst hfin
    simp [hoh.1]
  · have hne : q ≠ i := fun heq => h (congrArg Fin.val heq).symm
    simp [h, hoh.2 q hne]

private theorem field_one_ne_zero {F : Type u} [IsField F] : (1 : F) ≠ 0 :=
  fun h => IsField.zero_ne_one h.symm

/-- **Main Bridge 1 Theorem (Non-Full-Ring `R ≤ 32^4` Lexicographic Prefix Guard Equivalence):**
    Over ANY field `F` (including `GF(2^128)` / `GF(2^256)`), for EVERY ring size
    `1 ≤ R ≤ 32^4 = 1,048,576` (in fact every `0 ≤ R ≤ 1,048,576`) and EVERY 4D one-hot
    selector tuple `(e₀, e₁, e₂, e₃)` with active indices `(i₀, i₁, i₂, i₃) ∈ (Fin 32)^4`,
    the concrete `InkPool-LRS-Tensor-128` prefix-guard circuit equations hold **if and only if**
    `i₀ + 32 i₁ + 32^2 i₂ + 32^3 i₃ < R`. -/
theorem h34_nonfull_ring_prefix_guard_iff {F : Type u} [IsField F]
    (e₀ e₁ e₂ e₃ : Fin 32 → F)
    (i₀ i₁ i₂ i₃ : Fin 32)
    (h0 : IsOneHotAt e₀ i₀) (h1 : IsOneHotAt e₁ i₁)
    (h2 : IsOneHotAt e₂ i₂) (h3 : IsOneHotAt e₃ i₃)
    (R : Nat) (hR_le : R ≤ 1048576) :
    PrefixGuardCircuitR e₀ e₁ e₂ e₃ R ↔ ringIndex32 i₀ i₁ i₂ i₃ < R := by
  unfold PrefixGuardCircuitR
  by_cases hR : R < 1048576
  · simp only [hR, ↓reduceIte]
    rw [lex_prefix_4d_radix32_iff i₀ i₁ i₂ i₃ hR]
    let q₀ : Fin 32 := ⟨digit0 R, digit0_lt R⟩
    let q₁ : Fin 32 := ⟨digit1 R, digit1_lt R⟩
    let q₂ : Fin 32 := ⟨digit2 R, digit2_lt R⟩
    let q₃ : Fin 32 := ⟨digit3 R, digit3_lt R⟩
    have ht3 : finTailSum e₃ (digit3 R + 1) = if digit3 R + 1 ≤ i₃.val then 1 else 0 :=
      finTailSum_of_oneHot h3 (digit3 R + 1)
    have ht2 : finTailSum e₂ (digit2 R + 1) = if digit2 R + 1 ≤ i₂.val then 1 else 0 :=
      finTailSum_of_oneHot h2 (digit2 R + 1)
    have ht1 : finTailSum e₁ (digit1 R + 1) = if digit1 R + 1 ≤ i₁.val then 1 else 0 :=
      finTailSum_of_oneHot h1 (digit1 R + 1)
    have ht0 : finTailSum e₀ (digit0 R) = if digit0 R ≤ i₀.val then 1 else 0 :=
      finTailSum_of_oneHot h0 (digit0 R)
    have he3 : e₃ q₃ = if i₃.val = digit3 R then 1 else 0 := oneHot_eval_eq_ite h3 q₃
    have he2 : e₂ q₂ = if i₂.val = digit2 R then 1 else 0 := oneHot_eval_eq_ite h2 q₂
    have he1 : e₁ q₁ = if i₁.val = digit1 R then 1 else 0 := oneHot_eval_eq_ite h1 q₁
    change ((digit3 R + 1 < 32 → finTailSum e₃ (digit3 R + 1) = 0) ∧
      (digit2 R + 1 < 32 → e₃ q₃ * finTailSum e₂ (digit2 R + 1) = 0) ∧
      (digit1 R + 1 < 32 → (e₃ q₃ * e₂ q₂) * finTailSum e₁ (digit1 R + 1) = 0) ∧
      (((e₃ q₃ * e₂ q₂) * e₁ q₁) * finTailSum e₀ (digit0 R) = 0)) ↔ _
    rw [ht3, ht2, ht1, ht0, he3, he2, he1]
    constructor
    · rintro ⟨hg3, hg2, hg1, hg0⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hge3
        have hlt : digit3 R + 1 < 32 := by omega
        have hres := hg3 hlt
        simp only [hge3, ↓reduceIte] at hres
        exact field_one_ne_zero hres
      · intro heq3 hge2
        have hlt : digit2 R + 1 < 32 := by omega
        have hres := hg2 hlt
        simp only [heq3, hge2, ↓reduceIte, IsField.one_mul] at hres
        exact field_one_ne_zero hres
      · rintro ⟨heq3, heq2⟩ hge1
        have hlt : digit1 R + 1 < 32 := by omega
        have hres := hg1 hlt
        simp only [heq3, heq2, hge1, ↓reduceIte, IsField.one_mul] at hres
        exact field_one_ne_zero hres
      · rintro ⟨heq3, heq2, heq1⟩ hge0
        simp only [heq3, heq2, heq1, hge0, ↓reduceIte, IsField.one_mul] at hg0
        exact field_one_ne_zero hg0
    · rintro ⟨hc3, hc2, hc1, hc0⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _
        simp [hc3]
      · intro _
        by_cases heq3 : i₃.val = digit3 R
        · have hnot2 : ¬ (digit2 R + 1 ≤ i₂.val) := hc2 heq3
          simp [heq3, hnot2, mul_zero]
        · simp [heq3, zero_mul]
      · intro _
        by_cases heq3 : i₃.val = digit3 R
        · by_cases heq2 : i₂.val = digit2 R
          · have hnot1 : ¬ (digit1 R + 1 ≤ i₁.val) := hc1 ⟨heq3, heq2⟩
            simp [heq3, heq2, hnot1, mul_zero]
          · simp [heq3, heq2, mul_zero, zero_mul]
        · simp [heq3, zero_mul]
      · by_cases heq3 : i₃.val = digit3 R
        · by_cases heq2 : i₂.val = digit2 R
          · by_cases heq1 : i₁.val = digit1 R
            · have hnot0 : ¬ (digit0 R ≤ i₀.val) := hc0 ⟨heq3, heq2, heq1⟩
              simp [heq3, heq2, heq1, hnot0, mul_zero]
            · simp [heq3, heq2, heq1, mul_zero, zero_mul]
          · simp [heq3, heq2, mul_zero, zero_mul]
        · simp [heq3, zero_mul]
  · have hReq : R = 1048576 := by omega
    subst hReq
    simp only [Nat.lt_irrefl, ↓reduceIte, true_iff]
    exact ringIndex32_lt_max i₀ i₁ i₂ i₃

/-- Char-2 one-hot orthogonality constraints for a single 32-way selector vector (`H3.4`). -/
def OneHotOrthConstraints {F : Type u} [IsCharTwoField F] (e : Fin 32 → F) : Prop :=
  finSum e = 1 ∧ (∀ a b : Fin 32, a < b → e a * e b = 0) ∧ (∀ a : Fin 32, e a * e a = e a)

theorem oneHotVec_satisfies_constraints {F : Type u} [IsCharTwoField F] (i : Fin 32) :
    OneHotOrthConstraints (oneHotVec (F := F) i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finSum_eq_single (oneHotVec (F := F) i) i]
    · simp [oneHotVec]
    · intro j hj
      simp [oneHotVec, hj]
  · intro a b hab
    unfold oneHotVec
    by_cases ha : a = i
    · subst ha
      have hb : b ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ hab
      simp [hb, mul_zero]
    · simp [ha, zero_mul]
  · intro a
    unfold oneHotVec
    by_cases ha : a = i
    · simp [ha, IsField.mul_one]
    · simp [ha, mul_zero]

theorem oneHotVec_isOneHotAt {F : Type u} [Zero F] [One F] (i : Fin 32) :
    IsOneHotAt (oneHotVec (F := F) i) i :=
  ⟨by simp [oneHotVec], fun j hj => by simp [oneHotVec, hj]⟩

/-- Canonical 4D radix-32 one-hot encoding of a flat index `idx ∈ [0, 32^4)`. -/
def encodeRingIdx32 {F : Type u} [Zero F] [One F] (idx : Nat) :
    (Fin 32 → F) × (Fin 32 → F) × (Fin 32 → F) × (Fin 32 → F) :=
  (oneHotVec ⟨digit0 idx, digit0_lt idx⟩,
   oneHotVec ⟨digit1 idx, digit1_lt idx⟩,
   oneHotVec ⟨digit2 idx, digit2_lt idx⟩,
   oneHotVec ⟨digit3 idx, digit3_lt idx⟩)

/-- **End-to-End `H3.4` Non-Full-Ring Soundness Theorem (`1 ≤ R ≤ 32^4`):**
    Combining `NybergAndTensor.h34_onehot_orthogonality_soundness_char2` with
    `h34_nonfull_ring_prefix_guard_iff`: any 4D witness `(e₀, e₁, e₂, e₃)` over any
    characteristic-2 field satisfying the `1,984` pairwise-orthogonality one-hot equations
    AND the `≤ 4` prefix guard equations selects a **UNIQUE** ring position
    `π = (i₀, i₁, i₂, i₃) ∈ (Fin 32)^4` whose flat index satisfies `0 ≤ ringIndex32 π < R`! -/
theorem h34_nonfull_ring_tensor_end_to_end_soundness {F : Type u} [IsCharTwoField F]
    (e₀ e₁ e₂ e₃ : Fin 32 → F) (R : Nat) (_hR_pos : 1 ≤ R) (hR_le : R ≤ 1048576)
    (hc0 : OneHotOrthConstraints e₀)
    (hc1 : OneHotOrthConstraints e₁)
    (hc2 : OneHotOrthConstraints e₂)
    (hc3 : OneHotOrthConstraints e₃)
    (hpref : PrefixGuardCircuitR e₀ e₁ e₂ e₃ R) :
    ∃ π : Fin 32 × Fin 32 × Fin 32 × Fin 32,
      ringIndex32 π.1 π.2.1 π.2.2.1 π.2.2.2 < R ∧
      (e₀ π.1 * e₁ π.2.1 * e₂ π.2.2.1 * e₃ π.2.2.2 = 1) ∧
      (∀ j : Fin 32 × Fin 32 × Fin 32 × Fin 32, j ≠ π →
        e₀ j.1 * e₁ j.2.1 * e₂ j.2.2.1 * e₃ j.2.2.2 = 0) := by
  rcases h34_onehot_orthogonality_soundness_char2 e₀ hc0.1 hc0.2.1 hc0.2.2 with ⟨i₀, hi₀, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e₁ hc1.1 hc1.2.1 hc1.2.2 with ⟨i₁, hi₁, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e₂ hc2.1 hc2.2.1 hc2.2.2 with ⟨i₂, hi₂, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e₃ hc3.1 hc3.2.1 hc3.2.2 with ⟨i₃, hi₃, _⟩
  have hlt : ringIndex32 i₀ i₁ i₂ i₃ < R :=
    (h34_nonfull_ring_prefix_guard_iff e₀ e₁ e₂ e₃ i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃ R hR_le).mp hpref
  refine ⟨(i₀, i₁, i₂, i₃), hlt, ?_, ?_⟩
  · rw [hi₀.1, hi₁.1, hi₂.1, hi₃.1, IsField.mul_one, IsField.mul_one, IsField.mul_one]
  · rintro ⟨j₀, j₁, j₂, j₃⟩ hj
    by_cases c0 : j₀ = i₀
    · by_cases c1 : j₁ = i₁
      · by_cases c2 : j₂ = i₂
        · have c3 : j₃ ≠ i₃ := by
            intro c3; apply hj; subst c0; subst c1; subst c2; subst c3; rfl
          rw [hi₃.2 j₃ c3, mul_zero]
        · rw [hi₂.2 j₂ c2, mul_zero, zero_mul]
      · rw [hi₁.2 j₁ c1, mul_zero, zero_mul, zero_mul]
    · rw [hi₀.2 j₀ c0, zero_mul, zero_mul, zero_mul]

/-- **End-to-End `H3.4` Completeness & Out-of-Bounds Forgery Rejection (`1 ≤ R ≤ 32^4`):**
    1. Every valid signer index `idx < R` has a canonical 4D encoding satisfying ALL one-hot
       orthogonality constraints and ALL prefix guards (`PrefixGuardCircuitR`), reconstructing `idx`.
    2. Every out-of-bounds zero-padded slot `R ≤ idx < 32^4` is strictly REJECTED by
       `PrefixGuardCircuitR`, closing the `F_CRS(0) = 0` out-of-bounds forgery surface. -/
theorem h34_nonfull_ring_completeness_and_oob_rejection {F : Type u} [IsCharTwoField F]
    (R : Nat) (_hR_pos : 1 ≤ R) (hR_le : R ≤ 1048576) :
    (∀ idx : Nat, idx < R →
      let enc := encodeRingIdx32 (F := F) idx
      OneHotOrthConstraints enc.1 ∧
      OneHotOrthConstraints enc.2.1 ∧
      OneHotOrthConstraints enc.2.2.1 ∧
      OneHotOrthConstraints enc.2.2.2 ∧
      PrefixGuardCircuitR enc.1 enc.2.1 enc.2.2.1 enc.2.2.2 R ∧
      ringIndex32 ⟨digit0 idx, digit0_lt idx⟩ ⟨digit1 idx, digit1_lt idx⟩
                  ⟨digit2 idx, digit2_lt idx⟩ ⟨digit3 idx, digit3_lt idx⟩ = idx) ∧
    (∀ idx : Nat, R ≤ idx → idx < 1048576 →
      let enc := encodeRingIdx32 (F := F) idx
      ¬ PrefixGuardCircuitR enc.1 enc.2.1 enc.2.2.1 enc.2.2.2 R) := by
  constructor
  · intro idx hidx
    let d0 : Fin 32 := ⟨digit0 idx, digit0_lt idx⟩
    let d1 : Fin 32 := ⟨digit1 idx, digit1_lt idx⟩
    let d2 : Fin 32 := ⟨digit2 idx, digit2_lt idx⟩
    let d3 : Fin 32 := ⟨digit3 idx, digit3_lt idx⟩
    have hidx_max : idx < 1048576 := by omega
    have hrec : ringIndex32 d0 d1 d2 d3 = idx := radix32_digits_reconstruct hidx_max
    refine ⟨oneHotVec_satisfies_constraints d0,
            oneHotVec_satisfies_constraints d1,
            oneHotVec_satisfies_constraints d2,
            oneHotVec_satisfies_constraints d3,
            ?_, hrec⟩
    dsimp only [encodeRingIdx32]
    rw [h34_nonfull_ring_prefix_guard_iff _ _ _ _ d0 d1 d2 d3
        (oneHotVec_isOneHotAt d0) (oneHotVec_isOneHotAt d1)
        (oneHotVec_isOneHotAt d2) (oneHotVec_isOneHotAt d3) R hR_le, hrec]
    exact hidx
  · intro idx hge hlt
    dsimp only [encodeRingIdx32]
    intro hpref
    let d0 : Fin 32 := ⟨digit0 idx, digit0_lt idx⟩
    let d1 : Fin 32 := ⟨digit1 idx, digit1_lt idx⟩
    let d2 : Fin 32 := ⟨digit2 idx, digit2_lt idx⟩
    let d3 : Fin 32 := ⟨digit3 idx, digit3_lt idx⟩
    have hrec : ringIndex32 d0 d1 d2 d3 = idx := radix32_digits_reconstruct hlt
    have hltR : ringIndex32 d0 d1 d2 d3 < R :=
      (h34_nonfull_ring_prefix_guard_iff _ _ _ _ d0 d1 d2 d3
        (oneHotVec_isOneHotAt d0) (oneHotVec_isOneHotAt d1)
        (oneHotVec_isOneHotAt d2) (oneHotVec_isOneHotAt d3) R hR_le).mp hpref
    omega

/-! ### 4D Zero-Padded Ring Tensor Contraction Soundness -/

/-- Exact 4D tensor contraction `∑_{i₀,i₁,i₂,i₃ : Fin 32} (e₀ i₀ * e₁ i₁ * e₂ i₂ * e₃ i₃) * T i₀ i₁ i₂ i₃`
    matching `contract_ring_tensor_prover_poly` / `contract_ring_tensor_eval`
    (`axis5c_privacy.rs:3895-3915`, `axis5c_privacy_design.py:2706-2711`). -/
def tensorContract4D {F : Type u} [Zero F] [Add F] [Mul F]
    (e₀ e₁ e₂ e₃ : Fin 32 → F)
    (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → F) : F :=
  finSum fun i₃ : Fin 32 =>
    finSum fun i₂ : Fin 32 =>
      finSum fun i₁ : Fin 32 =>
        finSum fun i₀ : Fin 32 =>
          (e₀ i₀ * e₁ i₁ * e₂ i₂ * e₃ i₃) * T i₀ i₁ i₂ i₃

/-- Zero-padded 4D ring tensor for a non-full ring `ringPK : Fin R → F` (`R ≤ 32^4`):
    stores `ringPK[idx]` when `idx = ringIndex32 i₀ i₁ i₂ i₃ < R`, and `0` on out-of-bounds slots `≥ R`. -/
def paddedRingTensor {F : Type u} [Zero F] {R : Nat} (ringPK : Fin R → F) :
    Fin 32 → Fin 32 → Fin 32 → Fin 32 → F :=
  fun i₀ i₁ i₂ i₃ =>
    if h : ringIndex32 i₀ i₁ i₂ i₃ < R then ringPK ⟨ringIndex32 i₀ i₁ i₂ i₃, h⟩ else 0

theorem tensorContract4D_of_oneHot {F : Type u} [IsField F]
    (e₀ e₁ e₂ e₃ : Fin 32 → F) (p₀ p₁ p₂ p₃ : Fin 32)
    (h0 : IsOneHotAt e₀ p₀) (h1 : IsOneHotAt e₁ p₁)
    (h2 : IsOneHotAt e₂ p₂) (h3 : IsOneHotAt e₃ p₃)
    (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → F) :
    tensorContract4D e₀ e₁ e₂ e₃ T = T p₀ p₁ p₂ p₃ := by
  unfold tensorContract4D
  rw [finSum_eq_single _ p₃]
  · rw [finSum_eq_single _ p₂]
    · rw [finSum_eq_single _ p₁]
      · rw [finSum_eq_single _ p₀]
        · rw [h0.1, h1.1, h2.1, h3.1, IsField.mul_one, IsField.mul_one, IsField.mul_one, IsField.one_mul]
        · intro i₀ hi₀; rw [h0.2 i₀ hi₀, zero_mul, zero_mul, zero_mul, zero_mul]
      · intro i₁ hi₁
        apply finSum_eq_zero_of_forall_zero; intro i₀
        rw [h1.2 i₁ hi₁, mul_zero, zero_mul, zero_mul, zero_mul]
    · intro i₂ hi₂
      apply finSum_eq_zero_of_forall_zero; intro i₁
      apply finSum_eq_zero_of_forall_zero; intro i₀
      rw [h2.2 i₂ hi₂, mul_zero, zero_mul, zero_mul]
  · intro i₃ hi₃
    apply finSum_eq_zero_of_forall_zero; intro i₂
    apply finSum_eq_zero_of_forall_zero; intro i₁
    apply finSum_eq_zero_of_forall_zero; intro i₀
    rw [h3.2 i₃ hi₃, mul_zero, zero_mul]

/-- **End-to-End 4D Padded-Ring Tensor Contraction Extraction Theorem (`1 ≤ R ≤ 32^4`):**
    Any 4D witness `(e₀, e₁, e₂, e₃)` satisfying `OneHotOrthConstraints` and `PrefixGuardCircuitR`
    contracts the zero-padded ring tensor `paddedRingTensor ringPK` to an authentic in-range ring
    member `ringPK idx` (`idx < R`), ruling out every out-of-bounds zero-slot forgery identically! -/
theorem h34_nonfull_ring_tensor_contraction_eq_pk {F : Type u} [IsCharTwoField F]
    {R : Nat} (_hR_pos : 1 ≤ R) (hR_le : R ≤ 1048576)
    (ringPK : Fin R → F)
    (e₀ e₁ e₂ e₃ : Fin 32 → F)
    (hc0 : OneHotOrthConstraints e₀) (hc1 : OneHotOrthConstraints e₁)
    (hc2 : OneHotOrthConstraints e₂) (hc3 : OneHotOrthConstraints e₃)
    (hpref : PrefixGuardCircuitR e₀ e₁ e₂ e₃ R) :
    ∃ idx : Fin R, tensorContract4D e₀ e₁ e₂ e₃ (paddedRingTensor ringPK) = ringPK idx := by
  rcases h34_onehot_orthogonality_soundness_char2 e₀ hc0.1 hc0.2.1 hc0.2.2 with ⟨i₀, hi₀, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e₁ hc1.1 hc1.2.1 hc1.2.2 with ⟨i₁, hi₁, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e₂ hc2.1 hc2.2.1 hc2.2.2 with ⟨i₂, hi₂, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e₃ hc3.1 hc3.2.1 hc3.2.2 with ⟨i₃, hi₃, _⟩
  have hlt : ringIndex32 i₀ i₁ i₂ i₃ < R :=
    (h34_nonfull_ring_prefix_guard_iff e₀ e₁ e₂ e₃ i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃ R hR_le).mp hpref
  refine ⟨⟨ringIndex32 i₀ i₁ i₂ i₃, hlt⟩, ?_⟩
  rw [tensorContract4D_of_oneHot e₀ e₁ e₂ e₃ i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃ (paddedRingTensor ringPK)]
  simp only [paddedRingTensor, hlt, ↓reduceDIte]

end InkPoolProofs.Bridge1PrefixGuard
