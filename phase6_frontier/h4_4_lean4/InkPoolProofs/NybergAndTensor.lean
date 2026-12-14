/-
  InkPool / Aliquot Phase 6 — Track H4.4 Formal Verification
  Module: InkPoolProofs.NybergAndTensor

  Machine-checked proofs of:
  1. Lemma P5C-3: Deterministic Abort-Free Total Nyberg S-Box Gadget over arbitrary fields
     and characteristic-2 fields (used in Rain-128, RainJive-256, InkPool-LRS, and Blind-2PC).
  2. H3.4 Tensor One-Hot Orthogonality Soundness: Over any field of characteristic 2,
     `∑_a e_a = 1 ∧ (∀ a < b, e_a * e_b = 0) ∧ (∀ a, e_a^2 = e_a)` forces a unique
     one-hot index `i` (`e_i = 1` and `∀ j ≠ i, e_j = 0`), eliminating the characteristic-2
     odd-weight 3-sum XOR forgery trap across `R = 32^4 = 2^20` ring members.
-/

namespace InkPoolProofs.NybergAndTensor

/-- Self-contained axiomatization of a commutative field `F` with totalized `0⁻¹ = 0`. -/
class IsField (F : Type u) extends Zero F, One F, Add F, Neg F, Sub F, Mul F, Inv F where
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, 0 + a = a
  add_zero : ∀ a : F, a + 0 = a
  neg_add_cancel : ∀ a : F, -a + a = 0
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, 1 * a = a
  mul_one : ∀ a : F, a * 1 = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : F, (a + b) * c = a * c + b * c
  zero_ne_one : (0 : F) ≠ 1
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * a⁻¹ = 1
  inv_zero : (0 : F)⁻¹ = 0

/-- A commutative field of characteristic 2 (`∀ a, a + a = 0`, such as `𝔽₂` or `𝔽_{2^128}`). -/
class IsCharTwoField (F : Type u) extends IsField F where
  char_two : ∀ a : F, a + a = 0

section FieldLemmas

variable {F : Type u} [IsField F]

theorem add_neg_cancel (a : F) : a + (-a) = 0 := by
  rw [IsField.add_comm, IsField.neg_add_cancel]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun t => -a + t) h
  rw [← IsField.add_assoc, ← IsField.add_assoc, IsField.neg_add_cancel,
      IsField.zero_add, IsField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (a := c)
  rw [IsField.add_comm c a, IsField.add_comm c b]
  exact h

theorem zero_mul (a : F) : (0 : F) * a = 0 := by
  apply add_left_cancel (a := (0 : F) * a)
  rw [← IsField.right_distrib, IsField.zero_add, IsField.add_zero]

theorem mul_zero (a : F) : a * (0 : F) = 0 := by
  rw [IsField.mul_comm, zero_mul]

theorem inv_mul_cancel {a : F} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [IsField.mul_comm, IsField.mul_inv_cancel a ha]

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · apply Or.inr
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (fun t => a⁻¹ * t) h
    rw [← IsField.mul_assoc, inv_mul_cancel ha, IsField.one_mul, mul_zero] at h1
    exact h1

theorem eq_inv_of_mul_eq_one {a b : F} (ha : a ≠ 0) (h : a * b = 1) : b = a⁻¹ := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * 1 := congrArg (fun t => a⁻¹ * t) h
  rw [← IsField.mul_assoc, inv_mul_cancel ha, IsField.one_mul, IsField.mul_one] at h1
  exact h1

theorem sub_self (a : F) : a - a = 0 := by
  rw [IsField.sub_eq_add_neg, add_neg_cancel]

theorem sub_eq_zero {a b : F} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [IsField.sub_eq_add_neg] at h
    have h1 : (a + -b) + b = 0 + b := congrArg (fun t => t + b) h
    rw [IsField.add_assoc, IsField.neg_add_cancel, IsField.add_zero, IsField.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact sub_self a

theorem add_neg_eq_zero_iff_eq_neg {a b : F} : a + b = 0 ↔ a = -b := by
  constructor
  · intro h
    have h1 : (a + b) + (-b) = 0 + (-b) := congrArg (fun t => t + (-b)) h
    rw [IsField.add_assoc, add_neg_cancel, IsField.add_zero, IsField.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact IsField.neg_add_cancel b

theorem neg_eq_self_of_char_two {K : Type u} [IsCharTwoField K] (a : K) : -a = a := by
  apply add_right_cancel (c := a)
  rw [IsField.neg_add_cancel, IsCharTwoField.char_two]

theorem add_eq_zero_iff_eq_of_char_two {K : Type u} [IsCharTwoField K] {a b : K} :
    a + b = 0 ↔ a = b := by
  rw [add_neg_eq_zero_iff_eq_neg, neg_eq_self_of_char_two]

end FieldLemmas

/-! ## 1. Concrete Non-Vacuity Witness: `GF2` (`Bool`) Satisfies `IsCharTwoField` -/

instance instIsCharTwoFieldBool : IsCharTwoField Bool where
  zero := false
  one := true
  add := xor
  neg := id
  sub := xor
  mul := and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := rfl
  char_two := by decide

/-! ## 2. Lemma P5C-3: Total Abort-Free Nyberg S-Box Gadget -/

/-- **Lemma P5C-3 (General Field Form over ANY Field `F` of Arbitrary Characteristic):**
    The degree-2 algebraic constraints `X * Y + z - 1 = 0 ∧ X * z = 0 ∧ Y * z = 0`
    uniquely characterize totalized field inversion (`Y = 0, z = 1` when `X = 0`, and
    `Y = X⁻¹, z = 0` when `X ≠ 0`), without requiring a separate Booleanity check on `z`. -/
theorem nyberg_sbox_gadget_any_field {F : Type u} [IsField F] (X Y z : F) :
    (X * Y + z - 1 = 0 ∧ X * z = 0 ∧ Y * z = 0) ↔
      ((X = 0 ∧ Y = 0 ∧ z = 1) ∨ (X ≠ 0 ∧ Y = X⁻¹ ∧ z = 0)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hX : X = 0
    · apply Or.inl
      subst hX
      rw [zero_mul, IsField.zero_add] at h1
      have hz : z = 1 := sub_eq_zero.mp h1
      subst hz
      rw [IsField.mul_one] at h3
      exact ⟨rfl, h3, rfl⟩
    · apply Or.inr
      have hz : z = 0 := by
        cases mul_eq_zero h2 with
        | inl hX0 => exact absurd hX0 hX
        | inr hz0 => exact hz0
      subst hz
      rw [IsField.add_zero] at h1
      have hXY : X * Y = 1 := sub_eq_zero.mp h1
      exact ⟨hX, eq_inv_of_mul_eq_one hX hXY, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hX, rfl, rfl⟩)
    · refine ⟨?_, zero_mul 1, zero_mul 1⟩
      rw [zero_mul, IsField.zero_add, sub_self]
    · refine ⟨?_, mul_zero X, mul_zero X⁻¹⟩
      rw [IsField.mul_inv_cancel X hX, IsField.add_zero, sub_self]

/-- **Lemma P5C-3 (Characteristic-2 Form — Exact `Rain-128` / `RainJive-256` QuickSilver Gadget):**
    Over any field `F` of characteristic 2 (`x ⊕ y = x + y`, so `+ 1` and `- 1` coincide),
    `X * Y + z + 1 = 0 ∧ X * z = 0 ∧ Y * z = 0 ↔ (X = 0 ∧ Y = 0 ∧ z = 1) ∨ (X ≠ 0 ∧ Y = X⁻¹ ∧ z = 0)`. -/
theorem nyberg_sbox_gadget_char2 {F : Type u} [IsCharTwoField F] (X Y z : F) :
    (X * Y + z + 1 = 0 ∧ X * z = 0 ∧ Y * z = 0) ↔
      ((X = 0 ∧ Y = 0 ∧ z = 1) ∨ (X ≠ 0 ∧ Y = X⁻¹ ∧ z = 0)) := by
  have hsub : X * Y + z + 1 = X * Y + z - 1 := by
    rw [IsField.sub_eq_add_neg, neg_eq_self_of_char_two]
  rw [hsub]
  exact nyberg_sbox_gadget_any_field X Y z

/-- Over an arbitrary field `F` with literal `+ 1`, the gadget `X * Y + z + 1 = 0 ∧ X * z = 0 ∧ Y * z = 0`
    characterizes `(X = 0 ∧ Y = 0 ∧ z = -1) ∨ (X ≠ 0 ∧ Y = -(X⁻¹) ∧ z = 0)`. -/
theorem nyberg_sbox_gadget_plus_one_any_field {F : Type u} [IsField F] (X Y z : F) :
    (X * Y + z + 1 = 0 ∧ X * z = 0 ∧ Y * z = 0) ↔
      ((X = 0 ∧ Y = 0 ∧ z = -(1 : F)) ∨ (X ≠ 0 ∧ Y = -(X⁻¹) ∧ z = 0)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hX : X = 0
    · apply Or.inl
      subst hX
      rw [zero_mul, IsField.zero_add] at h1
      have hz : z = -(1 : F) := add_neg_eq_zero_iff_eq_neg.mp h1
      subst hz
      cases mul_eq_zero h3 with
      | inl hY0 => exact ⟨rfl, hY0, rfl⟩
      | inr hn1 =>
          have h01 : (1 : F) = 0 := by
            have hadd : -(1 : F) + 1 = 0 + 1 := congrArg (fun t => t + 1) hn1
            rw [IsField.neg_add_cancel, IsField.zero_add] at hadd
            exact hadd.symm
          exact absurd h01.symm IsField.zero_ne_one
    · apply Or.inr
      have hz : z = 0 := by
        cases mul_eq_zero h2 with
        | inl hX0 => exact absurd hX0 hX
        | inr hz0 => exact hz0
      subst hz
      rw [IsField.add_zero] at h1
      -- `X * Y + 1 = 0`, so `X * (-Y) = 1`? Better: multiply `X * Y + 1 = 0` by `X⁻¹`:
      have hm : X⁻¹ * (X * Y + 1) = X⁻¹ * 0 := congrArg (fun t => X⁻¹ * t) h1
      rw [IsField.left_distrib, ← IsField.mul_assoc, inv_mul_cancel hX,
          IsField.one_mul, IsField.mul_one, mul_zero] at hm
      exact ⟨hX, add_neg_eq_zero_iff_eq_neg.mp hm, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hX, rfl, rfl⟩)
    · refine ⟨?_, zero_mul (-(1 : F)), zero_mul (-(1 : F))⟩
      rw [zero_mul, IsField.zero_add, IsField.neg_add_cancel]
    · refine ⟨?_, mul_zero X, mul_zero (-(X⁻¹))⟩
      rw [IsField.add_zero]
      have hd : X * (-(X⁻¹)) + X * X⁻¹ = 0 := by
        rw [← IsField.left_distrib, IsField.neg_add_cancel, mul_zero]
      rw [IsField.mul_inv_cancel X hX] at hd
      exact hd

/-- Total abort-free witness existence and uniqueness for every `X ∈ F` (`char(F) = 2`). -/
theorem nyberg_sbox_unique_witness_char2 {F : Type u} [IsCharTwoField F] (X : F) :
    ∃ yz : F × F,
      (X * yz.1 + yz.2 + 1 = 0 ∧ X * yz.2 = 0 ∧ yz.1 * yz.2 = 0) ∧
      ∀ yz' : F × F,
        (X * yz'.1 + yz'.2 + 1 = 0 ∧ X * yz'.2 = 0 ∧ yz'.1 * yz'.2 = 0) → yz' = yz := by
  by_cases hX : X = 0
  · refine ⟨(0, 1), ?_, ?_⟩
    · exact (nyberg_sbox_gadget_char2 X 0 1).mpr (Or.inl ⟨hX, rfl, rfl⟩)
    · rintro ⟨Y', z'⟩ h'
      rcases (nyberg_sbox_gadget_char2 X Y' z').mp h' with ⟨_, rfl, rfl⟩ | ⟨hX', _, _⟩
      · rfl
      · exact absurd hX hX'
  · refine ⟨(X⁻¹, 0), ?_, ?_⟩
    · exact (nyberg_sbox_gadget_char2 X X⁻¹ 0).mpr (Or.inr ⟨hX, rfl, rfl⟩)
    · rintro ⟨Y', z'⟩ h'
      rcases (nyberg_sbox_gadget_char2 X Y' z').mp h' with ⟨hX0, _, _⟩ | ⟨_, rfl, rfl⟩
      · exact absurd hX0 hX
      · rfl

/-! ## 3. `H3.4` Tensor One-Hot Orthogonality Soundness (`InkPool-LRS-Tensor-128`) -/

/-- Exact finite sum `∑_{a : Fin n} e a` over any type with `Zero` and `Add`. -/
def finSum {F : Type u} [Zero F] [Add F] : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | _ + 1, e => e ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun j => e j.succ)

theorem finSum_eq_zero_of_forall_zero {F : Type u} [IsField F] :
    ∀ {n : Nat} (e : Fin n → F), (∀ a : Fin n, e a = 0) → finSum e = 0
  | 0, _, _ => rfl
  | _ + 1, e, h => by
      simp only [finSum]
      rw [h ⟨0, Nat.zero_lt_succ _⟩, finSum_eq_zero_of_forall_zero (fun j => e j.succ) (fun j => h j.succ),
          IsField.zero_add]

theorem exists_nonzero_of_finSum_eq_one {F : Type u} [IsField F] {n : Nat}
    (e : Fin n → F) (hsum : finSum e = 1) : ∃ i : Fin n, e i ≠ 0 := by
  induction n with
  | zero =>
      simp only [finSum] at hsum
      exact absurd hsum IsField.zero_ne_one
  | succ m ih =>
      simp only [finSum] at hsum
      by_cases h0 : e ⟨0, Nat.zero_lt_succ m⟩ = 0
      · rw [h0, IsField.zero_add] at hsum
        rcases ih (fun j => e j.succ) hsum with ⟨j, hj⟩
        exact ⟨j.succ, hj⟩
      · exact ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩

theorem pairwise_mul_zero_symm {F : Type u} [IsField F] {n : Nat} {e : Fin n → F}
    (horth : ∀ a b : Fin n, a < b → e a * e b = 0)
    {i j : Fin n} (hij : j ≠ i) : e i * e j = 0 := by
  have hne : i.val ≠ j.val := fun hv => hij (Fin.eq_of_val_eq hv.symm)
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt => exact horth i j hlt
  | inr hgt =>
      rw [IsField.mul_comm]
      exact horth j i hgt

theorem idempotent_eq_zero_or_one {F : Type u} [IsField F] {x : F} (hx : x * x = x) :
    x = 0 ∨ x = 1 := by
  have hprod : x * (x - 1) = 0 := by
    rw [IsField.sub_eq_add_neg, IsField.left_distrib, hx]
    have hm1 : x * (-(1 : F)) = -x := by
      have hd : x * ((1 : F) + -(1 : F)) = x * 1 + x * (-(1 : F)) :=
        IsField.left_distrib x 1 (-(1 : F))
      rw [add_neg_cancel, mul_zero, IsField.mul_one] at hd
      apply add_left_cancel (a := x)
      rw [← hd, add_neg_cancel]
    rw [hm1, add_neg_cancel]
  cases mul_eq_zero hprod with
  | inl h0 => exact Or.inl h0
  | inr hsub => exact Or.inr (sub_eq_zero.mp hsub)

/-- Standard `ExistsUnique` (`∃! i, P i`) defined explicitly in pure Lean 4 core. -/
def ExistsUnique {α : Sort u} (p : α → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

/-- **Theorem (`H3.4` Tensor One-Hot Orthogonality Soundness — Characteristic 2 & General Field):**
    Over any field `F` (and in particular any field of characteristic 2 such as `𝔽_{2^128}` or `𝔽_{2^136}`),
    if `∑_a e_a = 1`, `∀ a < b, e_a * e_b = 0`, and `∀ a, e_a^2 = e_a`, then there exists a **unique**
    index `i` such that `e_i = 1` and `∀ j ≠ i, e_j = 0`. -/
theorem h34_onehot_orthogonality_any_field {F : Type u} [IsField F] {n : Nat} (e : Fin n → F)
    (hsum : finSum e = 1)
    (horth : ∀ a b : Fin n, a < b → e a * e b = 0)
    (hidemp : ∀ a : Fin n, e a * e a = e a) :
    ExistsUnique (fun i : Fin n => e i = 1 ∧ ∀ j : Fin n, j ≠ i → e j = 0) := by
  rcases exists_nonzero_of_finSum_eq_one e hsum with ⟨i, hi_nz⟩
  have hi_one : e i = 1 := by
    cases idempotent_eq_zero_or_one (hidemp i) with
    | inl h0 => exact absurd h0 hi_nz
    | inr h1 => exact h1
  have hj_zero : ∀ j : Fin n, j ≠ i → e j = 0 := by
    intro j hij
    have hprod : e i * e j = 0 := pairwise_mul_zero_symm horth hij
    rw [hi_one, IsField.one_mul] at hprod
    exact hprod
  refine ⟨i, ⟨hi_one, hj_zero⟩, ?_⟩
  rintro i' ⟨hi'_one, _⟩
  by_cases heq : i' = i
  · exact heq
  · have hz : e i' = 0 := hj_zero i' heq
    rw [hi'_one] at hz
    exact absurd hz.symm IsField.zero_ne_one

/-- **Main Theorem (`H3.4` Characteristic-2 Tensor One-Hot Orthogonality Soundness):**
    Specialized directly to `[IsCharTwoField F]` (`𝔽_{2^128}` / `𝔽_{2^136}`). -/
theorem h34_onehot_orthogonality_soundness_char2 {F : Type u} [IsCharTwoField F] {n : Nat}
    (e : Fin n → F)
    (hsum : finSum e = 1)
    (horth : ∀ a b : Fin n, a < b → e a * e b = 0)
    (hidemp : ∀ a : Fin n, e a * e a = e a) :
    ExistsUnique (fun i : Fin n => e i = 1 ∧ ∀ j : Fin n, j ≠ i → e j = 0) :=
  h34_onehot_orthogonality_any_field e hsum horth hidemp

/-- **Corollary (Complete Elimination of the Char-2 Odd-Weight 3-Sum Forgery Trap):**
    Under `finSum e = 1 ∧ (∀ a < b, e_a * e_b = 0) ∧ (∀ a, e_a^2 = e_a)` over any characteristic-2
    field `F`, NO three distinct indices `i₀, i₁, i₂` (nor even two distinct indices) can simultaneously
    be non-zero. -/
theorem char2_odd_weight3_forgery_impossible {F : Type u} [IsCharTwoField F] {n : Nat}
    (e : Fin n → F)
    (hsum : finSum e = 1)
    (horth : ∀ a b : Fin n, a < b → e a * e b = 0)
    (hidemp : ∀ a : Fin n, e a * e a = e a)
    (i₀ i₁ i₂ : Fin n) (h01 : i₀ ≠ i₁) (_h02 : i₀ ≠ i₂) (_h12 : i₁ ≠ i₂) :
    ¬ (e i₀ ≠ 0 ∧ e i₁ ≠ 0 ∧ e i₂ ≠ 0) := by
  rintro ⟨nz0, nz1, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e hsum horth hidemp with ⟨iStar, ⟨_, hrest⟩, _⟩
  by_cases h0 : i₀ = iStar
  · subst h0
    exact nz1 (hrest i₁ h01.symm)
  · exact nz0 (hrest i₀ h0)

/-- **Necessity Theorem (Why Pairwise Orthogonality `e_a * e_b = 0` Was Strictly Mandatory!):**
    Over EVERY characteristic-2 field `F`, for `n = 3`, the weight-3 vector `e = (1, 1, 1)` satisfies
    BOTH `finSum e = 1` (`1 + 1 + 1 = 1` in char 2!) AND Booleanity `∀ a, e_a^2 = e_a`, yet violates
    one-hotness (`e 0 = 1 ∧ e 1 = 1 ∧ e 2 = 1`). -/
theorem char2_without_orthogonality_weight3_trap {F : Type u} [IsCharTwoField F] :
    let e : Fin 3 → F := fun _ => 1
    finSum e = 1 ∧ (∀ a : Fin 3, e a * e a = e a) ∧ (e ⟨0, by decide⟩ = 1 ∧ e ⟨1, by decide⟩ = 1 ∧ e ⟨2, by decide⟩ = 1) := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · simp only [finSum]
    rw [IsField.add_zero, IsCharTwoField.char_two, IsField.add_zero]
  · intro a
    exact IsField.mul_one 1

/-- **Rank-4 Tensor Lifting (`InkPool-LRS-Tensor-128` at `R = 32^4 = 2^20 = 1,048,576`):**
    If four 32-way selector vectors `e₁, e₂, e₃, e₄ : Fin 32 → F` each satisfy the `H3.4`
    orthogonality-guarded one-hot constraints, then there exists a unique 4-tuple
    `(π₁, π₂, π₃, π₄) ∈ (Fin 32)^4` where the degree-4 monomial `e₁ j₁ * e₂ j₂ * e₃ j₃ * e₄ j₄`
    evaluates to `1` at `(π₁, π₂, π₃, π₄)` and `0` at all other `1,048,575` ring positions! -/
theorem h34_rank4_tensor_selector_unique {F : Type u} [IsCharTwoField F]
    (e₁ e₂ e₃ e₄ : Fin 32 → F)
    (h1 : finSum e₁ = 1 ∧ (∀ a b, a < b → e₁ a * e₁ b = 0) ∧ (∀ a, e₁ a * e₁ a = e₁ a))
    (h2 : finSum e₂ = 1 ∧ (∀ a b, a < b → e₂ a * e₂ b = 0) ∧ (∀ a, e₂ a * e₂ a = e₂ a))
    (h3 : finSum e₃ = 1 ∧ (∀ a b, a < b → e₃ a * e₃ b = 0) ∧ (∀ a, e₃ a * e₃ a = e₃ a))
    (h4 : finSum e₄ = 1 ∧ (∀ a b, a < b → e₄ a * e₄ b = 0) ∧ (∀ a, e₄ a * e₄ a = e₄ a)) :
    ∃ π : Fin 32 × Fin 32 × Fin 32 × Fin 32,
      (e₁ π.1 * e₂ π.2.1 * e₃ π.2.2.1 * e₄ π.2.2.2 = 1) ∧
      (∀ j : Fin 32 × Fin 32 × Fin 32 × Fin 32, j ≠ π →
        e₁ j.1 * e₂ j.2.1 * e₃ j.2.2.1 * e₄ j.2.2.2 = 0) := by
  rcases h34_onehot_orthogonality_soundness_char2 e₁ h1.1 h1.2.1 h1.2.2 with ⟨p1, ⟨hp1, hq1⟩, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e₂ h2.1 h2.2.1 h2.2.2 with ⟨p2, ⟨hp2, hq2⟩, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e₃ h3.1 h3.2.1 h3.2.2 with ⟨p3, ⟨hp3, hq3⟩, _⟩
  rcases h34_onehot_orthogonality_soundness_char2 e₄ h4.1 h4.2.1 h4.2.2 with ⟨p4, ⟨hp4, hq4⟩, _⟩
  refine ⟨(p1, p2, p3, p4), ?_, ?_⟩
  · rw [hp1, hp2, hp3, hp4, IsField.mul_one, IsField.mul_one, IsField.mul_one]
  · rintro ⟨j1, j2, j3, j4⟩ hj
    by_cases c1 : j1 = p1
    · by_cases c2 : j2 = p2
      · by_cases c3 : j3 = p3
        · have c4 : j4 ≠ p4 := by
            intro c4
            apply hj
            subst c1; subst c2; subst c3; subst c4
            rfl
          rw [hq4 j4 c4, mul_zero]
        · rw [hq3 j3 c3, mul_zero, zero_mul]
      · rw [hq2 j2 c2, mul_zero, zero_mul, zero_mul]
    · rw [hq1 j1 c1, zero_mul, zero_mul, zero_mul]

end InkPoolProofs.NybergAndTensor
