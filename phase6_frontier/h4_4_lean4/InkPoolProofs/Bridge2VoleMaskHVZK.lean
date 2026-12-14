/-
  InkPool / Aliquot Phase 6 — Track H4.4 Implementation Bridge 2
  Module: InkPoolProofs.Bridge2VoleMaskHVZK

  Machine-checked proof of `Lemma P5C-4`:
  1. Even-Order `B₃` Signer Deanonymization Obstruction in Characteristic 2 (proving why
     unmasked `A₃ = B₃` cancels `4 · Δ · PK_π = 0` and collapses to a Verifier-computable
     4-fiber sum revealing the signer index `π`).
  2. Single-Lane 3-VOLE-Mask Degree-4 QuickSilver Verifier Completeness and Exact
     Upper-Triangular Affine Bijection:
       - Both in the universal `(U*₁, U*₂, U*₃) ↦ (A₁, A₂, A₃)` parameterization (valid for ALL `Δ : F`),
       - And in the `(V*₁, V*₂, V*₃) ↦ (A₁, A₂, A₃)` parameterization under `Q*_r = V*_r ⊕ U*_r Δ` (for ALL `Δ ≠ 0`),
       - Plus the explicit HVZK witness-hiding transcript bijection between ANY two witness tuples
         `(B₀..B₃)` and `(B'₀..B'₃)`.
  3. Phase 6.1 2-Lane `GF(2^256)` (`F × F`) 6-Mask Extension (`APP-P6-H34-STAGE1-CHI128` closure):
     exact 2-lane verifier completeness, 6-mask upper-triangular affine bijection (`U` and `V`),
     2-lane witness hiding, and exact Stage-1 union bound arithmetic (`251.19 b` / `249.96 b ≥ 128 b`
     vs. single-lane `125 b < 128 b`).

  Directly matches:
  - `phase5_horizon/analysis/axis5c_privacy_design.py:1557-1619`
  - `phase5_horizon/prototype/inkpool_v5_rs/src/axis5c_privacy.rs:2245-2307`
-/

import InkPoolProofs.NybergAndTensor
import InkPoolProofs.Bridge1PrefixGuard

namespace InkPoolProofs.Bridge2VoleMaskHVZK

open InkPoolProofs.NybergAndTensor
open InkPoolProofs.Bridge1PrefixGuard

/-- Self-contained bijectivity predicate (`injective ∧ surjective`). -/
def IsBijective {α : Type u} {β : Type v} (f : α → β) : Prop :=
  (∀ x₁ x₂ : α, f x₁ = f x₂ → x₁ = x₂) ∧ (∀ y : β, ∃ x : α, f x = y)

theorem isBijective_of_two_sided_inv {α : Type u} {β : Type v}
    (f : α → β) (g : β → α)
    (hleft : ∀ x : α, g (f x) = x)
    (hright : ∀ y : β, f (g y) = y) :
    IsBijective f := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    have hg := congrArg g h
    rw [hleft, hleft] at hg
    exact hg
  · intro y
    exact ⟨g y, hright y⟩

theorem isBijective_comp {α : Type u} {β : Type v} {γ : Type w}
    {f : α → β} {g : β → γ} (hf : IsBijective f) (hg : IsBijective g) :
    IsBijective (fun x => g (f x)) := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    exact hf.1 x₁ x₂ (hg.1 (f x₁) (f x₂) h)
  · intro z
    rcases hg.2 z with ⟨y, hy⟩
    rcases hf.2 y with ⟨x, hx⟩
    exact ⟨x, by dsimp only; rw [hx, hy]⟩

/-! ### Characteristic-2 Algebraic Helpers -/

section CharTwoHelpers

variable {F : Type u} [IsCharTwoField F]

private theorem add_cancel_left_self (a b : F) : a + (a + b) = b := by
  rw [← IsField.add_assoc, IsCharTwoField.char_two, IsField.zero_add]

private theorem add_cancel_right_self (a b : F) : (a + b) + b = a := by
  rw [IsField.add_assoc, IsCharTwoField.char_two, IsField.add_zero]

private theorem add_cancel_mid (a b : F) : (a + b) + a = b := by
  rw [IsField.add_comm a b, add_cancel_right_self]

private theorem add_swap_ac (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [IsField.add_assoc a b (c + d), ← IsField.add_assoc b c d,
      IsField.add_comm b c, IsField.add_assoc c b d, ← IsField.add_assoc a c (b + d)]

private theorem char2_eq_add_iff {a b c : F} : a = b + c ↔ b = a + c := by
  constructor <;> intro h
  · rw [h, add_cancel_right_self]
  · rw [h, add_cancel_right_self]

private theorem finSum_add {n : Nat} :
    ∀ (f g : Fin n → F), finSum (fun a => f a + g a) = finSum f + finSum g := by
  induction n with
  | zero =>
      intro f g
      simp only [finSum]
      exact (IsField.add_zero 0).symm
  | succ m ih =>
      intro f g
      simp only [finSum]
      rw [ih (fun j => f j.succ) (fun j => g j.succ)]
      exact add_swap_ac _ _ _ _

end CharTwoHelpers

/-! ### 1. Even-Order `B₃` Signer Deanonymization Obstruction (`Lemma P5C-4` Part 1) -/

/-- Exact degree-3 (`X³`) fiber sum of a 4D tensor contraction around signer tuple `(p₀, p₁, p₂, p₃)`
    evaluated on tag/VOLE vectors `(T₀, T₁, T₂, T₃) : (Fin 32 → F)^4`. -/
def tensorFiberSumB3 {F : Type u} [Zero F] [Add F] [Mul F]
    (PK : Fin 32 → Fin 32 → Fin 32 → Fin 32 → F)
    (T₀ T₁ T₂ T₃ : Fin 32 → F)
    (p₀ p₁ p₂ p₃ : Fin 32) : F :=
  finSum (fun a => T₀ a * PK a p₁ p₂ p₃) +
  finSum (fun a => T₁ a * PK p₀ a p₂ p₃) +
  finSum (fun a => T₂ a * PK p₀ p₁ a p₃) +
  finSum (fun a => T₃ a * PK p₀ p₁ p₂ a)

/-- **Theorem (`Lemma P5C-4` Part 1 — Even-Order `B₃` Deanonymization Obstruction):**
    In characteristic 2, for ANY 4D ring tensor `PK`, ANY verifier VOLE tags `(Q₀, Q₁, Q₂, Q₃)`,
    ANY global challenge `Δ`, and ANY signer position `π = (p₀, p₁, p₂, p₃)`, substituting the
    VOLE MAC relation `V_d a = Q_d a + e_d a · Δ` (where `e_d` is one-hot at `p_d`) cancels all
    four `Δ · PK π` diagonal terms identically (`4 · Δ · PK π = 0` in char 2!).
    Consequently, unmasked `B₃` equals the Verifier-only fiber sum `tensorFiberSumB3 PK Q₀ Q₁ Q₂ Q₃ p₀ p₁ p₂ p₃`,
    independent of `Δ`, leaking `π` deterministically and proving why `U*₃` masking is mandatory. -/
theorem even_order_b3_deanonymization_leak {F : Type u} [IsCharTwoField F]
    (PK : Fin 32 → Fin 32 → Fin 32 → Fin 32 → F)
    (Q₀ Q₁ Q₂ Q₃ : Fin 32 → F) (Δ : F)
    (p₀ p₁ p₂ p₃ : Fin 32) :
    let V₀ : Fin 32 → F := fun a => Q₀ a + oneHotVec p₀ a * Δ
    let V₁ : Fin 32 → F := fun a => Q₁ a + oneHotVec p₁ a * Δ
    let V₂ : Fin 32 → F := fun a => Q₂ a + oneHotVec p₂ a * Δ
    let V₃ : Fin 32 → F := fun a => Q₃ a + oneHotVec p₃ a * Δ;
    tensorFiberSumB3 PK V₀ V₁ V₂ V₃ p₀ p₁ p₂ p₃ =
      tensorFiberSumB3 PK Q₀ Q₁ Q₂ Q₃ p₀ p₁ p₂ p₃ := by
  have hdim : ∀ (Q : Fin 32 → F) (p : Fin 32) (W : Fin 32 → F),
      finSum (fun a => (Q a + oneHotVec p a * Δ) * W a) =
        finSum (fun a => Q a * W a) + Δ * W p := by
    intro Q p W
    have hpt : (fun a => (Q a + oneHotVec p a * Δ) * W a) =
        (fun a => Q a * W a + (oneHotVec p a * Δ) * W a) := by
      funext a
      exact IsField.right_distrib (Q a) (oneHotVec p a * Δ) (W a)
    rw [hpt, finSum_add]
    congr 1
    rw [finSum_eq_single (fun a => (oneHotVec p a * Δ) * W a) p]
    · simp only [oneHotVec, ↓reduceIte, IsField.one_mul]
    · intro j hj
      simp only [oneHotVec, hj, ↓reduceIte, zero_mul]
  dsimp only [tensorFiberSumB3]
  rw [hdim Q₀ p₀ (fun a => PK a p₁ p₂ p₃),
      hdim Q₁ p₁ (fun a => PK p₀ a p₂ p₃),
      hdim Q₂ p₂ (fun a => PK p₀ p₁ a p₃),
      hdim Q₃ p₃ (fun a => PK p₀ p₁ p₂ a)]
  let s0 := finSum (fun a => Q₀ a * PK a p₁ p₂ p₃)
  let s1 := finSum (fun a => Q₁ a * PK p₀ a p₂ p₃)
  let s2 := finSum (fun a => Q₂ a * PK p₀ p₁ a p₃)
  let s3 := finSum (fun a => Q₃ a * PK p₀ p₁ p₂ a)
  let d := Δ * PK p₀ p₁ p₂ p₃
  change ((s0 + d) + (s1 + d)) + (s2 + d) + (s3 + d) = s0 + s1 + s2 + s3
  have h01 : (s0 + d) + (s1 + d) = s0 + s1 := by
    rw [add_swap_ac s0 d s1 d, IsCharTwoField.char_two d, IsField.add_zero]
  have h23 : (s2 + d) + (s3 + d) = s2 + s3 := by
    rw [add_swap_ac s2 d s3 d, IsCharTwoField.char_two d, IsField.add_zero]
  rw [h01, IsField.add_assoc (s0 + s1) (s2 + d) (s3 + d), h23, ← IsField.add_assoc]

/-- Exact `X³` coefficient of the 4D degree-4 QuickSilver tensor contraction polynomial
    `P(X) = ∑_{i₀,i₁,i₂,i₃ : Fin 32} (∏_{d=0}^3 (V_d i_d + e_d i_d · X)) · PK i₀ i₁ i₂ i₃`. -/
def tensorPolyCoeff3 {F : Type u} [Zero F] [Add F] [Mul F]
    (PK : Fin 32 → Fin 32 → Fin 32 → Fin 32 → F)
    (V₀ V₁ V₂ V₃ e₀ e₁ e₂ e₃ : Fin 32 → F) : F :=
  tensorContract4D V₀ e₁ e₂ e₃ PK +
  tensorContract4D e₀ V₁ e₂ e₃ PK +
  tensorContract4D e₀ e₁ V₂ e₃ PK +
  tensorContract4D e₀ e₁ e₂ V₃ PK

/-- **Theorem (Derivation of `tensorFiberSumB3` from the Full 4D QuickSilver `X³` Polynomial Coefficient):**
    For any 4D one-hot selector tuple `(e₀, e₁, e₂, e₃)` at `(p₀, p₁, p₂, p₃)` and VOLE tags
    `V_d a = Q_d a + e_d a · Δ`, the exact `X³` coefficient `tensorPolyCoeff3` of the 4D degree-4
    QuickSilver contraction collapses to the Verifier-only fiber sum `tensorFiberSumB3 PK Q₀ Q₁ Q₂ Q₃ p₀ p₁ p₂ p₃`! -/
theorem even_order_b3_poly_coeff3_leak {F : Type u} [IsCharTwoField F]
    (PK : Fin 32 → Fin 32 → Fin 32 → Fin 32 → F)
    (Q₀ Q₁ Q₂ Q₃ : Fin 32 → F) (Δ : F)
    (p₀ p₁ p₂ p₃ : Fin 32) :
    let e₀ := oneHotVec (F := F) p₀
    let e₁ := oneHotVec (F := F) p₁
    let e₂ := oneHotVec (F := F) p₂
    let e₃ := oneHotVec (F := F) p₃
    let V₀ : Fin 32 → F := fun a => Q₀ a + e₀ a * Δ
    let V₁ : Fin 32 → F := fun a => Q₁ a + e₁ a * Δ
    let V₂ : Fin 32 → F := fun a => Q₂ a + e₂ a * Δ
    let V₃ : Fin 32 → F := fun a => Q₃ a + e₃ a * Δ;
    tensorPolyCoeff3 PK V₀ V₁ V₂ V₃ e₀ e₁ e₂ e₃ =
      tensorFiberSumB3 PK Q₀ Q₁ Q₂ Q₃ p₀ p₁ p₂ p₃ := by
  have h0 : ∀ (T : Fin 32 → F),
      tensorContract4D T (oneHotVec p₁) (oneHotVec p₂) (oneHotVec p₃) PK =
        finSum (fun a => T a * PK a p₁ p₂ p₃) := by
    intro T
    unfold tensorContract4D
    rw [finSum_eq_single _ p₃]
    · rw [finSum_eq_single _ p₂]
      · rw [finSum_eq_single _ p₁]
        · congr 1; funext i₀
          simp only [oneHotVec, ↓reduceIte, IsField.mul_one]
        · intro i₁ hi₁
          apply finSum_eq_zero_of_forall_zero; intro i₀
          simp only [oneHotVec, hi₁, ↓reduceIte, mul_zero, zero_mul]
      · intro i₂ hi₂
        apply finSum_eq_zero_of_forall_zero; intro i₁
        apply finSum_eq_zero_of_forall_zero; intro i₀
        simp only [oneHotVec, hi₂, ↓reduceIte, mul_zero, zero_mul]
    · intro i₃ hi₃
      apply finSum_eq_zero_of_forall_zero; intro i₂
      apply finSum_eq_zero_of_forall_zero; intro i₁
      apply finSum_eq_zero_of_forall_zero; intro i₀
      simp only [oneHotVec, hi₃, ↓reduceIte, mul_zero, zero_mul]
  have h1 : ∀ (T : Fin 32 → F),
      tensorContract4D (oneHotVec p₀) T (oneHotVec p₂) (oneHotVec p₃) PK =
        finSum (fun a => T a * PK p₀ a p₂ p₃) := by
    intro T
    unfold tensorContract4D
    rw [finSum_eq_single _ p₃]
    · rw [finSum_eq_single _ p₂]
      · congr 1; funext i₁
        rw [finSum_eq_single _ p₀]
        · simp only [oneHotVec, ↓reduceIte, IsField.one_mul, IsField.mul_one]
        · intro i₀ hi₀
          simp only [oneHotVec, hi₀, ↓reduceIte, zero_mul]
      · intro i₂ hi₂
        apply finSum_eq_zero_of_forall_zero; intro i₁
        apply finSum_eq_zero_of_forall_zero; intro i₀
        simp only [oneHotVec, hi₂, ↓reduceIte, mul_zero, zero_mul]
    · intro i₃ hi₃
      apply finSum_eq_zero_of_forall_zero; intro i₂
      apply finSum_eq_zero_of_forall_zero; intro i₁
      apply finSum_eq_zero_of_forall_zero; intro i₀
      simp only [oneHotVec, hi₃, ↓reduceIte, mul_zero, zero_mul]
  have h2 : ∀ (T : Fin 32 → F),
      tensorContract4D (oneHotVec p₀) (oneHotVec p₁) T (oneHotVec p₃) PK =
        finSum (fun a => T a * PK p₀ p₁ a p₃) := by
    intro T
    unfold tensorContract4D
    rw [finSum_eq_single _ p₃]
    · congr 1; funext i₂
      rw [finSum_eq_single _ p₁]
      · rw [finSum_eq_single _ p₀]
        · simp only [oneHotVec, ↓reduceIte, IsField.one_mul, IsField.mul_one]
        · intro i₀ hi₀; simp only [oneHotVec, hi₀, ↓reduceIte, zero_mul]
      · intro i₁ hi₁
        apply finSum_eq_zero_of_forall_zero; intro i₀
        simp only [oneHotVec, hi₁, ↓reduceIte, mul_zero, zero_mul]
    · intro i₃ hi₃
      apply finSum_eq_zero_of_forall_zero; intro i₂
      apply finSum_eq_zero_of_forall_zero; intro i₁
      apply finSum_eq_zero_of_forall_zero; intro i₀
      simp only [oneHotVec, hi₃, ↓reduceIte, mul_zero, zero_mul]
  have h3 : ∀ (T : Fin 32 → F),
      tensorContract4D (oneHotVec p₀) (oneHotVec p₁) (oneHotVec p₂) T PK =
        finSum (fun a => T a * PK p₀ p₁ p₂ a) := by
    intro T
    unfold tensorContract4D
    congr 1; funext i₃
    rw [finSum_eq_single _ p₂]
    · rw [finSum_eq_single _ p₁]
      · rw [finSum_eq_single _ p₀]
        · simp only [oneHotVec, ↓reduceIte, IsField.one_mul, IsField.mul_one]
        · intro i₀ hi₀; simp only [oneHotVec, hi₀, ↓reduceIte, zero_mul]
      · intro i₁ hi₁
        apply finSum_eq_zero_of_forall_zero; intro i₀
        simp only [oneHotVec, hi₁, ↓reduceIte, mul_zero, zero_mul]
    · intro i₂ hi₂
      apply finSum_eq_zero_of_forall_zero; intro i₁
      apply finSum_eq_zero_of_forall_zero; intro i₀
      simp only [oneHotVec, hi₂, ↓reduceIte, mul_zero, zero_mul]
  dsimp only [tensorPolyCoeff3]
  rw [h0, h1, h2, h3]
  exact even_order_b3_deanonymization_leak PK Q₀ Q₁ Q₂ Q₃ Δ p₀ p₁ p₂ p₃

/-! ### 2. Single-Lane 3-VOLE-Mask Degree-4 QuickSilver (`Lemma P5C-4` Part 2) -/

/-- Prover's masked constant term `A₀ = B₀ + V*₁` (`axis5c_privacy.rs:2267`). -/
def deg4ProverA0 {F : Type u} [Add F] (B₀ V₁ : F) : F :=
  B₀ + V₁

/-- Prover's masked degree-1..3 triple `(A₁, A₂, A₃)` (`axis5c_privacy.rs:2268-2270`). -/
def deg4ProverA123 {F : Type u} [Add F] (B₁ B₂ B₃ U₁ U₂ U₃ V₂ V₃ : F) : F × F × F :=
  (B₁ + U₁ + V₂, B₂ + U₂ + V₃, B₃ + U₃)

/-- Verifier's recomputed `Â₀ = Q_poly + (Q*₁ + Q*₂ Δ + Q*₃ Δ²) + (A₁ Δ + A₂ Δ² + A₃ Δ³)`
    (`axis5c_privacy.rs:2290-2305`, `axis5c_privacy_design.py:1607-1618`). -/
def deg4VerifierA0Hat {F : Type u} [Add F] [Mul F]
    (Δ Qpoly Q₁ Q₂ Q₃ A₁ A₂ A₃ : F) : F :=
  let d2 := Δ * Δ
  let d3 := d2 * Δ
  let qMask := Q₁ + Q₂ * Δ + Q₃ * d2
  let aShift := A₁ * Δ + A₂ * d2 + A₃ * d3
  Qpoly + qMask + aShift

/-- **Theorem (Single-Lane 3-VOLE Degree-4 QuickSilver Exact Verifier Completeness):**
    Over ANY characteristic-2 field `F`, whenever `Q_poly = B₀ + B₁ Δ + B₂ Δ² + B₃ Δ³` and the
    three VOLE correlations `Q*_r = V*_r + U*_r Δ` (`r = 1, 2, 3`) hold, the Verifier's
    recomputed `Â₀` equals the Prover's `A₀ = B₀ + V*₁` identically! -/
theorem deg4_qs_single_lane_verifier_completeness {F : Type u} [IsCharTwoField F]
    (Δ B₀ B₁ B₂ B₃ U₁ U₂ U₃ V₁ V₂ V₃ : F) :
    let d2 := Δ * Δ
    let d3 := d2 * Δ
    let Qpoly := B₀ + B₁ * Δ + B₂ * d2 + B₃ * d3
    let Q₁ := V₁ + U₁ * Δ
    let Q₂ := V₂ + U₂ * Δ
    let Q₃ := V₃ + U₃ * Δ
    let A := deg4ProverA123 B₁ B₂ B₃ U₁ U₂ U₃ V₂ V₃;
    deg4VerifierA0Hat Δ Qpoly Q₁ Q₂ Q₃ A.1 A.2.1 A.2.2 = deg4ProverA0 B₀ V₁ := by
  dsimp only [deg4VerifierA0Hat, deg4ProverA123, deg4ProverA0]
  let d2 := Δ * Δ
  let d3 := d2 * Δ
  change B₀ + B₁ * Δ + B₂ * d2 + B₃ * d3 +
    (V₁ + U₁ * Δ + (V₂ + U₂ * Δ) * Δ + (V₃ + U₃ * Δ) * d2) +
    ((B₁ + U₁ + V₂) * Δ + (B₂ + U₂ + V₃) * d2 + (B₃ + U₃) * d3) = B₀ + V₁
  have hQ2 : (V₂ + U₂ * Δ) * Δ = V₂ * Δ + U₂ * d2 := by
    rw [IsField.right_distrib, IsField.mul_assoc]
  have hQ3 : (V₃ + U₃ * Δ) * d2 = V₃ * d2 + U₃ * d3 := by
    rw [IsField.right_distrib, IsField.mul_assoc, IsField.mul_comm Δ d2]
  have hA1 : (B₁ + U₁ + V₂) * Δ = B₁ * Δ + U₁ * Δ + V₂ * Δ := by
    rw [IsField.right_distrib, IsField.right_distrib]
  have hA2 : (B₂ + U₂ + V₃) * d2 = B₂ * d2 + U₂ * d2 + V₃ * d2 := by
    rw [IsField.right_distrib, IsField.right_distrib]
  have hA3 : (B₃ + U₃) * d3 = B₃ * d3 + U₃ * d3 :=
    IsField.right_distrib B₃ U₃ d3
  rw [hQ2, hQ3, hA1, hA2, hA3]
  have hpair1 : (B₁ * Δ + U₁ * Δ + V₂ * Δ) + (V₁ + U₁ * Δ + (V₂ * Δ + U₂ * d2)) =
      (B₁ * Δ + V₁) + U₂ * d2 := by
    have h1 : (B₁ * Δ + U₁ * Δ + V₂ * Δ) = B₁ * Δ + (U₁ * Δ + V₂ * Δ) := IsField.add_assoc _ _ _
    have h2 : (V₁ + U₁ * Δ + (V₂ * Δ + U₂ * d2)) = (V₁ + U₂ * d2) + (U₁ * Δ + V₂ * Δ) := by
      rw [IsField.add_assoc V₁ (U₁ * Δ) (V₂ * Δ + U₂ * d2),
          ← IsField.add_assoc (U₁ * Δ) (V₂ * Δ) (U₂ * d2),
          IsField.add_comm (U₁ * Δ + V₂ * Δ) (U₂ * d2),
          ← IsField.add_assoc V₁ (U₂ * d2) (U₁ * Δ + V₂ * Δ)]
    rw [h1, h2, add_swap_ac, IsCharTwoField.char_two (U₁ * Δ + V₂ * Δ), IsField.add_zero,
        IsField.add_assoc]
  have hpair2 : (B₂ * d2 + U₂ * d2 + V₃ * d2) + (V₃ * d2 + U₃ * d3) =
      (B₂ * d2 + U₂ * d2) + U₃ * d3 := by
    rw [IsField.add_assoc (B₂ * d2 + U₂ * d2) (V₃ * d2) (V₃ * d2 + U₃ * d3),
        ← IsField.add_assoc (V₃ * d2) (V₃ * d2) (U₃ * d3),
        IsCharTwoField.char_two (V₃ * d2), IsField.zero_add]
  have hsum_qa :
      (V₁ + U₁ * Δ + (V₂ * Δ + U₂ * d2) + (V₃ * d2 + U₃ * d3)) +
      (B₁ * Δ + U₁ * Δ + V₂ * Δ + (B₂ * d2 + U₂ * d2 + V₃ * d2) + (B₃ * d3 + U₃ * d3)) =
      V₁ + B₁ * Δ + B₂ * d2 + B₃ * d3 := by
    have hL1 :
        (V₁ + U₁ * Δ + (V₂ * Δ + U₂ * d2) + (V₃ * d2 + U₃ * d3)) +
        ((B₁ * Δ + U₁ * Δ + V₂ * Δ) + (B₂ * d2 + U₂ * d2 + V₃ * d2) + (B₃ * d3 + U₃ * d3)) =
        (((B₁ * Δ + U₁ * Δ + V₂ * Δ) + (V₁ + U₁ * Δ + (V₂ * Δ + U₂ * d2))) +
         ((B₂ * d2 + U₂ * d2 + V₃ * d2) + (V₃ * d2 + U₃ * d3))) + (B₃ * d3 + U₃ * d3) := by
      let X1 := V₁ + U₁ * Δ + (V₂ * Δ + U₂ * d2)
      let X2 := V₃ * d2 + U₃ * d3
      let Y1 := B₁ * Δ + U₁ * Δ + V₂ * Δ
      let Y2 := B₂ * d2 + U₂ * d2 + V₃ * d2
      let Y3 := B₃ * d3 + U₃ * d3
      change (X1 + X2) + ((Y1 + Y2) + Y3) = ((Y1 + X1) + (Y2 + X2)) + Y3
      rw [← IsField.add_assoc (X1 + X2) (Y1 + Y2) Y3,
          add_swap_ac X1 X2 Y1 Y2, IsField.add_comm X1 Y1, IsField.add_comm X2 Y2]
    rw [hL1, hpair1, hpair2]
    have hc1 : ((B₁ * Δ + V₁) + U₂ * d2) + ((B₂ * d2 + U₂ * d2) + U₃ * d3) =
        ((B₁ * Δ + V₁) + B₂ * d2) + U₃ * d3 := by
      rw [← IsField.add_assoc ((B₁ * Δ + V₁) + U₂ * d2) (B₂ * d2 + U₂ * d2) (U₃ * d3)]
      congr 1
      rw [add_swap_ac (B₁ * Δ + V₁) (U₂ * d2) (B₂ * d2) (U₂ * d2),
          IsCharTwoField.char_two (U₂ * d2), IsField.add_zero]
    rw [hc1, add_swap_ac ((B₁ * Δ + V₁) + B₂ * d2) (U₃ * d3) (B₃ * d3) (U₃ * d3),
        IsCharTwoField.char_two (U₃ * d3), IsField.add_zero, IsField.add_comm (B₁ * Δ) V₁]
  rw [IsField.add_assoc (B₀ + B₁ * Δ + B₂ * d2 + B₃ * d3), hsum_qa]
  let tail := B₁ * Δ + B₂ * d2 + B₃ * d3
  have hB : B₀ + B₁ * Δ + B₂ * d2 + B₃ * d3 = B₀ + tail := by
    dsimp only [tail]; rw [IsField.add_assoc, IsField.add_assoc, IsField.add_assoc]
  have hV : V₁ + B₁ * Δ + B₂ * d2 + B₃ * d3 = V₁ + tail := by
    dsimp only [tail]; rw [IsField.add_assoc, IsField.add_assoc, IsField.add_assoc]
  rw [hB, hV, add_swap_ac B₀ tail V₁ tail, IsCharTwoField.char_two tail, IsField.add_zero]

/-! ### 2A. Upper-Triangular Affine Bijection in `(U*₁, U*₂, U*₃)` (Valid for ALL `Δ : F`) -/

/-- Forward upper-triangular affine masking map `(U*₁, U*₂, U*₃) ↦ (A₁, A₂, A₃)` given fixed
    Verifier view `(Δ, Q*₂, Q*₃)` and Prover coefficients `(B₁, B₂, B₃)`, where `V*_r = Q*_r + U*_r Δ`:
    ```
    A₁ = B₁ + U*₁ + (Q*₂ + U*₂ Δ)
    A₂ = B₂ + U*₂ + (Q*₃ + U*₃ Δ)
    A₃ = B₃ + U*₃
    ```
    Matrix form: `[[1, Δ, 0], [0, 1, Δ], [0, 0, 1]] · U* + (B₁ + Q*₂, B₂ + Q*₃, B₃)` (`det = 1`). -/
def maskMapU {F : Type u} [Add F] [Mul F]
    (Δ Q₂ Q₃ B₁ B₂ B₃ : F) (u : F × F × F) : F × F × F :=
  let (U₁, U₂, U₃) := u
  deg4ProverA123 B₁ B₂ B₃ U₁ U₂ U₃ (Q₂ + U₂ * Δ) (Q₃ + U₃ * Δ)

/-- Explicit upper-triangular back-substitution inverse `(A₁, A₂, A₃) ↦ (U*₁, U*₂, U*₃)`. -/
def maskInvU {F : Type u} [Add F] [Mul F]
    (Δ Q₂ Q₃ B₁ B₂ B₃ : F) (a : F × F × F) : F × F × F :=
  let (A₁, A₂, A₃) := a
  let U₃ := A₃ + B₃
  let U₂ := A₂ + B₂ + (Q₃ + U₃ * Δ)
  let U₁ := A₁ + B₁ + (Q₂ + U₂ * Δ)
  (U₁, U₂, U₃)

theorem maskInvU_left_inv {F : Type u} [IsCharTwoField F]
    (Δ Q₂ Q₃ B₁ B₂ B₃ : F) (u : F × F × F) :
    maskInvU Δ Q₂ Q₃ B₁ B₂ B₃ (maskMapU Δ Q₂ Q₃ B₁ B₂ B₃ u) = u := by
  rcases u with ⟨U₁, U₂, U₃⟩
  dsimp only [maskInvU, maskMapU, deg4ProverA123]
  have h3 : (B₃ + U₃) + B₃ = U₃ := add_cancel_mid B₃ U₃
  rw [h3]
  have h2 : (B₂ + U₂ + (Q₃ + U₃ * Δ)) + B₂ + (Q₃ + U₃ * Δ) = U₂ := by
    rw [IsField.add_comm (B₂ + U₂ + (Q₃ + U₃ * Δ)) B₂,
        ← IsField.add_assoc B₂ (B₂ + U₂) (Q₃ + U₃ * Δ),
        add_cancel_left_self B₂ U₂, add_cancel_right_self]
  rw [h2]
  have h1 : (B₁ + U₁ + (Q₂ + U₂ * Δ)) + B₁ + (Q₂ + U₂ * Δ) = U₁ := by
    rw [IsField.add_comm (B₁ + U₁ + (Q₂ + U₂ * Δ)) B₁,
        ← IsField.add_assoc B₁ (B₁ + U₁) (Q₂ + U₂ * Δ),
        add_cancel_left_self B₁ U₁, add_cancel_right_self]
  rw [h1]

theorem maskInvU_right_inv {F : Type u} [IsCharTwoField F]
    (Δ Q₂ Q₃ B₁ B₂ B₃ : F) (a : F × F × F) :
    maskMapU Δ Q₂ Q₃ B₁ B₂ B₃ (maskInvU Δ Q₂ Q₃ B₁ B₂ B₃ a) = a := by
  rcases a with ⟨A₁, A₂, A₃⟩
  dsimp only [maskInvU, maskMapU, deg4ProverA123]
  let U₃ := A₃ + B₃
  let U₂ := A₂ + B₂ + (Q₃ + U₃ * Δ)
  let U₁ := A₁ + B₁ + (Q₂ + U₂ * Δ)
  change (B₁ + U₁ + (Q₂ + U₂ * Δ), B₂ + U₂ + (Q₃ + U₃ * Δ), B₃ + U₃) = (A₁, A₂, A₃)
  have h3 : B₃ + U₃ = A₃ := by
    dsimp only [U₃]; rw [IsField.add_comm, add_cancel_right_self]
  have h2 : B₂ + U₂ + (Q₃ + U₃ * Δ) = A₂ := by
    dsimp only [U₂]
    rw [← IsField.add_assoc B₂ (A₂ + B₂) (Q₃ + U₃ * Δ), add_cancel_right_self,
        IsField.add_comm B₂ (A₂ + B₂), add_cancel_right_self]
  have h1 : B₁ + U₁ + (Q₂ + U₂ * Δ) = A₁ := by
    dsimp only [U₁]
    rw [← IsField.add_assoc B₁ (A₁ + B₁) (Q₂ + U₂ * Δ), add_cancel_right_self,
        IsField.add_comm B₁ (A₁ + B₁), add_cancel_right_self]
  rw [h1, h2, h3]

/-- **Theorem (`Lemma P5C-4` — Exact Unit-Upper-Triangular Affine Bijection in `(U*₁, U*₂, U*₃)`):**
    For EVERY characteristic-2 field `F`, EVERY challenge `Δ : F` (including `Δ = 0`), EVERY
    fixed Verifier VOLE keys `(Q*₁, Q*₂, Q*₃)`, and EVERY Prover polynomial `(B₀, B₁, B₂, B₃)`,
    the masking map `(U*₁, U*₂, U*₃) ↦ (A₁, A₂, A₃)` is an **exact bijection** on `F³` with
    explicit back-substitution inverse `maskInvU`, and its induced `A₀ = B₀ + V*₁` matches
    `deg4VerifierA0Hat` identically. -/
theorem deg4_qs_3vole_bijection_U {F : Type u} [IsCharTwoField F]
    (Δ Q₁ Q₂ Q₃ B₀ B₁ B₂ B₃ : F) :
    IsBijective (maskMapU Δ Q₂ Q₃ B₁ B₂ B₃) ∧
    (∀ u : F × F × F,
      let a := maskMapU Δ Q₂ Q₃ B₁ B₂ B₃ u
      let V₁ := Q₁ + u.1 * Δ
      let Qpoly := B₀ + B₁ * Δ + B₂ * (Δ * Δ) + B₃ * (Δ * Δ * Δ);
      deg4VerifierA0Hat Δ Qpoly Q₁ Q₂ Q₃ a.1 a.2.1 a.2.2 = deg4ProverA0 B₀ V₁) := by
  refine ⟨isBijective_of_two_sided_inv _ (maskInvU Δ Q₂ Q₃ B₁ B₂ B₃)
            (maskInvU_left_inv Δ Q₂ Q₃ B₁ B₂ B₃) (maskInvU_right_inv Δ Q₂ Q₃ B₁ B₂ B₃), ?_⟩
  rintro ⟨U₁, U₂, U₃⟩
  dsimp only [maskMapU]
  have hcomp := deg4_qs_single_lane_verifier_completeness Δ B₀ B₁ B₂ B₃ U₁ U₂ U₃
    (Q₁ + U₁ * Δ) (Q₂ + U₂ * Δ) (Q₃ + U₃ * Δ)
  have hQ1 : (Q₁ + U₁ * Δ) + U₁ * Δ = Q₁ := add_cancel_right_self Q₁ (U₁ * Δ)
  have hQ2 : (Q₂ + U₂ * Δ) + U₂ * Δ = Q₂ := add_cancel_right_self Q₂ (U₂ * Δ)
  have hQ3 : (Q₃ + U₃ * Δ) + U₃ * Δ = Q₃ := add_cancel_right_self Q₃ (U₃ * Δ)
  dsimp only at hcomp
  rw [hQ1, hQ2, hQ3] at hcomp
  exact hcomp

/-! ### 2B. Upper-Triangular Affine Bijection in `(V*₁, V*₂, V*₃)` (for ALL `Δ ≠ 0`) -/

/-- Forward upper-triangular affine masking map `(V*₁, V*₂, V*₃) ↦ (A₁, A₂, A₃)` parameterized
    by `(V*₁, V*₂, V*₃)` under fixed VOLE keys `Q*_r = V*_r + U*_r Δ` (so `U*_r = (V*_r + Q*_r) Δ⁻¹`):
    ```
    A₁ = B₁ + (V*₁ + Q*₁) Δ⁻¹ + V*₂
    A₂ = B₂ + (V*₂ + Q*₂) Δ⁻¹ + V*₃
    A₃ = B₃ + (V*₃ + Q*₃) Δ⁻¹
    ``` -/
def maskMapV {F : Type u} [Add F] [Mul F] [Inv F]
    (Δ Q₁ Q₂ Q₃ B₁ B₂ B₃ : F) (v : F × F × F) : F × F × F :=
  let (V₁, V₂, V₃) := v
  deg4ProverA123 B₁ B₂ B₃ ((V₁ + Q₁) * Δ⁻¹) ((V₂ + Q₂) * Δ⁻¹) ((V₃ + Q₃) * Δ⁻¹) V₂ V₃

/-- Explicit upper-triangular back-substitution inverse `(A₁, A₂, A₃) ↦ (V*₁, V*₂, V*₃)`. -/
def maskInvV {F : Type u} [Add F] [Mul F]
    (Δ Q₁ Q₂ Q₃ B₁ B₂ B₃ : F) (a : F × F × F) : F × F × F :=
  let (A₁, A₂, A₃) := a
  let V₃ := (A₃ + B₃) * Δ + Q₃
  let V₂ := (A₂ + B₂ + V₃) * Δ + Q₂
  let V₁ := (A₁ + B₁ + V₂) * Δ + Q₁
  (V₁, V₂, V₃)

theorem maskInvV_left_inv {F : Type u} [IsCharTwoField F]
    {Δ : F} (hΔ : Δ ≠ 0) (Q₁ Q₂ Q₃ B₁ B₂ B₃ : F) (v : F × F × F) :
    maskInvV Δ Q₁ Q₂ Q₃ B₁ B₂ B₃ (maskMapV Δ Q₁ Q₂ Q₃ B₁ B₂ B₃ v) = v := by
  rcases v with ⟨V₁, V₂, V₃⟩
  dsimp only [maskInvV, maskMapV, deg4ProverA123]
  have hmul_inv : ∀ x : F, (x * Δ⁻¹) * Δ = x := fun x => by
    rw [IsField.mul_assoc, inv_mul_cancel hΔ, IsField.mul_one]
  have h3 : (B₃ + (V₃ + Q₃) * Δ⁻¹ + B₃) * Δ + Q₃ = V₃ := by
    rw [add_cancel_mid, hmul_inv, add_cancel_right_self]
  rw [h3]
  have h2 : (B₂ + (V₂ + Q₂) * Δ⁻¹ + V₃ + B₂ + V₃) * Δ + Q₂ = V₂ := by
    have hinner : B₂ + (V₂ + Q₂) * Δ⁻¹ + V₃ + B₂ + V₃ = (V₂ + Q₂) * Δ⁻¹ := by
      rw [IsField.add_comm (B₂ + (V₂ + Q₂) * Δ⁻¹ + V₃) B₂,
          ← IsField.add_assoc B₂ (B₂ + (V₂ + Q₂) * Δ⁻¹) V₃,
          add_cancel_left_self, add_cancel_right_self]
    rw [hinner, hmul_inv, add_cancel_right_self]
  rw [h2]
  have h1 : (B₁ + (V₁ + Q₁) * Δ⁻¹ + V₂ + B₁ + V₂) * Δ + Q₁ = V₁ := by
    have hinner : B₁ + (V₁ + Q₁) * Δ⁻¹ + V₂ + B₁ + V₂ = (V₁ + Q₁) * Δ⁻¹ := by
      rw [IsField.add_comm (B₁ + (V₁ + Q₁) * Δ⁻¹ + V₂) B₁,
          ← IsField.add_assoc B₁ (B₁ + (V₁ + Q₁) * Δ⁻¹) V₂,
          add_cancel_left_self, add_cancel_right_self]
    rw [hinner, hmul_inv, add_cancel_right_self]
  rw [h1]

theorem maskInvV_right_inv {F : Type u} [IsCharTwoField F]
    {Δ : F} (hΔ : Δ ≠ 0) (Q₁ Q₂ Q₃ B₁ B₂ B₃ : F) (a : F × F × F) :
    maskMapV Δ Q₁ Q₂ Q₃ B₁ B₂ B₃ (maskInvV Δ Q₁ Q₂ Q₃ B₁ B₂ B₃ a) = a := by
  rcases a with ⟨A₁, A₂, A₃⟩
  dsimp only [maskInvV, maskMapV, deg4ProverA123]
  have hmul_inv : ∀ x : F, (x * Δ) * Δ⁻¹ = x := fun x => by
    rw [IsField.mul_assoc, IsField.mul_inv_cancel Δ hΔ, IsField.mul_one]
  let V₃ := (A₃ + B₃) * Δ + Q₃
  let V₂ := (A₂ + B₂ + V₃) * Δ + Q₂
  let V₁ := (A₁ + B₁ + V₂) * Δ + Q₁
  change (B₁ + (V₁ + Q₁) * Δ⁻¹ + V₂, B₂ + (V₂ + Q₂) * Δ⁻¹ + V₃, B₃ + (V₃ + Q₃) * Δ⁻¹) = (A₁, A₂, A₃)
  have h3 : B₃ + (V₃ + Q₃) * Δ⁻¹ = A₃ := by
    dsimp only [V₃]
    rw [add_cancel_right_self, hmul_inv, IsField.add_comm B₃ (A₃ + B₃), add_cancel_right_self]
  have h2 : B₂ + (V₂ + Q₂) * Δ⁻¹ + V₃ = A₂ := by
    dsimp only [V₂]
    rw [add_cancel_right_self, hmul_inv, ← IsField.add_assoc B₂ (A₂ + B₂) V₃,
        add_cancel_right_self, IsField.add_comm B₂ (A₂ + B₂), add_cancel_right_self]
  have h1 : B₁ + (V₁ + Q₁) * Δ⁻¹ + V₂ = A₁ := by
    dsimp only [V₁]
    rw [add_cancel_right_self, hmul_inv, ← IsField.add_assoc B₁ (A₁ + B₁) V₂,
        add_cancel_right_self, IsField.add_comm B₁ (A₁ + B₁), add_cancel_right_self]
  rw [h1, h2, h3]

/-- **Theorem (`Lemma P5C-4` — Exact Upper-Triangular Affine Bijection in `(V*₁, V*₂, V*₃)`):**
    For EVERY characteristic-2 field `F`, EVERY non-zero challenge `Δ ≠ 0`, EVERY fixed
    Verifier VOLE keys `(Q*₁, Q*₂, Q*₃)`, and EVERY Prover polynomial `(B₀, B₁, B₂, B₃)`,
    the upper-triangular affine map `(V*₁, V*₂, V*₃) ↦ (A₁, A₂, A₃)` is an **exact bijection**
    on `F³` with explicit inverse `maskInvV`, preserves all three VOLE correlations
    `V*_r + U*_r Δ = Q*_r`, and satisfies `A₀ = deg4VerifierA0Hat` identically! -/
theorem deg4_qs_3vole_bijection_V {F : Type u} [IsCharTwoField F]
    {Δ : F} (hΔ : Δ ≠ 0) (Q₁ Q₂ Q₃ B₀ B₁ B₂ B₃ : F) :
    IsBijective (maskMapV Δ Q₁ Q₂ Q₃ B₁ B₂ B₃) ∧
    (∀ v : F × F × F,
      let a := maskMapV Δ Q₁ Q₂ Q₃ B₁ B₂ B₃ v
      let U₁ := (v.1 + Q₁) * Δ⁻¹
      let U₂ := (v.2.1 + Q₂) * Δ⁻¹
      let U₃ := (v.2.2 + Q₃) * Δ⁻¹
      let Qpoly := B₀ + B₁ * Δ + B₂ * (Δ * Δ) + B₃ * (Δ * Δ * Δ);
      (v.1 + U₁ * Δ = Q₁) ∧ (v.2.1 + U₂ * Δ = Q₂) ∧ (v.2.2 + U₃ * Δ = Q₃) ∧
      deg4VerifierA0Hat Δ Qpoly Q₁ Q₂ Q₃ a.1 a.2.1 a.2.2 = deg4ProverA0 B₀ v.1) := by
  refine ⟨isBijective_of_two_sided_inv _ (maskInvV Δ Q₁ Q₂ Q₃ B₁ B₂ B₃)
            (maskInvV_left_inv hΔ Q₁ Q₂ Q₃ B₁ B₂ B₃) (maskInvV_right_inv hΔ Q₁ Q₂ Q₃ B₁ B₂ B₃), ?_⟩
  rintro ⟨V₁, V₂, V₃⟩
  dsimp only [maskMapV]
  have hvole : ∀ V Q : F, V + ((V + Q) * Δ⁻¹) * Δ = Q := fun V Q => by
    rw [IsField.mul_assoc, inv_mul_cancel hΔ, IsField.mul_one, add_cancel_left_self]
  have h1 := hvole V₁ Q₁
  have h2 := hvole V₂ Q₂
  have h3 := hvole V₃ Q₃
  refine ⟨h1, h2, h3, ?_⟩
  have hcomp := deg4_qs_single_lane_verifier_completeness Δ B₀ B₁ B₂ B₃
    ((V₁ + Q₁) * Δ⁻¹) ((V₂ + Q₂) * Δ⁻¹) ((V₃ + Q₃) * Δ⁻¹) V₁ V₂ V₃
  dsimp only at hcomp
  rw [h1, h2, h3] at hcomp
  exact hcomp

/-! ### 2C. Perfect HVZK Witness-Hiding Transcript Bijection -/

/-- **Theorem (Perfect HVZK Uniform Hiding of `(B₀, B₁, B₂, B₃)`):**
    For ANY two prover witness polynomial tuples `(B₀, B₁, B₂, B₃)` and `(B'₀, B'₁, B'₂, B'₃)`
    compatible with the same Verifier polynomial evaluation `Q_poly`, there exists an **explicit
    bijection** `Φ : F³ → F³` on the 3-VOLE mask space `(U*₁, U*₂, U*₃)` such that for EVERY
    mask triple `u`, the FULL transcript `(A₀, A₁, A₂, A₃)` generated under `(B, u)` is
    **bit-for-bit identical** to the FULL transcript `(A'₀, A'₁, A'₂, A'₃)` generated under
    `(B', Φ(u))`! Hence uniform `(U*₁, U*₂, U*₃)` makes `(A₀, A₁, A₂, A₃)` perfectly
    independent of `(B₀, B₁, B₂, B₃)` (closing the even-order `B₃` deanonymization leak). -/
theorem deg4_qs_perfect_hvzk_witness_hiding {F : Type u} [IsCharTwoField F]
    (Δ Q₁ Q₂ Q₃ B₀ B₁ B₂ B₃ B'₀ B'₁ B'₂ B'₃ : F)
    (hQpoly :
      B₀ + B₁ * Δ + B₂ * (Δ * Δ) + B₃ * (Δ * Δ * Δ) =
      B'₀ + B'₁ * Δ + B'₂ * (Δ * Δ) + B'₃ * (Δ * Δ * Δ)) :
    ∃ Φ : (F × F × F) → (F × F × F),
      IsBijective Φ ∧
      ∀ u : F × F × F,
        let a := maskMapU Δ Q₂ Q₃ B₁ B₂ B₃ u
        let a' := maskMapU Δ Q₂ Q₃ B'₁ B'₂ B'₃ (Φ u)
        let A₀ := deg4ProverA0 B₀ (Q₁ + u.1 * Δ)
        let A'₀ := deg4ProverA0 B'₀ (Q₁ + (Φ u).1 * Δ);
        (A₀, a) = (A'₀, a') := by
  let Φ : (F × F × F) → (F × F × F) :=
    fun u => maskInvU Δ Q₂ Q₃ B'₁ B'₂ B'₃ (maskMapU Δ Q₂ Q₃ B₁ B₂ B₃ u)
  have hbij_fwd := (deg4_qs_3vole_bijection_U Δ Q₁ Q₂ Q₃ B₀ B₁ B₂ B₃).1
  have hbij_inv : IsBijective (maskInvU Δ Q₂ Q₃ B'₁ B'₂ B'₃) :=
    isBijective_of_two_sided_inv _ (maskMapU Δ Q₂ Q₃ B'₁ B'₂ B'₃)
      (maskInvU_right_inv Δ Q₂ Q₃ B'₁ B'₂ B'₃) (maskInvU_left_inv Δ Q₂ Q₃ B'₁ B'₂ B'₃)
  refine ⟨Φ, isBijective_comp hbij_fwd hbij_inv, ?_⟩
  intro u
  have ha : maskMapU Δ Q₂ Q₃ B'₁ B'₂ B'₃ (Φ u) = maskMapU Δ Q₂ Q₃ B₁ B₂ B₃ u :=
    maskInvU_right_inv Δ Q₂ Q₃ B'₁ B'₂ B'₃ _
  have hA0 := (deg4_qs_3vole_bijection_U Δ Q₁ Q₂ Q₃ B₀ B₁ B₂ B₃).2 u
  have hA0' := (deg4_qs_3vole_bijection_U Δ Q₁ Q₂ Q₃ B'₀ B'₁ B'₂ B'₃).2 (Φ u)
  dsimp only at hA0 hA0' ⊢
  rw [ha]
  congr 1
  rw [← hA0, ← hA0', ha, hQpoly]

/-! ### 3. Phase 6.1 2-Lane `GF(2^256)` (`F × F`) 6-Mask Extension (`APP-P6-H34-STAGE1-CHI128`) -/

/-- Exact 2-lane `GF(2^256)` (`F × F`) 6-mask Prover `(A₀⁽⁰⁾, A₀⁽¹⁾)`
    (`axis5c_privacy.rs:2267`, `axis5c_privacy_design.py:1584`). -/
def deg4TwoLaneProverA0 {F : Type u} [Add F] (B₀ : F × F) (V₁ : F × F) : F × F :=
  (deg4ProverA0 B₀.1 V₁.1, deg4ProverA0 B₀.2 V₁.2)

/-- Exact 2-lane `GF(2^256)` 6-mask upper-triangular map in `(U*₀..₅) : F³ × F³`
    (`axis5c_privacy.rs:2268-2270`, `axis5c_privacy_design.py:1585-1587`). -/
def twoLaneMaskMapU {F : Type u} [Add F] [Mul F]
    (Δ : F) (Q₂ Q₃ : F × F) (B₁₂₃ : (F × F × F) × (F × F × F))
    (u : (F × F × F) × (F × F × F)) : (F × F × F) × (F × F × F) :=
  (maskMapU Δ Q₂.1 Q₃.1 B₁₂₃.1.1 B₁₂₃.1.2.1 B₁₂₃.1.2.2 u.1,
   maskMapU Δ Q₂.2 Q₃.2 B₁₂₃.2.1 B₁₂₃.2.2.1 B₁₂₃.2.2.2 u.2)

/-- Explicit 2-lane 6-mask back-substitution inverse for `twoLaneMaskMapU`. -/
def twoLaneMaskInvU {F : Type u} [Add F] [Mul F]
    (Δ : F) (Q₂ Q₃ : F × F) (B₁₂₃ : (F × F × F) × (F × F × F))
    (a : (F × F × F) × (F × F × F)) : (F × F × F) × (F × F × F) :=
  (maskInvU Δ Q₂.1 Q₃.1 B₁₂₃.1.1 B₁₂₃.1.2.1 B₁₂₃.1.2.2 a.1,
   maskInvU Δ Q₂.2 Q₃.2 B₁₂₃.2.1 B₁₂₃.2.2.1 B₁₂₃.2.2.2 a.2)

/-- Exact 2-lane `GF(2^256)` 6-mask upper-triangular map in `(V*₀..₅) : F³ × F³` (`Δ ≠ 0`). -/
def twoLaneMaskMapV {F : Type u} [Add F] [Mul F] [Inv F]
    (Δ : F) (Q₁ Q₂ Q₃ : F × F) (B₁₂₃ : (F × F × F) × (F × F × F))
    (v : (F × F × F) × (F × F × F)) : (F × F × F) × (F × F × F) :=
  (maskMapV Δ Q₁.1 Q₂.1 Q₃.1 B₁₂₃.1.1 B₁₂₃.1.2.1 B₁₂₃.1.2.2 v.1,
   maskMapV Δ Q₁.2 Q₂.2 Q₃.2 B₁₂₃.2.1 B₁₂₃.2.2.1 B₁₂₃.2.2.2 v.2)

/-- Explicit 2-lane 6-mask back-substitution inverse for `twoLaneMaskMapV`. -/
def twoLaneMaskInvV {F : Type u} [Add F] [Mul F]
    (Δ : F) (Q₁ Q₂ Q₃ : F × F) (B₁₂₃ : (F × F × F) × (F × F × F))
    (a : (F × F × F) × (F × F × F)) : (F × F × F) × (F × F × F) :=
  (maskInvV Δ Q₁.1 Q₂.1 Q₃.1 B₁₂₃.1.1 B₁₂₃.1.2.1 B₁₂₃.1.2.2 a.1,
   maskInvV Δ Q₁.2 Q₂.2 Q₃.2 B₁₂₃.2.1 B₁₂₃.2.2.1 B₁₂₃.2.2.2 a.2)

/-- Exact 2-lane Verifier `Â₀ = (Â₀⁽⁰⁾, Â₀⁽¹⁾)` (`axis5c_privacy.rs:2280-2307`). -/
def deg4TwoLaneVerifierA0Hat {F : Type u} [Add F] [Mul F]
    (Δ : F) (Qpoly Q₁ Q₂ Q₃ : F × F) (A : (F × F × F) × (F × F × F)) : F × F :=
  (deg4VerifierA0Hat Δ Qpoly.1 Q₁.1 Q₂.1 Q₃.1 A.1.1 A.1.2.1 A.1.2.2,
   deg4VerifierA0Hat Δ Qpoly.2 Q₁.2 Q₂.2 Q₃.2 A.2.1 A.2.2.1 A.2.2.2)

/-- **Main Phase 6.1 2-Lane `GF(2^256)` 6-Mask HVZK Bijection & Completeness Theorem:**
    1. `twoLaneMaskMapU` (all 6 `U*`-masks across both lanes `λ ∈ {0, 1}`) is an exact bijection
       on `F⁶` for EVERY `Δ : F`, and satisfies 2-lane Verifier completeness (`a0_hat = a0` on both lanes).
    2. For EVERY `Δ ≠ 0`, `twoLaneMaskMapV` (all 6 `V*`-masks across both lanes `λ ∈ {0, 1}`)
       is an exact bijection on `F⁶`, preserving all 6 VOLE correlations and 2-lane completeness. -/
theorem deg4_qs_two_lane_6mask_hvzk_bijection {F : Type u} [IsCharTwoField F]
    (Δ : F) (Q₁ Q₂ Q₃ B₀ : F × F) (B₁₂₃ : (F × F × F) × (F × F × F)) :
    IsBijective (twoLaneMaskMapU Δ Q₂ Q₃ B₁₂₃) ∧
    (∀ u : (F × F × F) × (F × F × F),
      let A := twoLaneMaskMapU Δ Q₂ Q₃ B₁₂₃ u
      let Qpoly : F × F :=
        (B₀.1 + B₁₂₃.1.1 * Δ + B₁₂₃.1.2.1 * (Δ * Δ) + B₁₂₃.1.2.2 * (Δ * Δ * Δ),
         B₀.2 + B₁₂₃.2.1 * Δ + B₁₂₃.2.2.1 * (Δ * Δ) + B₁₂₃.2.2.2 * (Δ * Δ * Δ))
      let V₁ : F × F := (Q₁.1 + u.1.1 * Δ, Q₁.2 + u.2.1 * Δ);
      deg4TwoLaneVerifierA0Hat Δ Qpoly Q₁ Q₂ Q₃ A = deg4TwoLaneProverA0 B₀ V₁) ∧
    (Δ ≠ 0 →
      IsBijective (twoLaneMaskMapV Δ Q₁ Q₂ Q₃ B₁₂₃) ∧
      ∀ v : (F × F × F) × (F × F × F),
        let A := twoLaneMaskMapV Δ Q₁ Q₂ Q₃ B₁₂₃ v
        let Qpoly : F × F :=
          (B₀.1 + B₁₂₃.1.1 * Δ + B₁₂₃.1.2.1 * (Δ * Δ) + B₁₂₃.1.2.2 * (Δ * Δ * Δ),
           B₀.2 + B₁₂₃.2.1 * Δ + B₁₂₃.2.2.1 * (Δ * Δ) + B₁₂₃.2.2.2 * (Δ * Δ * Δ));
        deg4TwoLaneVerifierA0Hat Δ Qpoly Q₁ Q₂ Q₃ A = deg4TwoLaneProverA0 B₀ (v.1.1, v.2.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply isBijective_of_two_sided_inv _ (twoLaneMaskInvU Δ Q₂ Q₃ B₁₂₃)
    · rintro ⟨u0, u1⟩
      dsimp only [twoLaneMaskInvU, twoLaneMaskMapU]
      rw [maskInvU_left_inv, maskInvU_left_inv]
    · rintro ⟨a0, a1⟩
      dsimp only [twoLaneMaskInvU, twoLaneMaskMapU]
      rw [maskInvU_right_inv, maskInvU_right_inv]
  · rintro ⟨u0, u1⟩
    dsimp only [deg4TwoLaneVerifierA0Hat, deg4TwoLaneProverA0, twoLaneMaskMapU]
    have h0 := (deg4_qs_3vole_bijection_U Δ Q₁.1 Q₂.1 Q₃.1 B₀.1 B₁₂₃.1.1 B₁₂₃.1.2.1 B₁₂₃.1.2.2).2 u0
    have h1 := (deg4_qs_3vole_bijection_U Δ Q₁.2 Q₂.2 Q₃.2 B₀.2 B₁₂₃.2.1 B₁₂₃.2.2.1 B₁₂₃.2.2.2).2 u1
    dsimp only at h0 h1
    rw [h0, h1]
  · intro hΔ
    refine ⟨?_, ?_⟩
    · apply isBijective_of_two_sided_inv _ (twoLaneMaskInvV Δ Q₁ Q₂ Q₃ B₁₂₃)
      · rintro ⟨v0, v1⟩
        dsimp only [twoLaneMaskInvV, twoLaneMaskMapV]
        rw [maskInvV_left_inv hΔ, maskInvV_left_inv hΔ]
      · rintro ⟨a0, a1⟩
        dsimp only [twoLaneMaskInvV, twoLaneMaskMapV]
        rw [maskInvV_right_inv hΔ, maskInvV_right_inv hΔ]
    · rintro ⟨v0, v1⟩
      dsimp only [deg4TwoLaneVerifierA0Hat, deg4TwoLaneProverA0, twoLaneMaskMapV]
      have h0 := (deg4_qs_3vole_bijection_V hΔ Q₁.1 Q₂.1 Q₃.1 B₀.1 B₁₂₃.1.1 B₁₂₃.1.2.1 B₁₂₃.1.2.2).2 v0
      have h1 := (deg4_qs_3vole_bijection_V hΔ Q₁.2 Q₂.2 Q₃.2 B₀.2 B₁₂₃.2.1 B₁₂₃.2.2.1 B₁₂₃.2.2.2).2 v1
      dsimp only at h0 h1
      rw [h0.2.2.2, h1.2.2.2]

/-- **Theorem (Phase 6.1 2-Lane `GF(2^256)` 6-Mask Perfect HVZK Witness-Hiding Transcript Bijection):**
    For ANY two 2-lane prover witness tuples `(B₀, B₁₂₃)` and `(B'₀, B'₁₂₃)` compatible with the
    same 2-lane Verifier evaluation `(Q_poly⁽⁰⁾, Q_poly⁽¹⁾)`, there exists an explicit bijection
    `Φ : F⁶ → F⁶` on the 6-VOLE-mask space such that the FULL 2-lane transcript
    `((A₀⁽⁰⁾, A₀⁽¹⁾), (A₁..₃⁽⁰⁾, A₁..₃⁽¹⁾))` is bit-for-bit identical under `(B, u)` and `(B', Φ u)`! -/
theorem deg4_qs_two_lane_perfect_hvzk_witness_hiding {F : Type u} [IsCharTwoField F]
    (Δ : F) (Q₁ Q₂ Q₃ B₀ B'₀ : F × F)
    (B₁₂₃ B'₁₂₃ : (F × F × F) × (F × F × F))
    (hQ0 :
      B₀.1 + B₁₂₃.1.1 * Δ + B₁₂₃.1.2.1 * (Δ * Δ) + B₁₂₃.1.2.2 * (Δ * Δ * Δ) =
      B'₀.1 + B'₁₂₃.1.1 * Δ + B'₁₂₃.1.2.1 * (Δ * Δ) + B'₁₂₃.1.2.2 * (Δ * Δ * Δ))
    (hQ1 :
      B₀.2 + B₁₂₃.2.1 * Δ + B₁₂₃.2.2.1 * (Δ * Δ) + B₁₂₃.2.2.2 * (Δ * Δ * Δ) =
      B'₀.2 + B'₁₂₃.2.1 * Δ + B'₁₂₃.2.2.1 * (Δ * Δ) + B'₁₂₃.2.2.2 * (Δ * Δ * Δ)) :
    ∃ Φ : ((F × F × F) × (F × F × F)) → ((F × F × F) × (F × F × F)),
      IsBijective Φ ∧
      ∀ u : (F × F × F) × (F × F × F),
        let A := twoLaneMaskMapU Δ Q₂ Q₃ B₁₂₃ u
        let A' := twoLaneMaskMapU Δ Q₂ Q₃ B'₁₂₃ (Φ u)
        let A₀ := deg4TwoLaneProverA0 B₀ (Q₁.1 + u.1.1 * Δ, Q₁.2 + u.2.1 * Δ)
        let A'₀ := deg4TwoLaneProverA0 B'₀ (Q₁.1 + (Φ u).1.1 * Δ, Q₁.2 + (Φ u).2.1 * Δ);
        (A₀, A) = (A'₀, A') := by
  rcases deg4_qs_perfect_hvzk_witness_hiding Δ Q₁.1 Q₂.1 Q₃.1
      B₀.1 B₁₂₃.1.1 B₁₂₃.1.2.1 B₁₂₃.1.2.2 B'₀.1 B'₁₂₃.1.1 B'₁₂₃.1.2.1 B'₁₂₃.1.2.2 hQ0 with ⟨Φ₀, hbij0, heq0⟩
  rcases deg4_qs_perfect_hvzk_witness_hiding Δ Q₁.2 Q₂.2 Q₃.2
      B₀.2 B₁₂₃.2.1 B₁₂₃.2.2.1 B₁₂₃.2.2.2 B'₀.2 B'₁₂₃.2.1 B'₁₂₃.2.2.1 B'₁₂₃.2.2.2 hQ1 with ⟨Φ₁, hbij1, heq1⟩
  refine ⟨fun u => (Φ₀ u.1, Φ₁ u.2), ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨u0, u1⟩ ⟨v0, v1⟩ h
      have h0 : Φ₀ u0 = Φ₀ v0 := congrArg Prod.fst h
      have h1 : Φ₁ u1 = Φ₁ v1 := congrArg Prod.snd h
      rw [hbij0.1 u0 v0 h0, hbij1.1 u1 v1 h1]
    · rintro ⟨y0, y1⟩
      rcases hbij0.2 y0 with ⟨x0, hx0⟩
      rcases hbij1.2 y1 with ⟨x1, hx1⟩
      exact ⟨(x0, x1), by simp [hx0, hx1]⟩
  · rintro ⟨u0, u1⟩
    have h0 := heq0 u0
    have h1 := heq1 u1
    dsimp only [deg4TwoLaneProverA0, twoLaneMaskMapU] at h0 h1 ⊢
    have hA0_0 : deg4ProverA0 B₀.1 (Q₁.1 + u0.1 * Δ) = deg4ProverA0 B'₀.1 (Q₁.1 + (Φ₀ u0).1 * Δ) :=
      congrArg Prod.fst h0
    have hA0_1 : deg4ProverA0 B₀.2 (Q₁.2 + u1.1 * Δ) = deg4ProverA0 B'₀.2 (Q₁.2 + (Φ₁ u1).1 * Δ) :=
      congrArg Prod.fst h1
    have hA_0 : maskMapU Δ Q₂.1 Q₃.1 B₁₂₃.1.1 B₁₂₃.1.2.1 B₁₂₃.1.2.2 u0 =
        maskMapU Δ Q₂.1 Q₃.1 B'₁₂₃.1.1 B'₁₂₃.1.2.1 B'₁₂₃.1.2.2 (Φ₀ u0) := congrArg Prod.snd h0
    have hA_1 : maskMapU Δ Q₂.2 Q₃.2 B₁₂₃.2.1 B₁₂₃.2.2.1 B₁₂₃.2.2.2 u1 =
        maskMapU Δ Q₂.2 Q₃.2 B'₁₂₃.2.1 B'₁₂₃.2.2.1 B'₁₂₃.2.2.2 (Φ₁ u1) := congrArg Prod.snd h1
    rw [hA0_0, hA0_1, hA_0, hA_1]

/-- **Kernel-Certified Stage-1 Multi-Witness Union Bound Arithmetic (`APP-P6-H34-STAGE1-CHI128`):**
    1. Single-lane `GF(2^128)` batching at `τ = 8` yields `8 / 2^128 = 1 / 2^125 > 1 / 2^128` (`125 b < 128 b`).
    2. Phase 6.1 2-lane `GF(2^256)` batching + `256-bit H_chk` yields:
       - Compact (`τ = 7`): `(C(7, 2) + 7) = 28`, and `28 / 2^256 < 1 / 2^251 ≪ 1 / 2^128` (`251.19 b ≥ 128 b`);
       - Fast (`τ = 11`): `(C(11, 2) + 11) = 66`, and `66 / 2^256 < 1 / 2^249 ≪ 1 / 2^128` (`249.96 b ≥ 128 b`). -/
theorem h34_stage1_two_lane_union_bound_verified :
    (8 * 2 ^ 125 = 2 ^ 128) ∧
    (7 * 6 / 2 + 7 = 28) ∧ (28 * 2 ^ 251 < 2 ^ 256) ∧ (28 * 2 ^ 128 < 2 ^ 256) ∧
    (11 * 10 / 2 + 11 = 66) ∧ (66 * 2 ^ 249 < 2 ^ 256) ∧ (66 * 2 ^ 128 < 2 ^ 256) := by
  decide

end InkPoolProofs.Bridge2VoleMaskHVZK
