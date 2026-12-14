/-
  InkPool / Aliquot Phase 7 — Track 7D Uniform Grid Optimality Core (`L ≤ 2^20`)
  Module: InkPoolProofs.SteinerInterleaved

  Formalizes from first principles (pure Lean 4.36.0 core, `0` Mathlib, `0` `sorry`,
  `0` custom axioms, `0` `native_decide`):
  1. Repetition-labeled complete binary heaps `RepBinTree`, `repPerfect`, `repBuildHeapOctave`,
     `canonicalRepHeap`, and exact correspondence `repForget` to `TheoremP5_5A1.canonicalHeap`.
  2. Exact interleaved challenge-tuple count `repTreeDP` (`interleavedCumCount`) together with
     `repTreeDP_eq_repSubsetCount` (combinatorial `LeafMask` / `steinerCover` equality) and
     `interleavedCumCount_le_steinerCumCount` (`interleavedCumCount ≤ steinerCumCount`).
  3. Exact binary `Trie` evaluator `sumSplits` (`= sumDisjointOp`), pure-`Nat` `z = 1/2`
     Dyadic Chernoff upper-bound theorem (`trieZHalf_sound`), cyclic-rotation invariance,
     Kronecker `kBase = 2^288` evaluator soundness (`trieKron_sound`), and power-of-two
     `liftRepTree` partition decomposition (`repTreeDP_liftRepTree` for `τ = 8`).
-/

import InkPoolProofs.TheoremP5_5A1

set_option exponentiation.threshold 512

namespace InkPoolProofs.SteinerInterleaved

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs
open InkPoolProofs.SteinerFPDefs
open InkPoolProofs.TheoremP5_5A1

/-! ## Section 1: Repetition-Labeled Complete Binary Heaps -/

inductive RepBinTree where
  | leaf : Nat → RepBinTree
  | node : RepBinTree → RepBinTree → RepBinTree
  deriving DecidableEq

def repForget : RepBinTree → BinTree
  | .leaf _ => .leaf
  | .node l r => .node (repForget l) (repForget r)

def repPerfect (tau : Nat) : Nat → Nat → RepBinTree
  | 0, start => .leaf (start % tau)
  | h + 1, start => .node (repPerfect tau h start) (repPerfect tau h (start + 2 ^ h))

def repBuildHeapOctave (tau : Nat) : Nat → Nat → Nat → RepBinTree
  | 0, n, start =>
      if n ≤ 1 then .leaf (start % tau)
      else .node (.leaf (start % tau)) (.leaf ((start + 1) % tau))
  | h + 1, n, start =>
      if n ≤ 2 ^ (h + 1) + 2 ^ h then
        .node (repBuildHeapOctave tau h (n - 2 ^ h) start) (repPerfect tau h (start + (n - 2 ^ h)))
      else
        .node (repPerfect tau (h + 1) start)
          (repBuildHeapOctave tau h (n - 2 ^ (h + 1)) (start + 2 ^ (h + 1)))

def canonicalRepHeap (tau K : Nat) : RepBinTree :=
  let L := tau * 2 ^ K
  if L ≤ 1 then .leaf 0
  else
    let h := Nat.log2 (L - 1)
    repBuildHeapOctave tau h L (2 ^ (h + 1) - L)

theorem repForget_repPerfect (tau : Nat) : ∀ (h start : Nat),
    repForget (repPerfect tau h start) = perfectTree h
  | 0, _ => rfl
  | h + 1, start => by
      simp [repPerfect, repForget, perfectTree, repForget_repPerfect tau h start,
            repForget_repPerfect tau h (start + 2 ^ h)]

theorem repForget_repBuildHeapOctave (tau : Nat) : ∀ (h n start : Nat),
    repForget (repBuildHeapOctave tau h n start) = buildHeapOctave h n
  | 0, n, start => by
      simp only [repBuildHeapOctave, buildHeapOctave]
      split <;> rfl
  | h + 1, n, start => by
      simp only [repBuildHeapOctave, buildHeapOctave]
      split
      · simp [repForget, repForget_repBuildHeapOctave tau h, repForget_repPerfect tau h]
      · simp [repForget, repForget_repPerfect tau (h + 1), repForget_repBuildHeapOctave tau h]

theorem repForget_canonicalRepHeap (tau K : Nat) (_htau : 1 ≤ tau) :
    repForget (canonicalRepHeap tau K) = canonicalHeap (tau * 2 ^ K) := by
  unfold canonicalRepHeap canonicalHeap
  dsimp only
  split
  · rfl
  · exact repForget_repBuildHeapOctave tau _ _ _

def AllLabelsBelow (tau : Nat) : RepBinTree → Prop
  | .leaf r => r < tau
  | .node l r => AllLabelsBelow tau l ∧ AllLabelsBelow tau r

theorem allLabelsBelow_repPerfect {tau : Nat} (htau : 1 ≤ tau) : ∀ (h start : Nat),
    AllLabelsBelow tau (repPerfect tau h start)
  | 0, start => Nat.mod_lt _ (by omega)
  | h + 1, start => ⟨allLabelsBelow_repPerfect htau h start, allLabelsBelow_repPerfect htau h _⟩

theorem allLabelsBelow_repBuildHeapOctave {tau : Nat} (htau : 1 ≤ tau) :
    ∀ (h n start : Nat), AllLabelsBelow tau (repBuildHeapOctave tau h n start)
  | 0, n, start => by
      simp only [repBuildHeapOctave]
      split
      · exact Nat.mod_lt _ (by omega)
      · exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
  | h + 1, n, start => by
      simp only [repBuildHeapOctave]
      split
      · exact ⟨allLabelsBelow_repBuildHeapOctave htau h _ _, allLabelsBelow_repPerfect htau h _⟩
      · exact ⟨allLabelsBelow_repPerfect htau (h + 1) _, allLabelsBelow_repBuildHeapOctave htau h _ _⟩

theorem allLabelsBelow_canonicalRepHeap (tau K : Nat) (htau : 1 ≤ tau) :
    AllLabelsBelow tau (canonicalRepHeap tau K) := by
  unfold canonicalRepHeap
  dsimp only
  split
  · exact htau
  · exact allLabelsBelow_repBuildHeapOctave htau _ _ _

/-! ## Section 2: Combinatorial Challenge-Tuple DP (`repTreeDP`) & Bridge to `steinerCumCount` -/

theorem nat_lor_eq_zero {a b : Nat} (h : (a ||| b) = 0) : a = 0 ∧ b = 0 := by
  have ha : a < 2 ^ 0 := Nat.lt_pow_two_of_testBit a fun i _ => by
    have ht := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_or, Nat.zero_testBit] at ht
    exact (Bool.or_eq_false_iff.mp ht).1
  have hb : b < 2 ^ 0 := Nat.lt_pow_two_of_testBit b fun i _ => by
    have ht := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_or, Nat.zero_testBit] at ht
    exact (Bool.or_eq_false_iff.mp ht).2
  omega

theorem nat_lor_div_two (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_add_one, Nat.testBit_or, Nat.testBit_add_one, Nat.testBit_add_one]
  exact (Nat.testBit_or (a / 2) (b / 2) i).symm

theorem nat_land_div_two (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_add_one, Nat.testBit_and, Nat.testBit_add_one, Nat.testBit_add_one]
  exact (Nat.testBit_and (a / 2) (b / 2) i).symm

theorem nat_lor_mod_two (a b : Nat) :
    (a ||| b) % 2 = if a % 2 = 1 ∨ b % 2 = 1 then 1 else 0 := by
  have ht := congrArg (fun x => x.testBit 0) (rfl : (a ||| b) = (a ||| b))
  have h0 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hab | hab <;>
  simp [ha, hb, hab] at h0 ⊢

theorem nat_land_mod_two (a b : Nat) :
    (a &&& b) % 2 = if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0 := by
  have h0 : (a &&& b).testBit 0 = (a.testBit 0 && b.testBit 0) := Nat.testBit_and a b 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hab | hab <;>
  simp [ha, hb, hab] at h0 ⊢

theorem nat_eq_iff_mod_div_two (x y : Nat) : x = y ↔ (x % 2 = y % 2 ∧ x / 2 = y / 2) := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨hm, hd⟩; omega

theorem disjoint_or_bit_decomp (a b S : Nat) :
    ((a &&& b == 0) && (a ||| b == S)) =
      ((if S % 2 == 0 then (a % 2 == 0) && (b % 2 == 0)
        else ((a % 2 == 1) && (b % 2 == 0)) || ((a % 2 == 0) && (b % 2 == 1))) &&
       (((a / 2) &&& (b / 2) == 0) && ((a / 2) ||| (b / 2) == S / 2))) := by
  apply Bool.eq_iff_iff.mpr
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one S with hS | hS
  all_goals
    have hm1 := nat_land_mod_two a b
    have hm2 := nat_lor_mod_two a b
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [nat_eq_iff_mod_div_two (a &&& b) 0, nat_eq_iff_mod_div_two (a ||| b) S,
        nat_land_div_two, nat_lor_div_two, hm1, hm2]
    simp [ha, hb, hS]
    try omega

def bitPopK : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, n => n % 2 + bitPopK d (n / 2)

theorem bitPopK_zero : ∀ d : Nat, bitPopK d 0 = 0
  | 0 => rfl
  | d + 1 => by simp [bitPopK, bitPopK_zero d]

theorem bitPopK_le : ∀ (d n : Nat), bitPopK d n ≤ d
  | 0, _ => Nat.le_refl 0
  | d + 1, n => by
      simp only [bitPopK]
      have hm : n % 2 ≤ 1 := by omega
      have ih := bitPopK_le d (n / 2)
      omega

theorem bitPopK_disjoint_add : ∀ (d a b : Nat),
    a &&& b = 0 → bitPopK d (a ||| b) = bitPopK d a + bitPopK d b
  | 0, _, _, _ => rfl
  | d + 1, a, b, h => by
      have hdiv : (a / 2) &&& (b / 2) = 0 := by rw [← nat_land_div_two, h]
      have hmod0 : (a &&& b) % 2 = 0 := by rw [h]
      rw [nat_land_mod_two] at hmod0
      simp only [bitPopK, nat_lor_div_two, nat_lor_mod_two, bitPopK_disjoint_add d _ _ hdiv]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp [ha, hb] at hmod0 ⊢ <;> omega

theorem bitPopK_pow2 : ∀ (d r : Nat), r < d → bitPopK d (1 <<< r) = 1
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | d + 1, 0, _ => by simp [bitPopK, bitPopK_zero d]
  | d + 1, r + 1, hr => by
      have hsh : 1 <<< (r + 1) = 2 * (1 <<< r) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_succ]; omega
      simp only [bitPopK, hsh]
      have hm : (2 * (1 <<< r)) % 2 = 0 := by omega
      have hd : (2 * (1 <<< r)) / 2 = 1 <<< r := by omega
      rw [hm, hd, Nat.zero_add]
      exact bitPopK_pow2 d r (by omega)

theorem bitPopK_allOnes : ∀ d : Nat, bitPopK d ((1 <<< d) - 1) = d
  | 0 => rfl
  | d + 1 => by
      have h1 : 1 <<< (d + 1) = 2 * (1 <<< d) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_succ]; omega
      have hpos : 1 ≤ 1 <<< d := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos d
      have hdecomp : 2 * (1 <<< d) - 1 = 2 * ((1 <<< d) - 1) + 1 := by omega
      simp only [bitPopK, h1, hdecomp]
      have hm : (2 * ((1 <<< d) - 1) + 1) % 2 = 1 := by omega
      have hd : (2 * ((1 <<< d) - 1) + 1) / 2 = (1 <<< d) - 1 := by omega
      rw [hm, hd, bitPopK_allOnes d, Nat.add_comm]

def repMaskOf (tau : Nat) : (t : RepBinTree) → LeafMask (repForget t) → Option Nat
  | .leaf rep, b =>
      match (b : Bool) with
      | false => some 0
      | true => if rep < tau then some (1 <<< rep) else none
  | .node l r, (sL, sR) =>
      match repMaskOf tau l sL, repMaskOf tau r sR with
      | some mL, some mR => if (mL &&& mR) == 0 then some (mL ||| mR) else none
      | _, _ => none

theorem repMaskOf_lt_pow2 {tau : Nat} : ∀ {t : RepBinTree},
    AllLabelsBelow tau t → ∀ {s m}, repMaskOf tau t s = some m → m < 2 ^ tau
  | .leaf rep, hrep, b, m, hm => by
      cases (b : Bool) with
      | false =>
          simp only [repMaskOf, Option.some.injEq] at hm
          subst hm; exact Nat.two_pow_pos tau
      | true =>
          dsimp only [AllLabelsBelow] at hrep
          simp only [repMaskOf, ↓reduceIte, hrep, Option.some.injEq] at hm
          subst hm
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact pow2_strict_mono hrep
  | .node l r, ⟨hl, hr⟩, (sL, sR), m, hm => by
      simp only [repMaskOf] at hm
      cases hL : repMaskOf tau l sL with
      | none => simp [hL] at hm
      | some mL =>
          cases hR : repMaskOf tau r sR with
          | none => simp [hL, hR] at hm
          | some mR =>
              simp only [hL, hR] at hm
              by_cases hd : (mL &&& mR) == 0
              · simp only [hd, ↓reduceIte, Option.some.injEq] at hm
                subst hm
                exact Nat.or_lt_two_pow (repMaskOf_lt_pow2 hl hL) (repMaskOf_lt_pow2 hr hR)
              · simp [hd] at hm

theorem repMaskOf_zero_iff {tau : Nat} : ∀ (t : RepBinTree) (_ : AllLabelsBelow tau t)
    (s : LeafMask (repForget t)),
    repMaskOf tau t s = some 0 ↔ maskWeight s = 0
  | .leaf rep, hrep, b => by
      cases (b : Bool) with
      | false =>
          change repMaskOf tau (.leaf rep) false = some 0 ↔ maskWeight (t := .leaf) false = 0
          simp [repMaskOf, maskWeight]
      | true =>
          dsimp only [AllLabelsBelow] at hrep
          change repMaskOf tau (.leaf rep) true = some 0 ↔ maskWeight (t := .leaf) true = 0
          simp only [repMaskOf, hrep, ↓reduceIte, Option.some.injEq]
          rw [Nat.shiftLeft_eq, Nat.one_mul, show maskWeight (t := .leaf) true = 1 from rfl]
          have hpos : 0 < 2 ^ rep := Nat.two_pow_pos rep
          omega
  | .node l r, ⟨hl, hr⟩, (sL, sR) => by
      change repMaskOf tau (.node l r) (sL, sR) = some 0 ↔
        maskWeight (t := .node (repForget l) (repForget r)) (sL, sR) = 0
      dsimp only [repMaskOf, maskWeight]
      constructor
      · intro h
        cases hL : repMaskOf tau l sL with
        | none => simp [hL] at h
        | some mL =>
            cases hR : repMaskOf tau r sR with
            | none => simp [hL, hR] at h
            | some mR =>
                simp only [hL, hR] at h
                by_cases hd : (mL &&& mR) == 0
                · simp only [hd, ↓reduceIte, Option.some.injEq] at h
                  rcases nat_lor_eq_zero h with ⟨hmL0, hmR0⟩
                  subst hmL0; subst hmR0
                  have hwL := (repMaskOf_zero_iff l hl sL).mp hL
                  have hwR := (repMaskOf_zero_iff r hr sR).mp hR
                  omega
                · simp [hd] at h
      · intro hw
        have hwL : maskWeight sL = 0 := by omega
        have hwR : maskWeight sR = 0 := by omega
        rw [(repMaskOf_zero_iff l hl sL).mpr hwL, (repMaskOf_zero_iff r hr sR).mpr hwR]
        simp

theorem repMaskOf_bitPopK {tau : Nat} : ∀ {t : RepBinTree},
    AllLabelsBelow tau t → ∀ {s m}, repMaskOf tau t s = some m → maskWeight s = bitPopK tau m
  | .leaf rep, hrep, b, m, hm => by
      cases (b : Bool) with
      | false =>
          change repMaskOf tau (.leaf rep) false = some m at hm
          change maskWeight (t := .leaf) false = bitPopK tau m
          simp only [repMaskOf, Option.some.injEq] at hm
          subst hm; simp [maskWeight, bitPopK_zero]
      | true =>
          dsimp only [AllLabelsBelow] at hrep
          change repMaskOf tau (.leaf rep) true = some m at hm
          change maskWeight (t := .leaf) true = bitPopK tau m
          simp only [repMaskOf, ↓reduceIte, hrep, Option.some.injEq] at hm
          subst hm; simp [maskWeight, bitPopK_pow2 tau rep hrep]
  | .node l r, ⟨hl, hr⟩, (sL, sR), m, hm => by
      change maskWeight (t := .node (repForget l) (repForget r)) (sL, sR) = bitPopK tau m
      dsimp only [maskWeight]
      simp only [repMaskOf] at hm
      cases hL : repMaskOf tau l sL with
      | none => simp [hL] at hm
      | some mL =>
          cases hR : repMaskOf tau r sR with
          | none => simp [hL, hR] at hm
          | some mR =>
              simp only [hL, hR] at hm
              by_cases hd : (mL &&& mR) == 0
              · simp only [hd, ↓reduceIte, Option.some.injEq] at hm
                subst hm
                rw [repMaskOf_bitPopK hl hL, repMaskOf_bitPopK hr hR]
                exact (bitPopK_disjoint_add tau mL mR (Nat.beq_eq.mp hd)).symm
              · simp [hd] at hm

theorem countPred_mono {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ xs : List α, countPred p xs ≤ countPred q xs
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [countPred]
      have ih := countPred_mono h xs
      cases hp : p x
      · simp; omega
      · simp [h x hp]; omega

def sumDisjointOp (op : Nat → Nat → Nat) (f g : Nat → Nat) : Nat → Nat → Nat
  | 0, S => if S == 0 then op (f 0) (g 0) else 0
  | d + 1, S =>
      if S % 2 == 0 then
        sumDisjointOp op (fun k => f (2 * k)) (fun k => g (2 * k)) d (S / 2)
      else
        (sumDisjointOp op (fun k => f (2 * k + 1)) (fun k => g (2 * k)) d (S / 2)) +
        (sumDisjointOp op (fun k => f (2 * k)) (fun k => g (2 * k + 1)) d (S / 2))

theorem sumDisjointOp_congr (op : Nat → Nat → Nat) {f1 f2 g1 g2 : Nat → Nat} :
    ∀ (d S : Nat),
      (∀ x, x < 2 ^ d → f1 x = f2 x) →
      (∀ y, y < 2 ^ d → g1 y = g2 y) →
      sumDisjointOp op f1 g1 d S = sumDisjointOp op f2 g2 d S
  | 0, S, hf, hg => by
      simp only [sumDisjointOp]
      split
      · rw [hf 0 (by decide), hg 0 (by decide)]
      · rfl
  | d + 1, S, hf, hg => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      simp only [sumDisjointOp]
      split
      · exact sumDisjointOp_congr op d (S / 2)
          (fun x hx => hf (2 * x) (by omega))
          (fun y hy => hg (2 * y) (by omega))
      · rw [sumDisjointOp_congr op d (S / 2)
              (fun x hx => hf (2 * x + 1) (by omega))
              (fun y hy => hg (2 * y) (by omega)),
            sumDisjointOp_congr op d (S / 2)
              (fun x hx => hf (2 * x) (by omega))
              (fun y hy => hg (2 * y + 1) (by omega))]

theorem sumDisjointOp_zero_left (op : Nat → Nat → Nat) (hop : ∀ y, op 0 y = 0)
    (g : Nat → Nat) : ∀ (d S : Nat), sumDisjointOp op (fun _ => 0) g d S = 0
  | 0, S => by
      simp only [sumDisjointOp]
      split
      · exact hop (g 0)
      · rfl
  | d + 1, S => by
      simp only [sumDisjointOp]
      split
      · exact sumDisjointOp_zero_left op hop (fun k => g (2 * k)) d (S / 2)
      · rw [sumDisjointOp_zero_left op hop (fun k => g (2 * k)) d (S / 2),
            sumDisjointOp_zero_left op hop (fun k => g (2 * k + 1)) d (S / 2)]

theorem sumDisjointOp_zero_right (op : Nat → Nat → Nat) (hop : ∀ x, op x 0 = 0)
    (f : Nat → Nat) : ∀ (d S : Nat), sumDisjointOp op f (fun _ => 0) d S = 0
  | 0, S => by
      simp only [sumDisjointOp]
      split
      · exact hop (f 0)
      · rfl
  | d + 1, S => by
      simp only [sumDisjointOp]
      split
      · exact sumDisjointOp_zero_right op hop (fun k => f (2 * k)) d (S / 2)
      · rw [sumDisjointOp_zero_right op hop (fun k => f (2 * k + 1)) d (S / 2),
            sumDisjointOp_zero_right op hop (fun k => f (2 * k)) d (S / 2)]

private def splitParityOpt {γ : Type} (b : Nat) (f : γ → Option Nat) (z : γ) : Option Nat :=
  match f z with
  | some m => if m % 2 == b then some (m / 2) else none
  | none => none

private theorem splitParityOpt_lt {γ : Type} (b d : Nat) (f : γ → Option Nat)
    (hf : ∀ z m, f z = some m → m < 2 ^ (d + 1)) :
    ∀ z k, splitParityOpt b f z = some k → k < 2 ^ d := by
  intro z k hk
  unfold splitParityOpt at hk
  cases hf0 : f z with
  | none => simp [hf0] at hk
  | some m =>
      simp only [hf0] at hk
      split at hk
      · simp only [Option.some.injEq] at hk
        have hm := hf z m hf0
        have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      · contradiction

private theorem beq_splitParityOpt {γ : Type} (b : Nat) (hb : b < 2) (f : γ → Option Nat)
    (z : γ) (k : Nat) :
    (f z == some (2 * k + b)) = (splitParityOpt b f z == some k) := by
  unfold splitParityOpt
  cases hf0 : f z with
  | none => simp
  | some m =>
      apply Bool.eq_iff_iff.mpr
      by_cases hm : m % 2 = b
      · have hbeq : (m % 2 == b) = true := Nat.beq_eq.mpr hm
        simp only [hbeq, ↓reduceIte, beq_iff_eq, Option.some.injEq]
        omega
      · have hbeq : (m % 2 == b) = false := Bool.eq_false_iff.mpr (fun e => hm (Nat.beq_eq.mp e))
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Option.some.injEq]
        constructor
        · intro he; subst he; exfalso; apply hm; omega
        · intro h; contradiction

theorem sumDisjointOp_countPred {α β : Type} (xs : List α) (ys : List β)
    (fL : α → Option Nat) (fR : β → Option Nat)
    (pL : α → Bool) (pR : β → Bool) :
    ∀ (d S : Nat),
      (∀ x m, fL x = some m → m < 2 ^ d) →
      (∀ y m, fR y = some m → m < 2 ^ d) →
      sumDisjointOp Nat.mul
        (fun mL => countPred (fun x => (fL x == some mL) && pL x) xs)
        (fun mR => countPred (fun y => (fR y == some mR) && pR y) ys)
        d S =
      countPred (fun xy : α × β =>
        match fL xy.1, fR xy.2 with
        | some mL, some mR => ((mL &&& mR == 0) && (mL ||| mR == S)) && pL xy.1 && pR xy.2
        | _, _ => false) (listProd xs ys)
  | 0, S, hfL, hfR => by
      simp only [sumDisjointOp]
      by_cases hS : S = 0
      · subst hS
        simp only [beq_self_eq_true, ↓reduceIte]
        change countPred (fun x => (fL x == some 0) && pL x) xs *
               countPred (fun y => (fR y == some 0) && pR y) ys = _
        rw [← countPred_listProd_and
              (fun x => (fL x == some 0) && pL x)
              (fun y => (fR y == some 0) && pR y)]
        apply countPred_congr
        rintro ⟨x, y⟩
        cases hx : fL x with
        | none => simp
        | some mL =>
            have hmL0 : mL = 0 := by have := hfL x mL hx; simp at this; exact this
            subst hmL0
            cases hy : fR y with
            | none => simp
            | some mR =>
                have hmR0 : mR = 0 := by have := hfR y mR hy; simp at this; exact this
                subst hmR0
                simp
      · have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
        simp only [hSf, Bool.false_eq_true, ↓reduceIte]
        symm
        conv => rhs; rw [← countPred_false (listProd xs ys)]
        apply countPred_congr
        rintro ⟨x, y⟩
        cases hx : fL x with
        | none => rfl
        | some mL =>
            have hmL0 : mL = 0 := by have := hfL x mL hx; simp at this; exact this
            subst hmL0
            cases hy : fR y with
            | none => rfl
            | some mR =>
                have hmR0 : mR = 0 := by have := hfR y mR hy; simp at this; exact this
                subst hmR0
                have hzero_or : (0 == S) = false :=
                  Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e).symm)
                simp [hzero_or]
  | d + 1, S, hfL, hfR => by
      simp only [sumDisjointOp]
      have hL0 : ∀ k, (fun mL => countPred (fun x => (fL x == some mL) && pL x) xs) (2 * k) =
          countPred (fun x => (splitParityOpt 0 fL x == some k) && pL x) xs := fun k => by
        apply countPred_congr; intro x
        rw [show 2 * k = 2 * k + 0 from rfl, beq_splitParityOpt 0 (by decide) fL x k]
      have hL1 : ∀ k, (fun mL => countPred (fun x => (fL x == some mL) && pL x) xs) (2 * k + 1) =
          countPred (fun x => (splitParityOpt 1 fL x == some k) && pL x) xs := fun k => by
        apply countPred_congr; intro x
        rw [beq_splitParityOpt 1 (by decide) fL x k]
      have hR0 : ∀ k, (fun mR => countPred (fun y => (fR y == some mR) && pR y) ys) (2 * k) =
          countPred (fun y => (splitParityOpt 0 fR y == some k) && pR y) ys := fun k => by
        apply countPred_congr; intro y
        rw [show 2 * k = 2 * k + 0 from rfl, beq_splitParityOpt 0 (by decide) fR y k]
      have hR1 : ∀ k, (fun mR => countPred (fun y => (fR y == some mR) && pR y) ys) (2 * k + 1) =
          countPred (fun y => (splitParityOpt 1 fR y == some k) && pR y) ys := fun k => by
        apply countPred_congr; intro y
        rw [beq_splitParityOpt 1 (by decide) fR y k]
      by_cases hS : S % 2 = 0
      · have hSb : (S % 2 == 0) = true := Nat.beq_eq.mpr hS
        simp only [hSb, ↓reduceIte]
        have hcon : sumDisjointOp Nat.mul
            (fun k => countPred (fun x => (fL x == some (2 * k)) && pL x) xs)
            (fun k => countPred (fun y => (fR y == some (2 * k)) && pR y) ys) d (S / 2) =
            sumDisjointOp Nat.mul
            (fun k => countPred (fun x => (splitParityOpt 0 fL x == some k) && pL x) xs)
            (fun k => countPred (fun y => (splitParityOpt 0 fR y == some k) && pR y) ys) d (S / 2) :=
          sumDisjointOp_congr Nat.mul d (S / 2) (fun k _ => hL0 k) (fun k _ => hR0 k)
        rw [hcon, sumDisjointOp_countPred xs ys (splitParityOpt 0 fL) (splitParityOpt 0 fR) pL pR
              d (S / 2) (splitParityOpt_lt 0 d fL hfL) (splitParityOpt_lt 0 d fR hfR)]
        apply countPred_congr
        rintro ⟨x, y⟩
        dsimp only
        unfold splitParityOpt
        cases hx : fL x <;> cases hy : fR y
        · rfl
        · rfl
        · simp
        · rename_i mL mR
          rcases Nat.mod_two_eq_zero_or_one mL with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one mR with hb | hb <;>
          · simp only [ha, hb]
            rw [disjoint_or_bit_decomp mL mR S, hSb]
            simp [ha, hb]
      · have hSbf : (S % 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
        simp only [hSbf, Bool.false_eq_true, ↓reduceIte]
        have hc1 : sumDisjointOp Nat.mul
            (fun k => countPred (fun x => (fL x == some (2 * k + 1)) && pL x) xs)
            (fun k => countPred (fun y => (fR y == some (2 * k)) && pR y) ys) d (S / 2) =
            sumDisjointOp Nat.mul
            (fun k => countPred (fun x => (splitParityOpt 1 fL x == some k) && pL x) xs)
            (fun k => countPred (fun y => (splitParityOpt 0 fR y == some k) && pR y) ys) d (S / 2) :=
          sumDisjointOp_congr Nat.mul d (S / 2) (fun k _ => hL1 k) (fun k _ => hR0 k)
        have hc2 : sumDisjointOp Nat.mul
            (fun k => countPred (fun x => (fL x == some (2 * k)) && pL x) xs)
            (fun k => countPred (fun y => (fR y == some (2 * k + 1)) && pR y) ys) d (S / 2) =
            sumDisjointOp Nat.mul
            (fun k => countPred (fun x => (splitParityOpt 0 fL x == some k) && pL x) xs)
            (fun k => countPred (fun y => (splitParityOpt 1 fR y == some k) && pR y) ys) d (S / 2) :=
          sumDisjointOp_congr Nat.mul d (S / 2) (fun k _ => hL0 k) (fun k _ => hR1 k)
        rw [hc1, hc2,
            sumDisjointOp_countPred xs ys (splitParityOpt 1 fL) (splitParityOpt 0 fR) pL pR
              d (S / 2) (splitParityOpt_lt 1 d fL hfL) (splitParityOpt_lt 0 d fR hfR),
            sumDisjointOp_countPred xs ys (splitParityOpt 0 fL) (splitParityOpt 1 fR) pL pR
              d (S / 2) (splitParityOpt_lt 0 d fL hfL) (splitParityOpt_lt 1 d fR hfR)]
        rw [← countPred_or_disjoint _ _ (by
          rintro ⟨x, y⟩ ⟨h1, h2⟩
          dsimp only at h1 h2
          unfold splitParityOpt at h1 h2
          cases hx : fL x <;> cases hy : fR y <;> simp [hx, hy] at h1 h2
          rename_i mL mR
          rcases Nat.mod_two_eq_zero_or_one mL with ha | ha <;>
          simp [ha] at h1 h2)]
        apply countPred_congr
        rintro ⟨x, y⟩
        dsimp only
        unfold splitParityOpt
        cases hx : fL x <;> cases hy : fR y
        · rfl
        · rfl
        · simp
        · rename_i mL mR
          rcases Nat.mod_two_eq_zero_or_one mL with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one mR with hb | hb <;>
          · simp only [ha, hb]
            rw [disjoint_or_bit_decomp mL mR S, hSbf]
            simp [ha, hb]

def sumOverCNat (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | c + 1 => f (c + 1) + sumOverCNat f c

theorem sumOverCNat_congr {f g : Nat → Nat} (h : ∀ c, f c = g c) :
    ∀ n : Nat, sumOverCNat f n = sumOverCNat g n
  | 0 => h 0
  | n + 1 => by simp only [sumOverCNat, h (n + 1), sumOverCNat_congr h n]

theorem sumOverCNat_mono {f g : Nat → Nat} :
    ∀ n : Nat, (∀ c, c ≤ n → f c ≤ g c) → sumOverCNat f n ≤ sumOverCNat g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
      simp only [sumOverCNat]
      exact Nat.add_le_add (h (n + 1) (Nat.le_refl _))
        (sumOverCNat_mono n (fun c hc => h c (by omega)))

theorem sumOverCNat_add (f g : Nat → Nat) :
    ∀ n : Nat, sumOverCNat (fun c => f c + g c) n = sumOverCNat f n + sumOverCNat g n
  | 0 => rfl
  | n + 1 => by
      simp only [sumOverCNat, sumOverCNat_add f g n]
      omega

theorem sumOverCNat_mul_left (a : Nat) (f : Nat → Nat) :
    ∀ n : Nat, a * sumOverCNat f n = sumOverCNat (fun c => a * f c) n
  | 0 => rfl
  | n + 1 => by
      simp only [sumOverCNat, Nat.mul_add, sumOverCNat_mul_left a f n]

theorem sumOverCNat_mul_right (f : Nat → Nat) (b : Nat) :
    ∀ n : Nat, sumOverCNat f n * b = sumOverCNat (fun c => f c * b) n
  | 0 => rfl
  | n + 1 => by
      simp only [sumOverCNat, Nat.add_mul, sumOverCNat_mul_right f b n]

theorem sumOverCNat_eq_dpPrefixSum (d : Nat → Nat → Nat) (m : Nat) :
    ∀ n : Nat, sumOverCNat (fun c => d m c) n = dpPrefixSum d m n
  | 0 => rfl
  | n + 1 => by
      simp only [sumOverCNat, dpPrefixSum, sumOverCNat_eq_dpPrefixSum d m n]
      omega

def repTreeDP (tau : Nat) : RepBinTree → Nat → Nat → Nat
  | .leaf r, S, c => if S == (1 <<< r) && c == 0 then 1 else 0
  | .node l r, S, c =>
      if S == 0 then 0
      else
        let single := match c with
          | 0 => 0
          | c' + 1 => repTreeDP tau l S c' + repTreeDP tau r S c'
        single + sumOverCNat
          (fun cL => sumDisjointOp Nat.mul
            (fun sL => repTreeDP tau l sL cL)
            (fun sR => repTreeDP tau r sR (c - cL))
            tau S) c

theorem repTreeDP_zero (tau : Nat) : ∀ (t : RepBinTree) (c : Nat),
    repTreeDP tau t 0 c = 0
  | .leaf r, c => by
      have hpos : 0 < 1 <<< r := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos r
      have hne : (0 == 1 <<< r) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
      simp [repTreeDP, hne]
  | .node _ _, _ => rfl

def repSubsetCount (tau : Nat) (t : RepBinTree) (S c : Nat) : Nat :=
  countPred (fun s => (repMaskOf tau t s == some S) && (steinerCover s == c))
    (allMasks (repForget t))

theorem repTreeDP_eq_repSubsetCount {tau : Nat} : ∀ (t : RepBinTree) (_ : AllLabelsBelow tau t)
    (S c : Nat), 1 ≤ S → repTreeDP tau t S c = repSubsetCount tau t S c
  | .leaf r, hr, S, c, hS1 => by
      dsimp only [AllLabelsBelow] at hr
      simp only [repTreeDP, repSubsetCount, repForget, allMasks, countPred,
        repMaskOf, steinerCover, hr, ↓reduceIte]
      have h0ne : (some 0 == some S) = false := by
        apply Bool.eq_false_iff.mpr; intro e
        simp only [beq_iff_eq, Option.some.injEq] at e; omega
      simp only [h0ne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      by_cases hS : S = 1 <<< r <;> by_cases hc : c = 0
      · subst hS; subst hc; simp
      · have hc1 : (0 == c) = false := Bool.eq_false_iff.mpr (fun e => hc (Nat.beq_eq.mp e).symm)
        have hc2 : (c == 0) = false := Bool.eq_false_iff.mpr (fun e => hc (Nat.beq_eq.mp e))
        simp [hc1, hc2]
      · have hS1' : (1 <<< r == S) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e).symm)
        have hS2' : (S == 1 <<< r) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
        simp [hS1', hS2']
      · have hS1' : (1 <<< r == S) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e).symm)
        have hS2' : (S == 1 <<< r) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
        simp [hS1', hS2']
  | .node l r, ⟨hl, hr⟩, S, c, hS1 => by
      have hS0 : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
      simp only [repTreeDP, hS0, Bool.false_eq_true, ↓reduceIte]
      let predL0 : LeafMask (repForget l) × LeafMask (repForget r) → Bool := fun xy =>
        (maskWeight xy.1 == 0) && !(maskWeight xy.2 == 0) &&
        (repMaskOf tau (.node l r) xy == some S) && (steinerCover (t := .node (repForget l) (repForget r)) xy == c)
      let predR0 : LeafMask (repForget l) × LeafMask (repForget r) → Bool := fun xy =>
        !(maskWeight xy.1 == 0) && (maskWeight xy.2 == 0) &&
        (repMaskOf tau (.node l r) xy == some S) && (steinerCover (t := .node (repForget l) (repForget r)) xy == c)
      let predBoth : Nat → LeafMask (repForget l) × LeafMask (repForget r) → Bool := fun cL xy =>
        !(maskWeight xy.1 == 0) && !(maskWeight xy.2 == 0) &&
        (match repMaskOf tau l xy.1, repMaskOf tau r xy.2 with
         | some mL, some mR => (mL &&& mR == 0) && (mL ||| mR == S)
         | _, _ => false) &&
        (steinerCover xy.1 == cL) && (steinerCover xy.2 == c - cL)
      let predBothAll : LeafMask (repForget l) × LeafMask (repForget r) → Bool := fun xy =>
        anyUpTo c (fun cL => predBoth cL xy)
      have hpart : ∀ xy : LeafMask (repForget l) × LeafMask (repForget r),
          ((repMaskOf tau (.node l r) xy == some S) &&
           (steinerCover (t := .node (repForget l) (repForget r)) xy == c)) =
          ((predL0 xy || predR0 xy) || predBothAll xy) := by
        rintro ⟨sL, sR⟩
        by_cases hL0 : maskWeight sL = 0 <;> by_cases hR0 : maskWeight sR = 0
        · have hm0 : repMaskOf tau (.node l r) (sL, sR) = some 0 :=
            (repMaskOf_zero_iff (.node l r) ⟨hl, hr⟩ (sL, sR)).mpr (by
              change maskWeight (t := .node (repForget l) (repForget r)) (sL, sR) = 0
              dsimp only [maskWeight]; omega)
          have hmS : (repMaskOf tau (.node l r) (sL, sR) == some S) = false := by
            rw [hm0]; apply Bool.eq_false_iff.mpr; intro e
            simp only [beq_iff_eq, Option.some.injEq] at e; omega
          have hp1 : predL0 (sL, sR) = false := by dsimp [predL0]; simp [hR0]
          have hp2 : predR0 (sL, sR) = false := by dsimp [predR0]; simp [hL0]
          have hp3 : predBothAll (sL, sR) = false := by
            dsimp [predBothAll]
            apply Bool.eq_false_iff.mpr; intro e
            rcases (anyUpTo_iff_exists c _).mp e with ⟨_, _, hk⟩
            dsimp [predBoth] at hk; simp [hL0] at hk
          simp [hmS, hp1, hp2, hp3]
        · have hbL : (maskWeight sL == 0) = true := Nat.beq_eq.mpr hL0
          have hbR : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun e => hR0 (Nat.beq_eq.mp e))
          have hp2 : predR0 (sL, sR) = false := by dsimp [predR0]; simp [hbL]
          have hp3 : predBothAll (sL, sR) = false := by
            dsimp [predBothAll]
            apply Bool.eq_false_iff.mpr; intro e
            rcases (anyUpTo_iff_exists c _).mp e with ⟨_, _, hk⟩
            dsimp [predBoth] at hk; simp [hbL] at hk
          dsimp only [predL0]
          simp only [hbL, hbR, Bool.not_false, Bool.true_and, hp2, hp3, Bool.or_false]
        · have hbL : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun e => hL0 (Nat.beq_eq.mp e))
          have hbR : (maskWeight sR == 0) = true := Nat.beq_eq.mpr hR0
          have hp1 : predL0 (sL, sR) = false := by dsimp [predL0]; simp [hbR]
          have hp3 : predBothAll (sL, sR) = false := by
            dsimp [predBothAll]
            apply Bool.eq_false_iff.mpr; intro e
            rcases (anyUpTo_iff_exists c _).mp e with ⟨_, _, hk⟩
            dsimp [predBoth] at hk; simp [hbR] at hk
          dsimp only [predR0]
          simp only [hbL, hbR, Bool.not_false, Bool.true_and, hp1, hp3, Bool.false_or, Bool.or_false]
        · have hbL : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun e => hL0 (Nat.beq_eq.mp e))
          have hbR : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun e => hR0 (Nat.beq_eq.mp e))
          have hp1 : predL0 (sL, sR) = false := by dsimp [predL0]; simp [hbL]
          have hp2 : predR0 (sL, sR) = false := by dsimp [predR0]; simp [hbR]
          rw [hp1, hp2, Bool.false_or, Bool.false_or]
          have hcov : steinerCover (t := .node (repForget l) (repForget r)) (sL, sR) =
              steinerCover sL + steinerCover sR := by
            simp [steinerCover, hbL, hbR]
          rw [hcov]
          cases hL : repMaskOf tau l sL <;> cases hR : repMaskOf tau r sR
          · have hp3 : predBothAll (sL, sR) = false := by
              dsimp [predBothAll]; apply Bool.eq_false_iff.mpr; intro e
              rcases (anyUpTo_iff_exists c _).mp e with ⟨_, _, hk⟩
              dsimp [predBoth] at hk; simp [hL] at hk
            simp [repMaskOf, hL, hR, hp3]
          · have hp3 : predBothAll (sL, sR) = false := by
              dsimp [predBothAll]; apply Bool.eq_false_iff.mpr; intro e
              rcases (anyUpTo_iff_exists c _).mp e with ⟨_, _, hk⟩
              dsimp [predBoth] at hk; simp [hL] at hk
            simp [repMaskOf, hL, hR, hp3]
          · have hp3 : predBothAll (sL, sR) = false := by
              dsimp [predBothAll]; apply Bool.eq_false_iff.mpr; intro e
              rcases (anyUpTo_iff_exists c _).mp e with ⟨_, _, hk⟩
              dsimp [predBoth] at hk; simp [hL, hR] at hk
            simp [repMaskOf, hL, hR, hp3]
          · rename_i mL mR
            by_cases hd : (mL &&& mR) = 0
            · have hdb : (mL &&& mR == 0) = true := Nat.beq_eq.mpr hd
              by_cases hsum : (mL ||| mR) = S
              · have hsb : (mL ||| mR == S) = true := Nat.beq_eq.mpr hsum
                have hmEq : (repMaskOf tau (.node l r) (sL, sR) == some S) = true := by
                  simp [repMaskOf, hL, hR, hdb, hsb]
                rw [hmEq, Bool.true_and]
                by_cases hcovc : steinerCover sL + steinerCover sR = c
                · have hcb : (steinerCover sL + steinerCover sR == c) = true := Nat.beq_eq.mpr hcovc
                  rw [hcb]; symm; dsimp [predBothAll]; rw [anyUpTo_iff_exists]
                  refine ⟨steinerCover sL, by omega, ?_⟩
                  dsimp [predBoth]
                  simp [hbL, hbR, hL, hR, hdb, hsb, show c - steinerCover sL = steinerCover sR by omega]
                · have hcb : (steinerCover sL + steinerCover sR == c) = false :=
                    Bool.eq_false_iff.mpr (fun e => hcovc (Nat.beq_eq.mp e))
                  rw [hcb]; symm; dsimp [predBothAll]
                  apply Bool.eq_false_iff.mpr; intro e
                  rcases (anyUpTo_iff_exists c _).mp e with ⟨cL, hcL_le, hk⟩
                  dsimp [predBoth] at hk
                  simp only [hbL, hbR, Bool.not_false, hL, hR, hdb, hsb, Bool.true_and,
                    Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk
                  omega
              · have hsb : (mL ||| mR == S) = false := Bool.eq_false_iff.mpr (fun e => hsum (Nat.beq_eq.mp e))
                have hmEq : (repMaskOf tau (.node l r) (sL, sR) == some S) = false := by
                  simp [repMaskOf, hL, hR, hdb, hsb]
                rw [hmEq, Bool.false_and]; symm; dsimp [predBothAll]
                apply Bool.eq_false_iff.mpr; intro e
                rcases (anyUpTo_iff_exists c _).mp e with ⟨_, _, hk⟩
                dsimp [predBoth] at hk; simp [hL, hR, hdb, hsb] at hk
            · have hdb : (mL &&& mR == 0) = false := Bool.eq_false_iff.mpr (fun e => hd (Nat.beq_eq.mp e))
              have hmEq : (repMaskOf tau (.node l r) (sL, sR) == some S) = false := by
                simp [repMaskOf, hL, hR, hdb]
              rw [hmEq, Bool.false_and]; symm; dsimp [predBothAll]
              apply Bool.eq_false_iff.mpr; intro e
              rcases (anyUpTo_iff_exists c _).mp e with ⟨_, _, hk⟩
              dsimp [predBoth] at hk; simp [hL, hR, hdb] at hk
      dsimp only [repSubsetCount, repForget, allMasks]
      rw [countPred_congr hpart]
      rw [countPred_or_disjoint _ _ (by
        rintro ⟨sL, sR⟩ ⟨h1, h2⟩
        dsimp [predBothAll] at h2
        rcases (anyUpTo_iff_exists c _).mp h2 with ⟨_, _, hk⟩
        dsimp [predBoth] at hk
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
        rcases hk with ⟨⟨⟨⟨hLnz, hRnz⟩, _⟩, _⟩, _⟩
        cases Bool.or_eq_true _ _ |>.mp h1 with
        | inl hL => dsimp [predL0] at hL; simp [hLnz] at hL
        | inr hR => dsimp [predR0] at hR; simp [hRnz] at hR)]
      rw [countPred_or_disjoint predL0 predR0 (by
        rintro ⟨sL, sR⟩ ⟨h1, h2⟩
        dsimp [predL0] at h1; dsimp [predR0] at h2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
        rw [h1.1.1.1] at h2; simp at h2)]
      -- Match single left + single right
      have hSingle : (match c with | 0 => 0 | c' + 1 => repTreeDP tau l S c' + repTreeDP tau r S c') =
          countPred predL0 (listProd (allMasks (repForget l)) (allMasks (repForget r))) +
          countPred predR0 (listProd (allMasks (repForget l)) (allMasks (repForget r))) := by
        cases c with
        | zero =>
            have h0L : countPred predL0 (listProd (allMasks (repForget l)) (allMasks (repForget r))) = 0 := by
              conv => rhs; rw [← countPred_false (listProd (allMasks (repForget l)) (allMasks (repForget r)))]
              apply countPred_congr; rintro ⟨sL, sR⟩
              dsimp [predL0]
              cases hbL : (maskWeight sL == 0)
              · simp
              · cases hbR : (maskWeight sR == 0)
                · dsimp only [steinerCover]
                  have hcov : steinerCover (t := .node (repForget l) (repForget r)) (sL, sR) =
                      steinerCover sR + 1 := by simp [steinerCover, hbL, hbR]
                  have hcf : (steinerCover (t := .node (repForget l) (repForget r)) (sL, sR) == 0) = false := by
                    rw [hcov]; apply Bool.eq_false_iff.mpr; intro e; have := Nat.beq_eq.mp e; omega
                  simp [hbL, hbR]
                · simp
            have h0R : countPred predR0 (listProd (allMasks (repForget l)) (allMasks (repForget r))) = 0 := by
              conv => rhs; rw [← countPred_false (listProd (allMasks (repForget l)) (allMasks (repForget r)))]
              apply countPred_congr; rintro ⟨sL, sR⟩
              dsimp [predR0]
              cases hbL : (maskWeight sL == 0)
              · cases hbR : (maskWeight sR == 0)
                · simp
                · have hcov : steinerCover (t := .node (repForget l) (repForget r)) (sL, sR) =
                      steinerCover sL + 1 := by simp [steinerCover, hbL, hbR]
                  have hcf : (steinerCover (t := .node (repForget l) (repForget r)) (sL, sR) == 0) = false := by
                    rw [hcov]; apply Bool.eq_false_iff.mpr; intro e; have := Nat.beq_eq.mp e; omega
                  simp [hcf]
              · simp
            dsimp only
            rw [h0L, h0R]
        | succ c' =>
            have hcL0 : countPred predL0 (listProd (allMasks (repForget l)) (allMasks (repForget r))) =
                repSubsetCount tau r S c' := by
              have hc : countPred predL0 (listProd (allMasks (repForget l)) (allMasks (repForget r))) =
                  countPred (fun xy : LeafMask (repForget l) × LeafMask (repForget r) =>
                    (maskWeight xy.1 == 0) && ((repMaskOf tau r xy.2 == some S) && (steinerCover xy.2 == c')))
                    (listProd (allMasks (repForget l)) (allMasks (repForget r))) := by
                apply countPred_congr; rintro ⟨sL, sR⟩
                dsimp [predL0]
                by_cases hL0 : maskWeight sL = 0 <;> by_cases hR0 : maskWeight sR = 0
                · have hbL : (maskWeight sL == 0) = true := Nat.beq_eq.mpr hL0
                  have hbR : (maskWeight sR == 0) = true := Nat.beq_eq.mpr hR0
                  have hmR : repMaskOf tau r sR = some 0 := (repMaskOf_zero_iff r hr sR).mpr hR0
                  have hmS : (repMaskOf tau r sR == some S) = false := by
                    rw [hmR]; apply Bool.eq_false_iff.mpr; intro e
                    simp only [beq_iff_eq, Option.some.injEq] at e; omega
                  simp [hbL, hbR, hmS]
                · have hbL : (maskWeight sL == 0) = true := Nat.beq_eq.mpr hL0
                  have hbR : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun e => hR0 (Nat.beq_eq.mp e))
                  have hmL : repMaskOf tau l sL = some 0 := (repMaskOf_zero_iff l hl sL).mpr hL0
                  have hcov : steinerCover (t := .node (repForget l) (repForget r)) (sL, sR) =
                      steinerCover sR + 1 := by simp [steinerCover, hbL, hbR]
                  cases hR : repMaskOf tau r sR
                  · simp [repMaskOf, hmL, hR, hbL, hbR]
                  · rename_i mR
                    have hzeroA : (0 &&& mR == 0) = true := by rw [Nat.zero_and]; rfl
                    have hzeroO : (0 ||| mR) = mR := Nat.zero_or mR
                    simp only [repMaskOf, hmL, hR, hzeroA, ↓reduceIte, hzeroO, hbL, hbR,
                      Bool.not_false, Bool.true_and, hcov]
                    have hbeq : (steinerCover sR + 1 == c' + 1) = (steinerCover sR == c') := by
                      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
                    rw [hbeq]
                · have hbL : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun e => hL0 (Nat.beq_eq.mp e))
                  simp [hbL]
                · have hbL : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun e => hL0 (Nat.beq_eq.mp e))
                  simp [hbL]
              rw [hc, countPred_listProd_and (fun x => maskWeight x == 0)
                    (fun y => (repMaskOf tau r y == some S) && (steinerCover y == c')),
                  countZeroWeight (repForget l), Nat.one_mul]
              rfl
            have hcR0 : countPred predR0 (listProd (allMasks (repForget l)) (allMasks (repForget r))) =
                repSubsetCount tau l S c' := by
              have hc : countPred predR0 (listProd (allMasks (repForget l)) (allMasks (repForget r))) =
                  countPred (fun xy : LeafMask (repForget l) × LeafMask (repForget r) =>
                    ((repMaskOf tau l xy.1 == some S) && (steinerCover xy.1 == c')) && (maskWeight xy.2 == 0))
                    (listProd (allMasks (repForget l)) (allMasks (repForget r))) := by
                apply countPred_congr; rintro ⟨sL, sR⟩
                dsimp [predR0]
                by_cases hL0 : maskWeight sL = 0 <;> by_cases hR0 : maskWeight sR = 0
                · have hmL : repMaskOf tau l sL = some 0 := (repMaskOf_zero_iff l hl sL).mpr hL0
                  have hmS : (repMaskOf tau l sL == some S) = false := by
                    rw [hmL]; apply Bool.eq_false_iff.mpr; intro e
                    simp only [beq_iff_eq, Option.some.injEq] at e; omega
                  simp [hL0, hmS]
                · have hmL : repMaskOf tau l sL = some 0 := (repMaskOf_zero_iff l hl sL).mpr hL0
                  have hmS : (repMaskOf tau l sL == some S) = false := by
                    rw [hmL]; apply Bool.eq_false_iff.mpr; intro e
                    simp only [beq_iff_eq, Option.some.injEq] at e; omega
                  simp [hL0, hmS]
                · have hbL : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun e => hL0 (Nat.beq_eq.mp e))
                  have hbR : (maskWeight sR == 0) = true := Nat.beq_eq.mpr hR0
                  have hmR : repMaskOf tau r sR = some 0 := (repMaskOf_zero_iff r hr sR).mpr hR0
                  have hcov : steinerCover (t := .node (repForget l) (repForget r)) (sL, sR) =
                      steinerCover sL + 1 := by simp [steinerCover, hbL, hbR]
                  cases hL : repMaskOf tau l sL
                  · simp [repMaskOf, hL, hmR, hbL, hbR]
                  · rename_i mL
                    have hor0 : (mL &&& 0 == 0) = true := by rw [Nat.and_zero]; rfl
                    have hor1 : (mL ||| 0) = mL := Nat.or_zero mL
                    simp only [repMaskOf, hL, hmR, hor0, ↓reduceIte, hor1, hbL, hbR,
                      Bool.not_false, Bool.true_and, Bool.and_true, hcov]
                    have hbeq : (steinerCover sL + 1 == c' + 1) = (steinerCover sL == c') := by
                      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
                    rw [hbeq]
                · have hbR : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun e => hR0 (Nat.beq_eq.mp e))
                  simp [hbR]
              rw [hc, countPred_listProd_and
                    (fun x => (repMaskOf tau l x == some S) && (steinerCover x == c'))
                    (fun y => maskWeight y == 0),
                  countZeroWeight (repForget r), Nat.mul_one]
              rfl
            dsimp only
            rw [hcL0, hcR0, repTreeDP_eq_repSubsetCount l hl S c' hS1,
                repTreeDP_eq_repSubsetCount r hr S c' hS1, Nat.add_comm]
      have hBoth : sumOverCNat
          (fun cL => sumDisjointOp Nat.mul
            (fun sL => repTreeDP tau l sL cL)
            (fun sR => repTreeDP tau r sR (c - cL))
            tau S) c =
          countPred predBothAll (listProd (allMasks (repForget l)) (allMasks (repForget r))) := by
        have hstep : ∀ cL : Nat,
            sumDisjointOp Nat.mul
              (fun sL => repTreeDP tau l sL cL)
              (fun sR => repTreeDP tau r sR (c - cL))
              tau S =
            countPred (predBoth cL) (listProd (allMasks (repForget l)) (allMasks (repForget r))) := by
          intro cL
          have hconL : ∀ mL, repTreeDP tau l mL cL =
              countPred (fun sL => (repMaskOf tau l sL == some mL) && (!(maskWeight sL == 0) && (steinerCover sL == cL)))
                (allMasks (repForget l)) := by
            intro mL
            by_cases hm0 : mL = 0
            · subst hm0; rw [repTreeDP_zero]; symm
              conv => rhs; rw [← countPred_false (allMasks (repForget l))]
              apply countPred_congr; intro sL
              cases hL : repMaskOf tau l sL
              · simp
              · rename_i v; by_cases hv : v = 0
                · subst hv
                  have hw := (repMaskOf_zero_iff l hl sL).mp hL
                  have hwb : (maskWeight sL == 0) = true := Nat.beq_eq.mpr hw
                  simp [hwb]
                · have hne : (some v == some 0) = false := Bool.eq_false_iff.mpr (fun e => hv (Option.some.inj (beq_iff_eq.mp e)))
                  simp [hne]
            · rw [repTreeDP_eq_repSubsetCount l hl mL cL (by omega)]
              unfold repSubsetCount
              apply countPred_congr; intro sL
              cases hL : repMaskOf tau l sL
              · simp
              · rename_i v; by_cases hv : v = mL
                · subst hv
                  have hnz : maskWeight sL ≠ 0 := by
                    intro hw; have hz := (repMaskOf_zero_iff l hl sL).mpr hw
                    rw [hL] at hz; simp at hz; exact absurd hz hm0
                  have hnb : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun e => hnz (Nat.beq_eq.mp e))
                  simp [hnb]
                · have hne : (some v == some mL) = false := Bool.eq_false_iff.mpr (fun e => hv (Option.some.inj (beq_iff_eq.mp e)))
                  simp [hne]
          have hconR : ∀ mR, repTreeDP tau r mR (c - cL) =
              countPred (fun sR => (repMaskOf tau r sR == some mR) && (!(maskWeight sR == 0) && (steinerCover sR == c - cL)))
                (allMasks (repForget r)) := by
            intro mR
            by_cases hm0 : mR = 0
            · subst hm0; rw [repTreeDP_zero]; symm
              conv => rhs; rw [← countPred_false (allMasks (repForget r))]
              apply countPred_congr; intro sR
              cases hR : repMaskOf tau r sR
              · simp
              · rename_i v; by_cases hv : v = 0
                · subst hv
                  have hw := (repMaskOf_zero_iff r hr sR).mp hR
                  have hwb : (maskWeight sR == 0) = true := Nat.beq_eq.mpr hw
                  simp [hwb]
                · have hne : (some v == some 0) = false := Bool.eq_false_iff.mpr (fun e => hv (Option.some.inj (beq_iff_eq.mp e)))
                  simp [hne]
            · rw [repTreeDP_eq_repSubsetCount r hr mR (c - cL) (by omega)]
              unfold repSubsetCount
              apply countPred_congr; intro sR
              cases hR : repMaskOf tau r sR
              · simp
              · rename_i v; by_cases hv : v = mR
                · subst hv
                  have hnz : maskWeight sR ≠ 0 := by
                    intro hw; have hz := (repMaskOf_zero_iff r hr sR).mpr hw
                    rw [hR] at hz; simp at hz; exact absurd hz hm0
                  have hnb : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun e => hnz (Nat.beq_eq.mp e))
                  simp [hnb]
                · have hne : (some v == some mR) = false := Bool.eq_false_iff.mpr (fun e => hv (Option.some.inj (beq_iff_eq.mp e)))
                  simp [hne]
          rw [sumDisjointOp_congr Nat.mul tau S (fun x _ => hconL x) (fun y _ => hconR y)]
          rw [sumDisjointOp_countPred (allMasks (repForget l)) (allMasks (repForget r))
                (repMaskOf tau l) (repMaskOf tau r)
                (fun sL => !(maskWeight sL == 0) && (steinerCover sL == cL))
                (fun sR => !(maskWeight sR == 0) && (steinerCover sR == c - cL))
                tau S (fun _ _ hm => repMaskOf_lt_pow2 hl hm) (fun _ _ hm => repMaskOf_lt_pow2 hr hm)]
          apply countPred_congr; rintro ⟨sL, sR⟩
          dsimp [predBoth]
          cases repMaskOf tau l sL <;> cases repMaskOf tau r sR <;> simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
        have hrec : ∀ k : Nat,
            sumOverCNat (fun cL => sumDisjointOp Nat.mul
              (fun sL => repTreeDP tau l sL cL) (fun sR => repTreeDP tau r sR (c - cL)) tau S) k =
            countPred (fun xy => anyUpTo k (fun cL => predBoth cL xy))
              (listProd (allMasks (repForget l)) (allMasks (repForget r))) := by
          intro k; induction k with
          | zero => simp only [sumOverCNat, anyUpTo]; exact hstep 0
          | succ k' ih =>
              rw [countPred_anyUpTo_disjoint predBoth (by
                rintro a b ⟨sL, sR⟩ hab ⟨ha, hb⟩
                dsimp [predBoth] at ha hb
                simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
                omega) (k' + 1)]
              simp only [sumOverCNat]
              rw [hstep (k' + 1), ih]
        rw [hrec c]
      rw [hBoth]
      cases c with
      | zero =>
          dsimp only at hSingle ⊢
          rw [← hSingle]
      | succ c' =>
          dsimp only at hSingle ⊢
          rw [← hSingle]

theorem repTreeDP_eq_zero_of_gt {tau : Nat} (_htau : 1 ≤ tau) :
    ∀ {t : RepBinTree} (_ : AllLabelsBelow tau t) {S c : Nat},
      1 ≤ S → S < 2 ^ tau → bitPopK tau S * treeHeight (repForget t) < c →
      repTreeDP tau t S c = 0 := by
  intro t ht S c hS1 hSlt hgt
  rw [repTreeDP_eq_repSubsetCount t ht S c hS1]
  unfold repSubsetCount
  rw [← countPred_false (allMasks (repForget t))]
  apply countPred_congr; intro s
  by_cases hm : repMaskOf tau t s = some S
  · have hw : maskWeight s = bitPopK tau S := repMaskOf_bitPopK ht hm
    have hw1 : 1 ≤ maskWeight s := by
      have hnz : maskWeight s ≠ 0 := by
        intro hw0; have := (repMaskOf_zero_iff t ht s).mpr hw0
        rw [hm] at this; simp at this; omega
      omega
    have hcov := steinerCover_le_mul_height (repForget t) s hw1
    rw [hw] at hcov
    have hcf : (steinerCover s == c) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
    simp [hcf]
  · have hmf : (repMaskOf tau t s == some S) = false :=
      Bool.eq_false_iff.mpr (fun e => hm (beq_iff_eq.mp e))
    simp [hmf]

def interleavedCumCount (tau K tOpen : Nat) : Nat :=
  sumOverCNat (fun c => repTreeDP tau (canonicalRepHeap tau K) ((1 <<< tau) - 1) c) tOpen

theorem interleavedCumCount_le_steinerCumCount (tau K tOpen : Nat) (htau : 1 ≤ tau) :
    interleavedCumCount tau K tOpen ≤ steinerCumCount (tau * 2 ^ K) tau tOpen := by
  unfold interleavedCumCount steinerCumCount
  rw [← sumOverCNat_eq_dpPrefixSum (treeDP (canonicalHeap (tau * 2 ^ K))) tau tOpen]
  apply sumOverCNat_mono tOpen
  intro c _
  have hS1 : 1 ≤ (1 <<< tau) - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hp : 2 ≤ 2 ^ tau := by
      have : (1 : Nat) < tau ∨ tau = 1 := by omega
      rcases this with h | rfl
      · have := pow2_strict_mono h; omega
      · decide
    omega
  have ht := allLabelsBelow_canonicalRepHeap tau K htau
  rw [repTreeDP_eq_repSubsetCount (canonicalRepHeap tau K) ht ((1 <<< tau) - 1) c hS1,
      treeDP_eq_steinerSubsetCount (canonicalHeap (tau * 2 ^ K)) tau c htau,
      ← repForget_canonicalRepHeap tau K htau]
  unfold repSubsetCount steinerSubsetCount
  apply countPred_mono
  intro s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs ⊢
  refine ⟨?_, hs.2⟩
  have hw := repMaskOf_bitPopK ht hs.1
  rw [bitPopK_allOnes tau] at hw
  exact hw

def wGrind (tau K : Nat) : Nat :=
  if tau * K < 128 + tau then 128 + tau - tau * K else 0

def interleavedAdmissible (tau K tOpen : Nat) : Prop :=
  1 ≤ tau ∧ 1 ≤ K ∧ tau * 2 ^ K ≤ 2 ^ 20 ∧ wGrind tau K ≤ 25 ∧
  2 ^ (tau * K + wGrind tau K) ≤ interleavedCumCount tau K tOpen * 2 ^ 25

theorem interleavedAdmissible_implies_steinerThreshold {tau K tOpen : Nat}
    (h : interleavedAdmissible tau K tOpen) :
    steinerThreshold true tau ≤ steinerCumCount (tau * 2 ^ K) tau tOpen := by
  rcases h with ⟨htau, _, _, _, hcount⟩
  have hexp : 128 + tau ≤ tau * K + wGrind tau K := by
    unfold wGrind; split <;> omega
  have hpow : 2 ^ (128 + tau) ≤ 2 ^ (tau * K + wGrind tau K) :=
    Nat.pow_le_pow_right (by omega) hexp
  have hcomb : 2 ^ (128 + tau) ≤ steinerCumCount (tau * 2 ^ K) tau tOpen * 2 ^ 25 :=
    Nat.le_trans (Nat.le_trans hpow hcount)
      (Nat.mul_le_mul_right _ (interleavedCumCount_le_steinerCumCount tau K tOpen htau))
  have hsplit : 2 ^ (128 + tau) = (2 ^ tau * 2 ^ 103) * 2 ^ 25 := by
    rw [show 128 + tau = (tau + 103) + 25 by omega, Nat.pow_add, Nat.pow_add]
  rw [hsplit] at hcomb
  unfold steinerThreshold; simp only [↓reduceIte]
  exact Nat.le_of_mul_le_mul_right hcomb (by decide : 0 < 2 ^ 25)

/-! ## Section 3: Exact Binary `Trie` Evaluator (`sumSplits = sumDisjointOp`) -/

inductive Trie where
  | nil : Trie
  | val : Nat → Trie
  | node : Trie → Trie → Trie
  deriving DecidableEq, Repr

def smartVal (v : Nat) : Trie :=
  if v == 0 then .nil else .val v

def smartNode (l r : Trie) : Trie :=
  match l, r with
  | .nil, .nil => .nil
  | _, _ => .node l r

def TrieWF : Nat → Trie → Prop
  | _, .nil => True
  | 0, .val _ => True
  | d + 1, .node l r => TrieWF d l ∧ TrieWF d r
  | _, _ => False

def trieGet : Nat → Trie → Nat → Nat
  | _, .nil, _ => 0
  | 0, .val v, S => if S == 0 then v else 0
  | d + 1, .node l r, S =>
      if S % 2 == 0 then trieGet d l (S / 2) else trieGet d r (S / 2)
  | _, _, _ => 0

theorem trieWF_smartVal (v : Nat) : TrieWF 0 (smartVal v) := by
  unfold smartVal; split <;> trivial

theorem trieWF_smartNode {d : Nat} {l r : Trie} (hl : TrieWF d l) (hr : TrieWF d r) :
    TrieWF (d + 1) (smartNode l r) := by
  unfold smartNode
  cases l <;> cases r <;> first | exact trivial | exact ⟨hl, hr⟩

def trieOfFn : Nat → (Nat → Nat) → Trie
  | 0, f => smartVal (f 0)
  | d + 1, f => smartNode (trieOfFn d (fun k => f (2 * k))) (trieOfFn d (fun k => f (2 * k + 1)))

theorem trieWF_trieOfFn : ∀ (d : Nat) (f : Nat → Nat), TrieWF d (trieOfFn d f)
  | 0, f => trieWF_smartVal (f 0)
  | d + 1, _ => trieWF_smartNode (trieWF_trieOfFn d _) (trieWF_trieOfFn d _)

theorem trieGet_smartVal (v S : Nat) :
    trieGet 0 (smartVal v) S = if S == 0 then v else 0 := by
  unfold smartVal
  by_cases hv : v = 0
  · subst hv; simp [trieGet]
  · have hvf : (v == 0) = false := Bool.eq_false_iff.mpr (fun e => hv (Nat.beq_eq.mp e))
    simp [hvf, trieGet]

theorem trieGet_smartNode (d : Nat) (l r : Trie) (S : Nat) :
    trieGet (d + 1) (smartNode l r) S =
      if S % 2 == 0 then trieGet d l (S / 2) else trieGet d r (S / 2) := by
  unfold smartNode
  cases l <;> cases r <;> simp [trieGet]

theorem trieGet_trieOfFn : ∀ (d : Nat) (f : Nat → Nat) (S : Nat),
    S < 2 ^ d → trieGet d (trieOfFn d f) S = f S
  | 0, f, S, hS => by
      have h0 : S = 0 := by simp at hS; exact hS
      subst h0; simp [trieOfFn, trieGet_smartVal]
  | d + 1, f, S, hS => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have hdiv : S / 2 < 2 ^ d := by omega
      simp only [trieOfFn, trieGet_smartNode]
      by_cases hm : S % 2 = 0
      · have hmb : (S % 2 == 0) = true := Nat.beq_eq.mpr hm
        simp only [hmb, ↓reduceIte]
        rw [trieGet_trieOfFn d (fun k => f (2 * k)) (S / 2) hdiv]
        have hS_eq : 2 * (S / 2) = S := by omega
        rw [hS_eq]
      · have hm1 : S % 2 = 1 := by omega
        have hmbf : (S % 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hm (Nat.beq_eq.mp e))
        simp only [hmbf, Bool.false_eq_true, ↓reduceIte]
        rw [trieGet_trieOfFn d (fun k => f (2 * k + 1)) (S / 2) hdiv]
        have hS_eq : 2 * (S / 2) + 1 = S := by omega
        rw [hS_eq]

def sumSplits (op : Nat → Nat → Nat) : Nat → Trie → Trie → Nat → Nat
  | _, .nil, _, _ => 0
  | _, _, .nil, _ => 0
  | 0, .val a, .val b, S => if S == 0 then op a b else 0
  | d + 1, .node lL rL, .node lR rR, S =>
      if S % 2 == 0 then
        sumSplits op d lL lR (S / 2)
      else
        sumSplits op d rL lR (S / 2) + sumSplits op d lL rR (S / 2)
  | _, _, _, _ => 0

theorem sumSplits_eq_sumDisjointOp (op : Nat → Nat → Nat)
    (h0L : ∀ y, op 0 y = 0) (h0R : ∀ x, op x 0 = 0) :
    ∀ (d : Nat) (tL tR : Trie) (_ : TrieWF d tL) (_ : TrieWF d tR) (S : Nat),
      sumSplits op d tL tR S = sumDisjointOp op (trieGet d tL) (trieGet d tR) d S
  | 0, .nil, _, _, _, S => by
      simp only [sumSplits, trieGet]
      exact (sumDisjointOp_zero_left op h0L _ 0 S).symm
  | 0, .val a, .nil, _, _, S => by
      simp only [sumSplits, trieGet]
      exact (sumDisjointOp_zero_right op h0R _ 0 S).symm
  | 0, .val a, .val b, _, _, S => by
      simp only [sumSplits, sumDisjointOp]
      split
      · simp [trieGet]
      · rfl
  | 0, .node _ _, _, hwL, _, _ => False.elim hwL
  | 0, .val _, .node _ _, _, hwR, _ => False.elim hwR
  | d + 1, .nil, _, _, _, S => by
      simp only [sumSplits]
      have hfn : trieGet (d + 1) .nil = (fun _ => 0) := rfl
      rw [hfn, sumDisjointOp_zero_left op h0L _ (d + 1) S]
  | d + 1, .node lL rL, .nil, _, _, S => by
      simp only [sumSplits]
      have hfn : trieGet (d + 1) .nil = (fun _ => 0) := rfl
      rw [hfn, sumDisjointOp_zero_right op h0R _ (d + 1) S]
  | d + 1, .val _, _, hwL, _, _ => False.elim hwL
  | d + 1, .node _ _, .val _, _, hwR, _ => False.elim hwR
  | d + 1, .node lL rL, .node lR rR, ⟨hlL, hrL⟩, ⟨hlR, hrR⟩, S => by
      simp only [sumSplits, sumDisjointOp]
      have hL_ev : (fun k => trieGet (d + 1) (.node lL rL) (2 * k)) = trieGet d lL := by
        funext k; simp [trieGet]
      have hL_od : (fun k => trieGet (d + 1) (.node lL rL) (2 * k + 1)) = trieGet d rL := by
        funext k; simp [trieGet, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
      have hR_ev : (fun k => trieGet (d + 1) (.node lR rR) (2 * k)) = trieGet d lR := by
        funext k; simp [trieGet]
      have hR_od : (fun k => trieGet (d + 1) (.node lR rR) (2 * k + 1)) = trieGet d rR := by
        funext k; simp [trieGet, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
      split
      · rw [hL_ev, hR_ev]
        exact sumSplits_eq_sumDisjointOp op h0L h0R d lL lR hlL hlR (S / 2)
      · rw [hL_od, hL_ev, hR_ev, hR_od]
        rw [sumSplits_eq_sumDisjointOp op h0L h0R d rL lR hrL hlR (S / 2),
            sumSplits_eq_sumDisjointOp op h0L h0R d lL rR hlL hrR (S / 2)]

def checkRange (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && checkRange p n

theorem checkRange_sound : ∀ (n : Nat) (p : Nat → Bool),
    checkRange p n = true → ∀ S, S < n → p S = true
  | 0, _, _, _, hS => absurd hS (Nat.not_lt_zero _)
  | n + 1, p, h, S, hS => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases heq : S = n
      · subst heq; exact h.1
      · exact checkRange_sound n p h.2 S (by omega)

def checkList (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => p x && checkList p xs

theorem checkList_sound (p : Nat → Bool) : ∀ xs : List Nat,
    checkList p xs = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, hx => nomatch hx
  | x :: xs, h, y, hy => by
      simp only [checkList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h.1
      · exact checkList_sound p xs h.2 y hy'

/-! ## Section 4: Cyclic Bit Rotation, Tree Shifts & Pure-`Nat` `z = 1/2` Dyadic Chernoff (`ZHUpper`) -/

def rotL1 : Nat → Nat → Nat
  | 0, _ => 0
  | tau' + 1, S =>
      let m := S % 2 ^ (tau' + 1)
      (m % 2 ^ tau') * 2 + m / 2 ^ tau'

def rotR1 : Nat → Nat → Nat
  | 0, _ => 0
  | tau' + 1, S =>
      let m := S % 2 ^ (tau' + 1)
      m / 2 + (m % 2) * 2 ^ tau'

def rotL (tau : Nat) : Nat → Nat → Nat
  | 0, S => S % 2 ^ tau
  | sh + 1, S => rotL1 tau (rotL tau sh S)

def rotR (tau : Nat) : Nat → Nat → Nat
  | 0, S => S % 2 ^ tau
  | sh + 1, S => rotR1 tau (rotR tau sh S)

theorem rotL1_lt : ∀ (tau S : Nat), rotL1 tau S < 2 ^ tau
  | 0, _ => by simp [rotL1]
  | tau' + 1, S => by
      simp only [rotL1]
      have hp : 2 ^ (tau' + 1) = 2 * 2 ^ tau' := by rw [Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ tau' := Nat.two_pow_pos tau'
      have hmod : (S % 2 ^ (tau' + 1)) % 2 ^ tau' < 2 ^ tau' := Nat.mod_lt _ hpos
      have hdiv : (S % 2 ^ (tau' + 1)) / 2 ^ tau' < 2 := by
        have hlt : S % 2 ^ (tau' + 1) < 2 ^ tau' * 2 := by
          have := Nat.mod_lt S (Nat.two_pow_pos (tau' + 1)); omega
        exact Nat.div_lt_of_lt_mul hlt
      omega

theorem rotR1_lt : ∀ (tau S : Nat), rotR1 tau S < 2 ^ tau
  | 0, _ => by simp [rotR1]
  | tau' + 1, S => by
      simp only [rotR1]
      have hp : 2 ^ (tau' + 1) = 2 * 2 ^ tau' := by rw [Nat.pow_succ]; omega
      have hlt : S % 2 ^ (tau' + 1) < 2 * 2 ^ tau' := by
        have := Nat.mod_lt S (Nat.two_pow_pos (tau' + 1)); omega
      have hdiv : (S % 2 ^ (tau' + 1)) / 2 < 2 ^ tau' := by omega
      have hm2 : (S % 2 ^ (tau' + 1)) % 2 ≤ 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one (S % 2 ^ (tau' + 1)) with h | h <;> simp [h] <;> omega

theorem rotL_lt (tau : Nat) : ∀ (sh S : Nat), rotL tau sh S < 2 ^ tau
  | 0, S => Nat.mod_lt S (Nat.two_pow_pos tau)
  | _ + 1, _ => rotL1_lt tau _

theorem rotR_lt (tau : Nat) : ∀ (sh S : Nat), rotR tau sh S < 2 ^ tau
  | 0, S => Nat.mod_lt S (Nat.two_pow_pos tau)
  | _ + 1, _ => rotR1_lt tau _

theorem testBit_mul_two_add (x b : Nat) (hb : b < 2) (i : Nat) :
    (x * 2 + b).testBit i = if i = 0 then decide (b = 1) else x.testBit (i - 1) := by
  cases i with
  | zero =>
      rw [Nat.testBit_zero]; simp only [↓reduceIte]
      have hmod : (x * 2 + b) % 2 = b := by omega
      rw [hmod]
  | succ i' =>
      rw [Nat.testBit_add_one]
      have hdiv : (x * 2 + b) / 2 = x := by omega
      rw [hdiv]; rfl

theorem testBit_add_mul_pow2 (x y k : Nat) (hx : x < 2 ^ k) (i : Nat) :
    (x + y * 2 ^ k).testBit i = if i < k then x.testBit i else y.testBit (i - k) := by
  have hbit : ∀ z t, z.testBit t = decide ((z / 2 ^ t) % 2 = 1) := by
    intro z t
    have := Nat.testBit_div_two_pow z (i := 0) (n := t)
    simp only [Nat.zero_add] at this
    rw [← this, Nat.testBit_zero]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte, hbit]
    have hk : k = i + (k - i) := by omega
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, ← hk]
    have hdiv : (x + y * 2 ^ k) / 2 ^ i = x / 2 ^ i + y * 2 ^ (k - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm y (2 ^ i), Nat.mul_assoc (2 ^ i),
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have h1 : 1 ≤ k - i := by omega
    have hex : 2 ^ (k - i) = 2 ^ (k - i - 1) * 2 := by
      conv => lhs; rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]
    rw [hdiv, hex, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  · simp only [hik, ↓reduceIte, hbit]
    have hi : i = k + (i - k) := by omega
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, ← hi]
    have hdiv_k : (x + y * 2 ^ k) / 2 ^ k = y := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv_k]

theorem rotL1_testBit (tau' S i : Nat) :
    (rotL1 (tau' + 1) S).testBit i =
      if i < tau' + 1 then (if i = 0 then S.testBit tau' else S.testBit (i - 1)) else false := by
  simp only [rotL1]
  have hdiv2 : (S % 2 ^ (tau' + 1)) / 2 ^ tau' < 2 := by
    have hp : 2 ^ (tau' + 1) = 2 ^ tau' * 2 := by rw [Nat.pow_succ]
    have hlt := Nat.mod_lt S (Nat.two_pow_pos (tau' + 1))
    rw [hp] at hlt
    exact Nat.div_lt_of_lt_mul hlt
  rw [testBit_mul_two_add _ _ hdiv2 i]
  cases i with
  | zero =>
      simp only [↓reduceIte, Nat.zero_lt_succ]
      have h0 : ((S % 2 ^ (tau' + 1)) / 2 ^ tau').testBit 0 = (S % 2 ^ (tau' + 1)).testBit tau' := by
        have := Nat.testBit_div_two_pow (S % 2 ^ (tau' + 1)) (n := tau') 0
        rw [Nat.zero_add] at this; exact this
      rw [Nat.testBit_zero] at h0
      have hdiv_mod : ((S % 2 ^ (tau' + 1)) / 2 ^ tau') % 2 = (S % 2 ^ (tau' + 1)) / 2 ^ tau' :=
        Nat.mod_eq_of_lt hdiv2
      rw [hdiv_mod] at h0
      rw [h0, Nat.testBit_mod_two_pow]
      simp
  | succ i' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i' < tau'
      · have hi1 : i' + 1 < tau' + 1 := by omega
        have hi2 : i' < tau' + 1 := by omega
        simp [hi, hi1, hi2]
      · have hi1 : ¬ (i' + 1 < tau' + 1) := by omega
        simp [hi, hi1]

theorem rotR1_testBit (tau' S i : Nat) :
    (rotR1 (tau' + 1) S).testBit i =
      if i < tau' + 1 then (if i = tau' then S.testBit 0 else S.testBit (i + 1)) else false := by
  simp only [rotR1]
  have hdiv : (S % 2 ^ (tau' + 1)) / 2 < 2 ^ tau' := by
    have hp : 2 ^ (tau' + 1) = 2 * 2 ^ tau' := by rw [Nat.pow_succ]; omega
    have hlt := Nat.mod_lt S (Nat.two_pow_pos (tau' + 1))
    omega
  rw [testBit_add_mul_pow2 _ _ tau' hdiv i]
  by_cases hi : i < tau'
  · have hi1 : i < tau' + 1 := by omega
    have hne : i ≠ tau' := by omega
    simp only [hi, hi1, hne, ↓reduceIte]
    rw [← Nat.testBit_add_one, Nat.testBit_mod_two_pow]
    simp [show i + 1 < tau' + 1 by omega]
  · simp only [hi, ↓reduceIte]
    by_cases heq : i = tau'
    · subst heq
      have hlt : i < i + 1 := by omega
      simp only [hlt, Nat.sub_self, ↓reduceIte]
      rw [Nat.testBit_zero]
      have hm2 : (S % 2 ^ (i + 1)) % 2 = S % 2 :=
        Nat.mod_mod_of_dvd S ⟨2 ^ i, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      rw [hm2, Nat.testBit_zero]; simp
    · have hnf : ¬ (i < tau' + 1) := by omega
      simp only [hnf, ↓reduceIte]
      have hge : 1 ≤ i - tau' := by omega
      have hm_lt2 : (S % 2 ^ (tau' + 1)) % 2 < 2 := by omega
      have hpow2 : 2 ≤ 2 ^ (i - tau') := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hge
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm_lt2 hpow2)

theorem rotR1_rotL1 (tau S : Nat) (hS : S < 2 ^ tau) : rotR1 tau (rotL1 tau S) = S := by
  cases tau with
  | zero => simp at hS; subst hS; rfl
  | succ tau' =>
      apply Nat.eq_of_testBit_eq; intro i
      rw [rotR1_testBit]
      by_cases hi : i < tau' + 1
      · simp only [hi, ↓reduceIte]
        split
        · rename_i heq; subst heq; rw [rotL1_testBit]; simp
        · rename_i hne; rw [rotL1_testBit]
          have h1 : i + 1 < tau' + 1 := by omega
          simp [h1]
      · simp only [hi, ↓reduceIte]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega)))).symm

theorem rotL1_rotR1 (tau S : Nat) (hS : S < 2 ^ tau) : rotL1 tau (rotR1 tau S) = S := by
  cases tau with
  | zero => simp at hS; subst hS; rfl
  | succ tau' =>
      apply Nat.eq_of_testBit_eq; intro i
      rw [rotL1_testBit]
      by_cases hi : i < tau' + 1
      · simp only [hi, ↓reduceIte]
        split
        · rename_i heq; subst heq; rw [rotR1_testBit]; simp
        · rename_i hne; rw [rotR1_testBit]
          have h1 : i - 1 < tau' + 1 := by omega
          have h2 : i - 1 ≠ tau' := by omega
          simp only [h1, h2, ↓reduceIte]
          rw [show i - 1 + 1 = i by omega]
      · simp only [hi, ↓reduceIte]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega)))).symm

theorem rotR1_mod (tau S : Nat) : rotR1 tau (S % 2 ^ tau) = rotR1 tau S := by
  cases tau <;> simp [rotR1]

theorem rotL1_mod (tau S : Nat) : rotL1 tau (S % 2 ^ tau) = rotL1 tau S := by
  cases tau <;> simp [rotL1]

theorem rotR_succ_inner (tau : Nat) : ∀ (sh S : Nat),
    rotR tau (sh + 1) S = rotR tau sh (rotR1 tau S)
  | 0, S => by simp [rotR, rotR1_mod, Nat.mod_eq_of_lt (rotR1_lt tau S)]
  | sh + 1, S => by
      calc rotR tau (sh + 1 + 1) S
        _ = rotR1 tau (rotR tau (sh + 1) S) := rfl
        _ = rotR1 tau (rotR tau sh (rotR1 tau S)) := congrArg (rotR1 tau) (rotR_succ_inner tau sh S)
        _ = rotR tau (sh + 1) (rotR1 tau S) := rfl

theorem rotL_succ_inner (tau : Nat) : ∀ (sh S : Nat),
    rotL tau (sh + 1) S = rotL tau sh (rotL1 tau S)
  | 0, S => by simp [rotL, rotL1_mod, Nat.mod_eq_of_lt (rotL1_lt tau S)]
  | sh + 1, S => by
      calc rotL tau (sh + 1 + 1) S
        _ = rotL1 tau (rotL tau (sh + 1) S) := rfl
        _ = rotL1 tau (rotL tau sh (rotL1 tau S)) := congrArg (rotL1 tau) (rotL_succ_inner tau sh S)
        _ = rotL tau (sh + 1) (rotL1 tau S) := rfl

theorem rotR_rotL (tau : Nat) : ∀ (sh S : Nat), S < 2 ^ tau → rotR tau sh (rotL tau sh S) = S
  | 0, S, hS => by simp [rotR, rotL, Nat.mod_eq_of_lt hS]
  | sh + 1, S, hS => by
      simp only [rotL]
      rw [rotR_succ_inner, rotR1_rotL1 tau _ (rotL_lt tau sh S)]
      exact rotR_rotL tau sh S hS

theorem rotL_rotR (tau : Nat) : ∀ (sh S : Nat), S < 2 ^ tau → rotL tau sh (rotR tau sh S) = S
  | 0, S, hS => by simp [rotR, rotL, Nat.mod_eq_of_lt hS]
  | sh + 1, S, hS => by
      simp only [rotR]
      rw [rotL_succ_inner, rotL1_rotR1 tau _ (rotR_lt tau sh S)]
      exact rotL_rotR tau sh S hS

theorem rotL1_lor (tau a b : Nat) : rotL1 tau (a ||| b) = rotL1 tau a ||| rotL1 tau b := by
  cases tau with
  | zero => simp [rotL1]
  | succ tau' =>
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, rotL1_testBit, rotL1_testBit, rotL1_testBit]
      by_cases hi : i < tau' + 1
      · simp only [hi, ↓reduceIte]
        split <;> simp [Nat.testBit_or]
      · simp [hi]

theorem rotL1_disjoint_iff (tau a b : Nat) (ha : a < 2 ^ tau) (hb : b < 2 ^ tau) :
    (rotL1 tau a &&& rotL1 tau b = 0) ↔ (a &&& b = 0) := by
  cases tau with
  | zero => simp at ha hb; subst ha; subst hb; decide
  | succ tau' =>
      constructor
      · intro h
        have hlt : (a &&& b) < 2 ^ 0 := Nat.lt_pow_two_of_testBit (a &&& b) fun i _ => by
          rw [Nat.testBit_and]
          by_cases hi : i < tau' + 1
          · by_cases hit : i = tau'
            · subst hit
              have ht := congrArg (fun x => x.testBit 0) h
              rw [Nat.testBit_and, rotL1_testBit, rotL1_testBit, Nat.zero_testBit] at ht
              simp only [↓reduceIte] at ht
              rw [Bool.and_eq_false_iff]; cases ha0 : a.testBit i <;> simp_all
            · have ht := congrArg (fun x => x.testBit (i + 1)) h
              have hi1 : i + 1 < tau' + 1 := by omega
              rw [Nat.testBit_and, rotL1_testBit, rotL1_testBit, Nat.zero_testBit] at ht
              simp only [hi1, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel] at ht
              rw [Bool.and_eq_false_iff]; cases ha0 : a.testBit i <;> simp_all
          · have ha0 : a.testBit i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [ha0]
        omega
      · intro h
        have hlt : (rotL1 (tau' + 1) a &&& rotL1 (tau' + 1) b) < 2 ^ 0 :=
          Nat.lt_pow_two_of_testBit _ fun i _ => by
            rw [Nat.testBit_and, rotL1_testBit, rotL1_testBit]
            by_cases hi : i < tau' + 1
            · simp only [hi, ↓reduceIte]
              split
              · have ht := congrArg (fun x => x.testBit tau') h
                rw [Nat.testBit_and, Nat.zero_testBit] at ht; simp [ht]
              · have ht := congrArg (fun x => x.testBit (i - 1)) h
                rw [Nat.testBit_and, Nat.zero_testBit] at ht; simp [ht]
            · simp [hi]
        omega

theorem rotL1_pow2 (tau r : Nat) (hr : r < tau) :
    rotL1 tau (1 <<< r) = 1 <<< ((r + 1) % tau) := by
  cases tau with
  | zero => exact absurd hr (Nat.not_lt_zero _)
  | succ tau' =>
      simp only [rotL1]
      have hr_lt : 1 <<< r < 2 ^ (tau' + 1) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact pow2_strict_mono hr
      rw [Nat.mod_eq_of_lt hr_lt]
      by_cases heq : r = tau'
      · subst heq
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_self, Nat.div_self (Nat.two_pow_pos r),
            Nat.mod_self, Nat.zero_mul, Nat.zero_add, Nat.shiftLeft_zero]
      · have hlt : r < tau' := by omega
        have h1 : 1 <<< r < 2 ^ tau' := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact pow2_strict_mono hlt
        rw [Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1, Nat.add_zero,
            Nat.mod_eq_of_lt (show r + 1 < tau' + 1 by omega),
            Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_succ]

def shiftTree1 (tau : Nat) : RepBinTree → RepBinTree
  | .leaf r => .leaf ((r + 1) % tau)
  | .node l r => .node (shiftTree1 tau l) (shiftTree1 tau r)

def shiftTree (tau : Nat) : Nat → RepBinTree → RepBinTree
  | 0, t => t
  | sh + 1, t => shiftTree1 tau (shiftTree tau sh t)

theorem allLabelsBelow_shiftTree1 {tau : Nat} (htau : 1 ≤ tau) :
    ∀ {t : RepBinTree}, AllLabelsBelow tau t → AllLabelsBelow tau (shiftTree1 tau t)
  | .leaf _, _ => Nat.mod_lt _ (by omega)
  | .node l r, ⟨hl, hr⟩ => ⟨allLabelsBelow_shiftTree1 htau hl, allLabelsBelow_shiftTree1 htau hr⟩

theorem allLabelsBelow_shiftTree {tau : Nat} (htau : 1 ≤ tau) (t : RepBinTree) (ht : AllLabelsBelow tau t) :
    ∀ sh, AllLabelsBelow tau (shiftTree tau sh t)
  | 0 => ht
  | sh + 1 => allLabelsBelow_shiftTree1 htau (allLabelsBelow_shiftTree htau t ht sh)

theorem repForget_shiftTree1 (tau : Nat) : ∀ t : RepBinTree,
    repForget (shiftTree1 tau t) = repForget t
  | .leaf _ => rfl
  | .node l r => by simp [shiftTree1, repForget, repForget_shiftTree1 tau l, repForget_shiftTree1 tau r]

theorem repForget_shiftTree (tau : Nat) (t : RepBinTree) : ∀ sh,
    repForget (shiftTree tau sh t) = repForget t
  | 0 => rfl
  | sh + 1 => by simp [shiftTree, repForget_shiftTree1, repForget_shiftTree tau t sh]

theorem shiftTree_add (tau : Nat) (t : RepBinTree) : ∀ a b,
    shiftTree tau (a + b) t = shiftTree tau a (shiftTree tau b t)
  | 0, b => by simp [shiftTree]
  | a + 1, b => by
      rw [Nat.succ_add]
      simp only [shiftTree, shiftTree_add tau t a b]

theorem shiftTree_node (tau : Nat) : ∀ (s : Nat) (l r : RepBinTree),
    shiftTree tau s (.node l r) = .node (shiftTree tau s l) (shiftTree tau s r)
  | 0, _, _ => rfl
  | s + 1, l, r => by simp [shiftTree, shiftTree1, shiftTree_node tau s l r]

theorem shiftTree_repPerfect (tau : Nat) (htau : 1 ≤ tau) : ∀ (h a sh : Nat),
    shiftTree tau sh (repPerfect tau h a) = repPerfect tau h (a + sh)
  | 0, a, sh => by
      induction sh with
      | zero => simp [shiftTree, repPerfect]
      | succ sh' ih =>
          have hstep : shiftTree tau (sh' + 1) (repPerfect tau 0 a) =
              shiftTree1 tau (shiftTree tau sh' (repPerfect tau 0 a)) := rfl
          rw [hstep, ih, repPerfect, repPerfect, shiftTree1]
          congr 1
          conv => lhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_assoc]
  | h + 1, a, sh => by
      rw [repPerfect, shiftTree_node, shiftTree_repPerfect tau htau h a sh,
          shiftTree_repPerfect tau htau h (a + 2 ^ h) sh]
      simp only [repPerfect, show a + 2 ^ h + sh = a + sh + 2 ^ h by omega]

theorem repPerfect_eq_shift (tau : Nat) (htau : 1 ≤ tau) (h start : Nat) :
    repPerfect tau h start = shiftTree tau start (repPerfect tau h 0) := by
  have := shiftTree_repPerfect tau htau h 0 start
  simpa using this.symm

theorem repBuildHeapOctave_perfect_end (tau : Nat) : ∀ (h start : Nat),
    repBuildHeapOctave tau h (2 ^ (h + 1)) start = repPerfect tau (h + 1) start
  | 0, start => by
      simp only [repBuildHeapOctave, repPerfect]
      split
      · omega
      · rfl
  | h + 1, start => by
      have hp1 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; omega
      have hnot : ¬ (2 ^ (h + 2) ≤ 2 ^ (h + 1) + 2 ^ h) := by omega
      simp only [repBuildHeapOctave, hnot, ↓reduceIte]
      have hsub : 2 ^ (h + 2) - 2 ^ (h + 1) = 2 ^ (h + 1) := by omega
      rw [hsub, repBuildHeapOctave_perfect_end tau h (start + 2 ^ (h + 1))]
      rfl

def sumOverPow2 (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | d + 1 => sumOverPow2 (fun k => f (2 * k)) d + sumOverPow2 (fun k => f (2 * k + 1)) d

theorem sumOverPow2_congr {f g : Nat → Nat} : ∀ d : Nat,
    (∀ x, x < 2 ^ d → f x = g x) → sumOverPow2 f d = sumOverPow2 g d
  | 0, h => h 0 (by decide)
  | d + 1, h => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      simp only [sumOverPow2]
      rw [sumOverPow2_congr d (fun k hk => h (2 * k) (by omega)),
          sumOverPow2_congr d (fun k hk => h (2 * k + 1) (by omega))]

theorem sumOverPow2_zero : ∀ d : Nat, sumOverPow2 (fun _ => 0) d = 0
  | 0 => rfl
  | d + 1 => by simp [sumOverPow2, sumOverPow2_zero d]

theorem sumOverPow2_add (f g : Nat → Nat) : ∀ d : Nat,
    sumOverPow2 (fun x => f x + g x) d = sumOverPow2 f d + sumOverPow2 g d
  | 0 => rfl
  | d + 1 => by
      simp only [sumOverPow2, sumOverPow2_add (fun k => f (2 * k)) (fun k => g (2 * k)) d,
        sumOverPow2_add (fun k => f (2 * k + 1)) (fun k => g (2 * k + 1)) d]
      omega

theorem sumOverPow2_eq_zero {f : Nat → Nat} (h : ∀ x, f x = 0) : ∀ d : Nat, sumOverPow2 f d = 0
  | 0 => h 0
  | d + 1 => by
      simp [sumOverPow2, sumOverPow2_eq_zero (fun k => h (2 * k)) d,
        sumOverPow2_eq_zero (fun k => h (2 * k + 1)) d]

theorem sumOverPow2_shift_pow2 (f : Nat → Nat) : ∀ d : Nat,
    sumOverPow2 f (d + 1) = sumOverPow2 f d + sumOverPow2 (fun k => f (k + 2 ^ d)) d
  | 0 => by simp [sumOverPow2]
  | d + 1 => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      conv => lhs; rw [sumOverPow2]
      rw [sumOverPow2_shift_pow2 (fun k => f (2 * k)) d,
          sumOverPow2_shift_pow2 (fun k => f (2 * k + 1)) d]
      have h1 : (fun k => f (2 * (k + 2 ^ d))) = (fun k => f (2 * k + 2 ^ (d + 1))) := by
        funext k; exact congrArg f (by omega)
      have h2 : (fun k => f (2 * (k + 2 ^ d) + 1)) = (fun k => f (2 * k + 1 + 2 ^ (d + 1))) := by
        funext k; exact congrArg f (by omega)
      rw [h1, h2]
      have hR1 : sumOverPow2 f (d + 1) =
          sumOverPow2 (fun k => f (2 * k)) d + sumOverPow2 (fun k => f (2 * k + 1)) d := by
        rw [sumOverPow2]
      have hR2 : sumOverPow2 (fun k => f (k + 2 ^ (d + 1))) (d + 1) =
          sumOverPow2 (fun k => f (2 * k + 2 ^ (d + 1))) d +
          sumOverPow2 (fun k => f (2 * k + 1 + 2 ^ (d + 1))) d := by
        rw [sumOverPow2]
      rw [hR1, hR2]
      omega

theorem sumOverPow2_rotR1 (f : Nat → Nat) : ∀ tau : Nat,
    sumOverPow2 (fun x => f (rotR1 tau x)) tau = sumOverPow2 f tau
  | 0 => rfl
  | d + 1 => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      conv => lhs; rw [sumOverPow2]
      have hL : sumOverPow2 (fun k => f (rotR1 (d + 1) (2 * k))) d = sumOverPow2 f d := by
        apply sumOverPow2_congr d; intro k hk
        have hlt : 2 * k < 2 ^ (d + 1) := by omega
        have hm0 : (2 * k) % 2 = 0 := by omega
        have hd0 : (2 * k) / 2 = k := by omega
        rw [rotR1]; simp only [Nat.mod_eq_of_lt hlt, hm0, hd0, Nat.zero_mul, Nat.add_zero]
      have hR : sumOverPow2 (fun k => f (rotR1 (d + 1) (2 * k + 1))) d =
          sumOverPow2 (fun k => f (k + 2 ^ d)) d := by
        apply sumOverPow2_congr d; intro k hk
        have hlt : 2 * k + 1 < 2 ^ (d + 1) := by omega
        have hm1 : (2 * k + 1) % 2 = 1 := by omega
        have hd0 : (2 * k + 1) / 2 = k := by omega
        rw [rotR1]; simp only [Nat.mod_eq_of_lt hlt, hm1, hd0, Nat.one_mul]
      rw [hL, hR, ← sumOverPow2_shift_pow2 f d]

theorem sumOverPow2_rotL1 (f : Nat → Nat) (tau : Nat) :
    sumOverPow2 (fun x => f (rotL1 tau x)) tau = sumOverPow2 f tau := by
  have h1 := sumOverPow2_rotR1 (fun y => f (rotL1 tau y)) tau
  have h2 : sumOverPow2 (fun x => f (rotL1 tau (rotR1 tau x))) tau = sumOverPow2 f tau := by
    apply sumOverPow2_congr tau; intro x hx
    rw [rotL1_rotR1 tau x hx]
  exact h1.symm.trans h2

theorem sumDisjointOp_eq_sumOverPow2 (op : Nat → Nat → Nat) (f g : Nat → Nat) :
    ∀ (d S : Nat),
      sumDisjointOp op f g d S =
      sumOverPow2 (fun a => sumOverPow2 (fun b =>
        if (a &&& b == 0) && (a ||| b == S) then op (f a) (g b) else 0) d) d
  | 0, S => by
      simp only [sumDisjointOp, sumOverPow2]
      by_cases hS : S = 0
      · subst hS; simp
      · have hSf : (0 == S) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e).symm)
        have hSf2 : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
        simp [hSf, hSf2]
  | d + 1, S => by
      simp only [sumDisjointOp]
      conv => rhs; rw [sumOverPow2]
      have hsplit : ∀ a b : Nat,
          ((a &&& b == 0) && (a ||| b == S)) =
            ((if S % 2 == 0 then (a % 2 == 0) && (b % 2 == 0)
              else ((a % 2 == 1) && (b % 2 == 0)) || ((a % 2 == 0) && (b % 2 == 1))) &&
             (((a / 2) &&& (b / 2) == 0) && ((a / 2) ||| (b / 2) == S / 2))) :=
        fun a b => disjoint_or_bit_decomp a b S
      have h00 : ∀ ka kb, (2 * ka) % 2 = 0 ∧ (2 * ka) / 2 = ka ∧ (2 * kb) % 2 = 0 ∧ (2 * kb) / 2 = kb := by
        intro ka kb; omega
      have h10 : ∀ ka kb, (2 * ka + 1) % 2 = 1 ∧ (2 * ka + 1) / 2 = ka ∧ (2 * kb) % 2 = 0 ∧ (2 * kb) / 2 = kb := by
        intro ka kb; omega
      have h01 : ∀ ka kb, (2 * ka) % 2 = 0 ∧ (2 * ka) / 2 = ka ∧ (2 * kb + 1) % 2 = 1 ∧ (2 * kb + 1) / 2 = kb := by
        intro ka kb; omega
      have h11 : ∀ ka kb, (2 * ka + 1) % 2 = 1 ∧ (2 * ka + 1) / 2 = ka ∧ (2 * kb + 1) % 2 = 1 ∧ (2 * kb + 1) / 2 = kb := by
        intro ka kb; omega
      by_cases hS : S % 2 = 0
      · have hSb : (S % 2 == 0) = true := Nat.beq_eq.mpr hS
        simp only [hSb, ↓reduceIte]
        rw [sumDisjointOp_eq_sumOverPow2 op (fun k => f (2 * k)) (fun k => g (2 * k)) d (S / 2)]
        have hka0 : sumOverPow2 (fun ka => sumOverPow2 (fun kb =>
            if ((2 * ka) &&& (2 * kb + 1) == 0) && ((2 * ka) ||| (2 * kb + 1) == S)
            then op (f (2 * ka)) (g (2 * kb + 1)) else 0) d) d = 0 :=
          sumOverPow2_eq_zero (fun ka => sumOverPow2_eq_zero (fun kb => by
            rw [hsplit, hSb]; simp [h01 ka kb]) d) d
        have hka1a : sumOverPow2 (fun ka => sumOverPow2 (fun kb =>
            if ((2 * ka + 1) &&& (2 * kb) == 0) && ((2 * ka + 1) ||| (2 * kb) == S)
            then op (f (2 * ka + 1)) (g (2 * kb)) else 0) d) d = 0 :=
          sumOverPow2_eq_zero (fun ka => sumOverPow2_eq_zero (fun kb => by
            rw [hsplit, hSb]; simp [h10 ka kb]) d) d
        have hka1b : sumOverPow2 (fun ka => sumOverPow2 (fun kb =>
            if ((2 * ka + 1) &&& (2 * kb + 1) == 0) && ((2 * ka + 1) ||| (2 * kb + 1) == S)
            then op (f (2 * ka + 1)) (g (2 * kb + 1)) else 0) d) d = 0 :=
          sumOverPow2_eq_zero (fun ka => sumOverPow2_eq_zero (fun kb => by
            rw [hsplit, hSb]; simp [h11 ka kb]) d) d
        have hka00 : ∀ ka kb,
            (((2 * ka) &&& (2 * kb) == 0) && ((2 * ka) ||| (2 * kb) == S)) =
            ((ka &&& kb == 0) && (ka ||| kb == S / 2)) := fun ka kb => by
          rw [hsplit, hSb]; simp [h00 ka kb]
        have h0 : sumOverPow2 (fun ka =>
            sumOverPow2 (fun kb => if (2 * ka &&& 2 * kb == 0) && (2 * ka ||| 2 * kb == S) then op (f (2 * ka)) (g (2 * kb)) else 0) d +
            sumOverPow2 (fun kb => if (2 * ka &&& (2 * kb + 1) == 0) && (2 * ka ||| (2 * kb + 1) == S) then op (f (2 * ka)) (g (2 * kb + 1)) else 0) d) d +
            sumOverPow2 (fun ka =>
            sumOverPow2 (fun kb => if ((2 * ka + 1) &&& 2 * kb == 0) && ((2 * ka + 1) ||| 2 * kb == S) then op (f (2 * ka + 1)) (g (2 * kb)) else 0) d +
            sumOverPow2 (fun kb => if ((2 * ka + 1) &&& (2 * kb + 1) == 0) && ((2 * ka + 1) ||| (2 * kb + 1) == S) then op (f (2 * ka + 1)) (g (2 * kb + 1)) else 0) d) d =
            sumOverPow2 (fun ka => sumOverPow2 (fun kb =>
              if (ka &&& kb == 0) && (ka ||| kb == S / 2) then op (f (2 * ka)) (g (2 * kb)) else 0) d) d := by
          rw [sumOverPow2_add, sumOverPow2_add, hka0, hka1a, hka1b]
          simp only [hka00, Nat.add_zero]
        exact h0.symm
      · have hSb : (S % 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
        simp only [hSb, Bool.false_eq_true, ↓reduceIte]
        rw [sumDisjointOp_eq_sumOverPow2 op (fun k => f (2 * k + 1)) (fun k => g (2 * k)) d (S / 2),
            sumDisjointOp_eq_sumOverPow2 op (fun k => f (2 * k)) (fun k => g (2 * k + 1)) d (S / 2)]
        have hka00 : sumOverPow2 (fun ka => sumOverPow2 (fun kb =>
            if ((2 * ka) &&& (2 * kb) == 0) && ((2 * ka) ||| (2 * kb) == S)
            then op (f (2 * ka)) (g (2 * kb)) else 0) d) d = 0 :=
          sumOverPow2_eq_zero (fun ka => sumOverPow2_eq_zero (fun kb => by
            rw [hsplit, hSb]; simp [h00 ka kb]) d) d
        have hka11 : sumOverPow2 (fun ka => sumOverPow2 (fun kb =>
            if ((2 * ka + 1) &&& (2 * kb + 1) == 0) && ((2 * ka + 1) ||| (2 * kb + 1) == S)
            then op (f (2 * ka + 1)) (g (2 * kb + 1)) else 0) d) d = 0 :=
          sumOverPow2_eq_zero (fun ka => sumOverPow2_eq_zero (fun kb => by
            rw [hsplit, hSb]; simp [h11 ka kb]) d) d
        have hka01 : ∀ ka kb,
            (((2 * ka) &&& (2 * kb + 1) == 0) && ((2 * ka) ||| (2 * kb + 1) == S)) =
            ((ka &&& kb == 0) && (ka ||| kb == S / 2)) := fun ka kb => by
          rw [hsplit, hSb]; simp [h01 ka kb]
        have hka10 : ∀ ka kb,
            (((2 * ka + 1) &&& (2 * kb) == 0) && ((2 * ka + 1) ||| (2 * kb) == S)) =
            ((ka &&& kb == 0) && (ka ||| kb == S / 2)) := fun ka kb => by
          rw [hsplit, hSb]; simp [h10 ka kb]
        have h1 : sumOverPow2 (fun ka =>
            sumOverPow2 (fun kb => if (2 * ka &&& 2 * kb == 0) && (2 * ka ||| 2 * kb == S) then op (f (2 * ka)) (g (2 * kb)) else 0) d +
            sumOverPow2 (fun kb => if (2 * ka &&& (2 * kb + 1) == 0) && (2 * ka ||| (2 * kb + 1) == S) then op (f (2 * ka)) (g (2 * kb + 1)) else 0) d) d +
            sumOverPow2 (fun ka =>
            sumOverPow2 (fun kb => if ((2 * ka + 1) &&& 2 * kb == 0) && ((2 * ka + 1) ||| 2 * kb == S) then op (f (2 * ka + 1)) (g (2 * kb)) else 0) d +
            sumOverPow2 (fun kb => if ((2 * ka + 1) &&& (2 * kb + 1) == 0) && ((2 * ka + 1) ||| (2 * kb + 1) == S) then op (f (2 * ka + 1)) (g (2 * kb + 1)) else 0) d) d =
            sumOverPow2 (fun ka => sumOverPow2 (fun kb =>
              if (ka &&& kb == 0) && (ka ||| kb == S / 2) then op (f (2 * ka + 1)) (g (2 * kb)) else 0) d) d +
            sumOverPow2 (fun ka => sumOverPow2 (fun kb =>
              if (ka &&& kb == 0) && (ka ||| kb == S / 2) then op (f (2 * ka)) (g (2 * kb + 1)) else 0) d) d := by
          rw [sumOverPow2_add, sumOverPow2_add, hka00, hka11]
          simp only [hka01, hka10, Nat.zero_add, Nat.add_zero]
          exact Nat.add_comm _ _
        exact h1.symm

theorem sumDisjointOp_rotR1 (op : Nat → Nat → Nat) (f g : Nat → Nat) (tau S : Nat)
    (hS : S < 2 ^ tau) :
    sumDisjointOp op (fun a => f (rotR1 tau a)) (fun b => g (rotR1 tau b)) tau S =
    sumDisjointOp op f g tau (rotR1 tau S) := by
  rw [sumDisjointOp_eq_sumOverPow2, sumDisjointOp_eq_sumOverPow2]
  conv => rhs; rw [← sumOverPow2_rotR1 _ tau]
  apply sumOverPow2_congr tau; intro a ha
  conv => rhs; rw [← sumOverPow2_rotR1 _ tau]
  apply sumOverPow2_congr tau; intro b hb
  have ha' := rotR1_lt tau a
  have hb' := rotR1_lt tau b
  have hdisj : (a &&& b == 0) = (rotR1 tau a &&& rotR1 tau b == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    have hrot := rotL1_disjoint_iff tau (rotR1 tau a) (rotR1 tau b) ha' hb'
    rw [rotL1_rotR1 tau a ha, rotL1_rotR1 tau b hb] at hrot
    exact hrot
  have hor : (a ||| b == S) = (rotR1 tau a ||| rotR1 tau b == rotR1 tau S) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    constructor
    · intro h
      have hl : rotL1 tau (rotR1 tau a ||| rotR1 tau b) = a ||| b := by
        rw [rotL1_lor, rotL1_rotR1 tau a ha, rotL1_rotR1 tau b hb]
      rw [← h, ← hl, rotR1_rotL1 tau _ (Nat.or_lt_two_pow ha' hb')]
    · intro h
      have hl := congrArg (rotL1 tau) h
      rw [rotL1_lor, rotL1_rotR1 tau a ha, rotL1_rotR1 tau b hb, rotL1_rotR1 tau S hS] at hl
      exact hl
  rw [hdisj, hor]

theorem rotR1_eq_zero_iff (tau S : Nat) (hS : S < 2 ^ tau) :
    (rotR1 tau S == 0) = (S == 0) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  constructor
  · intro h
    have hl := congrArg (rotL1 tau) h
    rw [rotL1_rotR1 tau S hS] at hl
    cases tau with
    | zero => simp at hS; exact hS
    | succ tau' => simp [rotL1] at hl; exact hl
  · intro h; subst h
    cases tau with
    | zero => rfl
    | succ tau' => simp [rotR1]

theorem repTreeDP_shiftTree1 (tau : Nat) :
    ∀ (t : RepBinTree) (_ : AllLabelsBelow tau t) (S c : Nat), S < 2 ^ tau →
      repTreeDP tau (shiftTree1 tau t) S c = repTreeDP tau t (rotR1 tau S) c
  | .leaf r, hr, S, c, hS => by
      simp only [shiftTree1, repTreeDP]
      have hbeq : (S == 1 <<< ((r + 1) % tau)) = (rotR1 tau S == 1 <<< r) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        constructor
        · intro h; subst h
          have hpow : rotL1 tau (1 <<< r) = 1 <<< ((r + 1) % tau) := rotL1_pow2 tau r hr
          rw [← hpow, rotR1_rotL1 tau _ (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact pow2_strict_mono hr)]
        · intro h
          have hl := congrArg (rotL1 tau) h
          rw [rotL1_rotR1 tau S hS, rotL1_pow2 tau r hr] at hl
          exact hl
      rw [hbeq]
  | .node l r, ⟨hl, hr⟩, S, c, hS => by
      simp only [shiftTree1, repTreeDP]
      rw [rotR1_eq_zero_iff tau S hS]
      by_cases hS0 : S = 0
      · subst hS0; simp
      · have hS0f : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => hS0 (Nat.beq_eq.mp e))
        simp only [hS0f, Bool.false_eq_true, ↓reduceIte]
        have hSingle : (match c with
            | 0 => 0
            | c' + 1 => repTreeDP tau (shiftTree1 tau l) S c' + repTreeDP tau (shiftTree1 tau r) S c') =
            (match c with
            | 0 => 0
            | c' + 1 => repTreeDP tau l (rotR1 tau S) c' + repTreeDP tau r (rotR1 tau S) c') := by
          cases c with
          | zero => rfl
          | succ c' => dsimp only; rw [repTreeDP_shiftTree1 tau l hl S c' hS, repTreeDP_shiftTree1 tau r hr S c' hS]
        have hBoth : sumOverCNat (fun cL => sumDisjointOp Nat.mul
              (fun sL => repTreeDP tau (shiftTree1 tau l) sL cL)
              (fun sR => repTreeDP tau (shiftTree1 tau r) sR (c - cL)) tau S) c =
            sumOverCNat (fun cL => sumDisjointOp Nat.mul
              (fun sL => repTreeDP tau l sL cL)
              (fun sR => repTreeDP tau r sR (c - cL)) tau (rotR1 tau S)) c := by
          apply sumOverCNat_congr; intro cL
          rw [sumDisjointOp_congr Nat.mul tau S
                (fun sL hsL => repTreeDP_shiftTree1 tau l hl sL cL hsL)
                (fun sR hsR => repTreeDP_shiftTree1 tau r hr sR (c - cL) hsR)]
          exact sumDisjointOp_rotR1 Nat.mul
            (fun sL => repTreeDP tau l sL cL) (fun sR => repTreeDP tau r sR (c - cL)) tau S hS
        rw [hSingle, hBoth]

theorem repTreeDP_shiftTree (tau : Nat) (htau : 1 ≤ tau) (t : RepBinTree) (ht : AllLabelsBelow tau t) :
    ∀ (sh S c : Nat), S < 2 ^ tau →
      repTreeDP tau (shiftTree tau sh t) S c = repTreeDP tau t (rotR tau sh S) c
  | 0, S, c, hS => by simp [shiftTree, rotR, Nat.mod_eq_of_lt hS]
  | sh + 1, S, c, hS => by
      simp only [shiftTree]
      rw [repTreeDP_shiftTree1 tau (shiftTree tau sh t) (allLabelsBelow_shiftTree htau t ht sh) S c hS,
          repTreeDP_shiftTree tau htau t ht sh (rotR1 tau S) c (rotR1_lt tau S),
          rotR_succ_inner]

theorem rotR1_ne_zero {tau S : Nat} (hS1 : 1 ≤ S) (hSlt : S < 2 ^ tau) : 1 ≤ rotR1 tau S := by
  have h0 := rotR1_eq_zero_iff tau S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  rw [hSf] at h0
  have hne : rotR1 tau S ≠ 0 := fun e => by rw [e] at h0; contradiction
  omega

theorem rotR_ne_zero (tau : Nat) : ∀ {sh S : Nat}, 1 ≤ S → S < 2 ^ tau → 1 ≤ rotR tau sh S
  | 0, S, h1, hlt => by simpa [rotR, Nat.mod_eq_of_lt hlt] using h1
  | sh + 1, S, h1, hlt => rotR1_ne_zero (rotR_ne_zero tau h1 hlt) (rotR_lt tau sh S)

/-! ### `z = 1/2` Dyadic Chernoff (`ZHUpper`) -/

def phi12Sum (f : Nat → Nat) (N : Nat) : Nat → Nat
  | 0 => f 0 * 2 ^ N
  | k + 1 => phi12Sum f N k + f (k + 1) * 2 ^ (N - (k + 1))

def phi12 (tau H : Nat) (t : RepBinTree) (S : Nat) : Nat :=
  phi12Sum (fun c => repTreeDP tau t S c) (tau * H) (tau * H)

theorem phi12Sum_eq_sumOverCNat (f : Nat → Nat) (N : Nat) :
    ∀ K : Nat, phi12Sum f N K = sumOverCNat (fun c => f c * 2 ^ (N - c)) K
  | 0 => rfl
  | K + 1 => by
      simp only [phi12Sum, sumOverCNat, phi12Sum_eq_sumOverCNat f N K]; omega

theorem phi12Sum_congr_le {f g : Nat → Nat} (N : Nat) : ∀ K : Nat,
    (∀ c, c ≤ K → f c = g c) → phi12Sum f N K = phi12Sum g N K
  | 0, h => by simp [phi12Sum, h 0 (Nat.le_refl 0)]
  | K + 1, h => by
      simp only [phi12Sum, h (K + 1) (Nat.le_refl _),
        phi12Sum_congr_le N K (fun c hc => h c (by omega))]

theorem phi12Sum_add (f g : Nat → Nat) (N : Nat) : ∀ K : Nat,
    phi12Sum (fun c => f c + g c) N K = phi12Sum f N K + phi12Sum g N K
  | 0 => by simp [phi12Sum, Nat.add_mul]
  | K + 1 => by simp only [phi12Sum, Nat.add_mul, phi12Sum_add f g N K]; omega

theorem phi12Sum_le_of_le (f : Nat → Nat) (N : Nat) : ∀ (b a : Nat),
    a ≤ b → phi12Sum f N a ≤ phi12Sum f N b
  | 0, a, h => by
      have : a = 0 := by omega
      rw [this]; exact Nat.le_refl _
  | b + 1, a, h => by
      by_cases heq : a = b + 1
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_trans (phi12Sum_le_of_le f N b a (by omega)) (by simp [phi12Sum])

theorem phi12Sum_zero_after (f : Nat → Nat) (N : Nat) (h0 : ∀ c, 1 ≤ c → f c = 0) :
    ∀ K : Nat, phi12Sum f N K = f 0 * 2 ^ N
  | 0 => rfl
  | K + 1 => by simp [phi12Sum, h0 (K + 1) (by omega), phi12Sum_zero_after f N h0 K]

theorem phi12Sum_shift_eq (f : Nat → Nat) (N : Nat) : ∀ K : Nat,
    K + 1 ≤ N →
    2 * phi12Sum (fun c => match c with | 0 => 0 | c' + 1 => f c') N (K + 1) = phi12Sum f N K
  | 0, hK => by
      simp only [phi12Sum, Nat.zero_mul, Nat.zero_add]
      have hsub : N = (N - 1) + 1 := by omega
      conv => rhs; rw [hsub, Nat.pow_succ]
      calc 2 * (f 0 * 2 ^ (N - 1))
        _ = f 0 * (2 * 2 ^ (N - 1)) := Nat.mul_left_comm 2 (f 0) (2 ^ (N - 1))
        _ = f 0 * (2 ^ (N - 1) * 2) := by rw [Nat.mul_comm 2]
  | K + 1, hK => by
      have ih := phi12Sum_shift_eq f N K (by omega)
      simp only [phi12Sum, Nat.mul_add] at ih ⊢
      rw [ih]
      congr 1
      have hsub : N - (K + 1) = (N - (K + 2)) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      calc 2 * (f (K + 1) * 2 ^ (N - (K + 2)))
        _ = f (K + 1) * (2 * 2 ^ (N - (K + 2))) := Nat.mul_left_comm 2 (f (K + 1)) (2 ^ (N - (K + 2)))
        _ = f (K + 1) * (2 ^ (N - (K + 2)) * 2) := by rw [Nat.mul_comm 2]

theorem phi12Sum_single_bound (f : Nat → Nat) (N : Nat) (hN : 1 ≤ N) :
    2 * phi12Sum (fun c => match c with | 0 => 0 | c' + 1 => f c') N N ≤ phi12Sum f N N := by
  have h1 : N = (N - 1) + 1 := by omega
  conv => lhs; rhs; arg 3; rw [h1]
  rw [phi12Sum_shift_eq f N (N - 1) (by omega)]
  exact phi12Sum_le_of_le f N N (N - 1) (by omega)

theorem sumOverCNat_congr_le {f g : Nat → Nat} : ∀ n : Nat,
    (∀ c, c ≤ n → f c = g c) → sumOverCNat f n = sumOverCNat g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
      simp only [sumOverCNat, h (n + 1) (Nat.le_refl _),
        sumOverCNat_congr_le n (fun c hc => h c (by omega))]

theorem sumOverCNat_le_of_le (f : Nat → Nat) : ∀ (b a : Nat),
    a ≤ b → sumOverCNat f a ≤ sumOverCNat f b
  | 0, a, h => by
      have : a = 0 := by omega
      rw [this]; exact Nat.le_refl _
  | b + 1, a, h => by
      by_cases heq : a = b + 1
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_trans (sumOverCNat_le_of_le f b a (by omega)) (by simp [sumOverCNat])

theorem sumOverCNat_diag_swap (f g : Nat → Nat) : ∀ K : Nat,
    sumOverCNat (fun c => sumOverCNat (fun cL => f cL * g (c - cL)) c) K =
    sumOverCNat (fun a => f a * sumOverCNat g (K - a)) K
  | 0 => by simp [sumOverCNat]
  | K + 1 => by
      have ih := sumOverCNat_diag_swap f g K
      have h1 : sumOverCNat (fun a => f a * sumOverCNat g (K + 1 - a)) (K + 1) =
          f (K + 1) * g 0 +
          sumOverCNat (fun a => f a * g (K + 1 - a) + f a * sumOverCNat g (K - a)) K := by
        simp only [sumOverCNat, Nat.sub_self]
        congr 1
        apply sumOverCNat_congr_le K; intro a ha
        rw [show K + 1 - a = (K - a) + 1 by omega]
        simp only [sumOverCNat, Nat.mul_add]
      rw [h1, sumOverCNat_add, ← ih]
      simp only [sumOverCNat, Nat.sub_self]
      omega

theorem sumDiag_le_mul (f g : Nat → Nat) (K : Nat) :
    sumOverCNat (fun c => sumOverCNat (fun cL => f cL * g (c - cL)) c) K ≤
    sumOverCNat f K * sumOverCNat g K := by
  rw [sumOverCNat_diag_swap]
  have h1 : sumOverCNat (fun a => f a * sumOverCNat g (K - a)) K ≤
      sumOverCNat (fun a => f a * sumOverCNat g K) K := by
    apply sumOverCNat_mono; intro a _
    exact Nat.mul_le_mul_left _ (sumOverCNat_le_of_le g K (K - a) (by omega))
  rw [sumOverCNat_mul_right f (sumOverCNat g K) K]
  exact h1

theorem phi12_sumDiag_le (A B : Nat → Nat) (N : Nat) :
    phi12Sum (fun c => sumOverCNat (fun cL => A cL * B (c - cL)) c) N N * 2 ^ N ≤
    phi12Sum A N N * phi12Sum B N N := by
  rw [phi12Sum_eq_sumOverCNat, sumOverCNat_mul_right]
  have hcon : sumOverCNat (fun c => sumOverCNat (fun cL => A cL * B (c - cL)) c * 2 ^ (N - c) * 2 ^ N) N =
      sumOverCNat (fun c => sumOverCNat (fun cL => (A cL * 2 ^ (N - cL)) * (B (c - cL) * 2 ^ (N - (c - cL)))) c) N := by
    apply sumOverCNat_congr_le N; intro c hc
    rw [Nat.mul_assoc, sumOverCNat_mul_right]
    apply sumOverCNat_congr_le c; intro cL hcL
    have hexp : 2 ^ (N - c) * 2 ^ N = 2 ^ (N - cL) * 2 ^ (N - (c - cL)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    calc A cL * B (c - cL) * (2 ^ (N - c) * 2 ^ N)
      _ = A cL * B (c - cL) * (2 ^ (N - cL) * 2 ^ (N - (c - cL))) := by rw [hexp]
      _ = A cL * 2 ^ (N - cL) * (B (c - cL) * 2 ^ (N - (c - cL))) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (B (c - cL)) (2 ^ (N - cL)), ← Nat.mul_assoc]
  rw [hcon, phi12Sum_eq_sumOverCNat A N N, phi12Sum_eq_sumOverCNat B N N]
  exact sumDiag_le_mul (fun a => A a * 2 ^ (N - a)) (fun b => B b * 2 ^ (N - b)) N

theorem phi12_sumDisjointOp_le (F G : Nat → Nat → Nat) (N : Nat) :
    ∀ (d S : Nat),
      phi12Sum (fun c => sumOverCNat (fun cL =>
        sumDisjointOp Nat.mul (fun sL => F sL cL) (fun sR => G sR (c - cL)) d S) c) N N * 2 ^ N ≤
      sumDisjointOp Nat.mul (fun sL => phi12Sum (F sL) N N) (fun sR => phi12Sum (G sR) N N) d S
  | 0, S => by
      simp only [sumDisjointOp]
      by_cases hS : S = 0
      · subst hS; simp only [beq_self_eq_true, ↓reduceIte]
        exact phi12_sumDiag_le (F 0) (G 0) N
      · have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
        simp only [hSf, Bool.false_eq_true, ↓reduceIte]
        have hz : phi12Sum (fun c => sumOverCNat (fun _ => 0) c) N N = 0 := by
          rw [phi12Sum_eq_sumOverCNat]
          have hc : ∀ k, sumOverCNat (fun _ => 0) k = 0 := by
            intro k; induction k with | zero => rfl | succ k' ih => simp [sumOverCNat, ih]
          have hc2 : ∀ M, sumOverCNat (fun c => sumOverCNat (fun _ => 0) c * 2 ^ (N - c)) M = 0 := by
            intro M; induction M with | zero => simp [sumOverCNat] | succ M' _ => simp [sumOverCNat, hc]
          exact hc2 N
        rw [hz, Nat.zero_mul]; exact Nat.le_refl 0
  | d + 1, S => by
      simp only [sumDisjointOp]
      split
      · exact phi12_sumDisjointOp_le (fun k => F (2 * k)) (fun k => G (2 * k)) N d (S / 2)
      · have hcon : phi12Sum (fun c => sumOverCNat (fun cL =>
            sumDisjointOp Nat.mul (fun k => F (2 * k + 1) cL) (fun k => G (2 * k) (c - cL)) d (S / 2) +
            sumDisjointOp Nat.mul (fun k => F (2 * k) cL) (fun k => G (2 * k + 1) (c - cL)) d (S / 2)) c) N N =
            phi12Sum (fun c => sumOverCNat (fun cL =>
              sumDisjointOp Nat.mul (fun k => F (2 * k + 1) cL) (fun k => G (2 * k) (c - cL)) d (S / 2)) c) N N +
            phi12Sum (fun c => sumOverCNat (fun cL =>
              sumDisjointOp Nat.mul (fun k => F (2 * k) cL) (fun k => G (2 * k + 1) (c - cL)) d (S / 2)) c) N N := by
          rw [← phi12Sum_add]
          apply phi12Sum_congr_le N; intro c _
          exact sumOverCNat_add _ _ c
        rw [hcon, Nat.add_mul]
        exact Nat.add_le_add
          (phi12_sumDisjointOp_le (fun k => F (2 * k + 1)) (fun k => G (2 * k)) N d (S / 2))
          (phi12_sumDisjointOp_le (fun k => F (2 * k)) (fun k => G (2 * k + 1)) N d (S / 2))

theorem sumDisjointOp_mul_left (a : Nat) (f g : Nat → Nat) : ∀ (d S : Nat),
    sumDisjointOp Nat.mul (fun x => a * f x) g d S = a * sumDisjointOp Nat.mul f g d S
  | 0, S => by
      simp only [sumDisjointOp]
      split
      · change a * f 0 * g 0 = a * (f 0 * g 0)
        exact Nat.mul_assoc a (f 0) (g 0)
      · simp
  | d + 1, S => by
      simp only [sumDisjointOp]
      split
      · exact sumDisjointOp_mul_left a (fun k => f (2 * k)) (fun k => g (2 * k)) d (S / 2)
      · rw [sumDisjointOp_mul_left a (fun k => f (2 * k + 1)) (fun k => g (2 * k)) d (S / 2),
            sumDisjointOp_mul_left a (fun k => f (2 * k)) (fun k => g (2 * k + 1)) d (S / 2),
            Nat.mul_add]

theorem sumDisjointOp_mul_right (b : Nat) (f g : Nat → Nat) : ∀ (d S : Nat),
    sumDisjointOp Nat.mul f (fun y => b * g y) d S = b * sumDisjointOp Nat.mul f g d S
  | 0, S => by
      simp only [sumDisjointOp]
      split
      · change f 0 * (b * g 0) = b * (f 0 * g 0)
        rw [Nat.mul_left_comm]
      · simp
  | d + 1, S => by
      simp only [sumDisjointOp]
      split
      · exact sumDisjointOp_mul_right b (fun k => f (2 * k)) (fun k => g (2 * k)) d (S / 2)
      · rw [sumDisjointOp_mul_right b (fun k => f (2 * k + 1)) (fun k => g (2 * k)) d (S / 2),
            sumDisjointOp_mul_right b (fun k => f (2 * k)) (fun k => g (2 * k + 1)) d (S / 2),
            Nat.mul_add]

theorem sumDisjointOp_mono (op1 op2 : Nat → Nat → Nat) (f1 f2 g1 g2 : Nat → Nat)
    (hop : ∀ a1 a2 b1 b2, a1 ≤ a2 → b1 ≤ b2 → op1 a1 b1 ≤ op2 a2 b2) :
    ∀ (d S : Nat),
      (∀ x, x < 2 ^ d → f1 x ≤ f2 x) →
      (∀ y, y < 2 ^ d → g1 y ≤ g2 y) →
      sumDisjointOp op1 f1 g1 d S ≤ sumDisjointOp op2 f2 g2 d S
  | 0, S, hf, hg => by
      simp only [sumDisjointOp]
      split
      · exact hop _ _ _ _ (hf 0 (by decide)) (hg 0 (by decide))
      · exact Nat.le_refl 0
  | d + 1, S, hf, hg => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      simp only [sumDisjointOp]
      split
      · exact sumDisjointOp_mono op1 op2 (fun k => f1 (2 * k)) (fun k => f2 (2 * k))
          (fun k => g1 (2 * k)) (fun k => g2 (2 * k)) hop d (S / 2)
          (fun k hk => hf (2 * k) (by omega)) (fun k hk => hg (2 * k) (by omega))
      · exact Nat.add_le_add
          (sumDisjointOp_mono op1 op2 (fun k => f1 (2 * k + 1)) (fun k => f2 (2 * k + 1))
            (fun k => g1 (2 * k)) (fun k => g2 (2 * k)) hop d (S / 2)
            (fun k hk => hf (2 * k + 1) (by omega)) (fun k hk => hg (2 * k) (by omega)))
          (sumDisjointOp_mono op1 op2 (fun k => f1 (2 * k)) (fun k => f2 (2 * k))
            (fun k => g1 (2 * k + 1)) (fun k => g2 (2 * k + 1)) hop d (S / 2)
            (fun k hk => hf (2 * k) (by omega)) (fun k hk => hg (2 * k + 1) (by omega)))

def ZHUpper (tau : Nat) (tbl : Trie) (t : RepBinTree) : Prop :=
  TrieWF tau tbl ∧
  ∀ H S : Nat, treeHeight (repForget t) ≤ H → 1 ≤ S → S < 2 ^ tau →
    pow2_80 * phi12 tau H t S ≤ 2 ^ (tau * H) * trieGet tau tbl S

def zhLeaf (tau r : Nat) : Trie :=
  trieOfFn tau (fun S => if S == (1 <<< r) then pow2_80 else 0)

theorem zhLeaf_sound (tau r : Nat) (_hr : r < tau) : ZHUpper tau (zhLeaf tau r) (.leaf r) := by
  refine ⟨trieWF_trieOfFn tau _, fun H S _ hS1 hSlt => ?_⟩
  simp only [zhLeaf, trieGet_trieOfFn tau _ S hSlt]
  unfold phi12
  rw [phi12Sum_zero_after _ (tau * H) (fun c hc => by
    simp only [repTreeDP]
    have hcf : (c == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
    simp [hcf])]
  simp only [repTreeDP, beq_self_eq_true, Bool.and_true]
  split
  · rw [Nat.one_mul, Nat.mul_comm]; exact Nat.le_refl _
  · simp

def zhMulOp (a b : Nat) : Nat := (a * b + pow2_80 - 1) / pow2_80

theorem zhMulOp_zero_left (b : Nat) : zhMulOp 0 b = 0 := by
  unfold zhMulOp; simp only [Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_of_lt (by unfold pow2_80; decide)

theorem zhMulOp_zero_right (a : Nat) : zhMulOp a 0 = 0 := by
  unfold zhMulOp; simp only [Nat.mul_zero, Nat.zero_add]
  exact Nat.div_eq_of_lt (by unfold pow2_80; decide)

theorem mul_le_zhMulOp_mul (a b : Nat) : a * b ≤ zhMulOp a b * pow2_80 := by
  unfold zhMulOp
  have hpos : 0 < pow2_80 := by unfold pow2_80; decide
  have hdiv := Nat.div_add_mod (a * b + pow2_80 - 1) pow2_80
  have hmod : (a * b + pow2_80 - 1) % pow2_80 ≤ pow2_80 - 1 := by
    have := Nat.mod_lt (a * b + pow2_80 - 1) hpos; omega
  rw [Nat.mul_comm pow2_80] at hdiv
  omega

theorem phi12_zero (tau H : Nat) (t : RepBinTree) : phi12 tau H t 0 = 0 := by
  unfold phi12
  rw [phi12Sum_eq_sumOverCNat]
  have hz : ∀ M, sumOverCNat (fun c => repTreeDP tau t 0 c * 2 ^ (tau * H - c)) M = 0 := by
    intro M; induction M with
    | zero => simp [sumOverCNat, repTreeDP_zero]
    | succ m' ih => rw [sumOverCNat, repTreeDP_zero, Nat.zero_mul, Nat.zero_add]; exact ih
  exact hz (tau * H)

def zhStepFn (tau : Nat) (tL tR : Trie) (S : Nat) : Nat :=
  (trieGet tau tL S + trieGet tau tR S + 1) / 2 + sumSplits zhMulOp tau tL tR S

def zhNode (tau : Nat) (tL tR : Trie) : Trie :=
  trieOfFn tau (zhStepFn tau tL tR)

theorem zhComb_sound {tau : Nat} (htau : 1 ≤ tau) {l r : RepBinTree} {tL tR tbl : Trie}
    (hZL : ZHUpper tau tL l) (hZR : ZHUpper tau tR r)
    (hwf : TrieWF tau tbl)
    (hstep : ∀ S, 1 ≤ S → S < 2 ^ tau → zhStepFn tau tL tR S ≤ trieGet tau tbl S) :
    ZHUpper tau tbl (.node l r) := by
  rcases hZL with ⟨hwL, hZL⟩
  rcases hZR with ⟨hwR, hZR⟩
  refine ⟨hwf, fun H S hH hS1 hSlt => ?_⟩
  have hHl : treeHeight (repForget l) ≤ H := by
    simp only [repForget, treeHeight] at hH; omega
  have hHr : treeHeight (repForget r) ≤ H := by
    simp only [repForget, treeHeight] at hH; omega
  have hN1 : 1 ≤ tau * H := by
    simp only [repForget, treeHeight] at hH
    have : 1 ≤ H := by omega
    exact Nat.le_trans htau (Nat.le_mul_of_pos_right tau (by omega))
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  let N := tau * H
  let singleFn : Nat → Nat := fun c => match c with
    | 0 => 0
    | c' + 1 => repTreeDP tau l S c' + repTreeDP tau r S c'
  let bothFn : Nat → Nat := fun c => sumOverCNat
    (fun cL => sumDisjointOp Nat.mul
      (fun sL => repTreeDP tau l sL cL) (fun sR => repTreeDP tau r sR (c - cL)) tau S) c
  have hphi_split : phi12 tau H (.node l r) S = phi12Sum singleFn N N + phi12Sum bothFn N N := by
    unfold phi12
    rw [← phi12Sum_add]
    apply phi12Sum_congr_le N; intro c _
    simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte]; rfl
  have hSingle_bound : pow2_80 * phi12Sum singleFn N N ≤
      2 ^ N * ((trieGet tau tL S + trieGet tau tR S + 1) / 2) := by
    have h2 : 2 * phi12Sum singleFn N N ≤ phi12 tau H l S + phi12 tau H r S := by
      have h1 := phi12Sum_single_bound (fun c => repTreeDP tau l S c + repTreeDP tau r S c) N hN1
      simpa only [singleFn, phi12, phi12Sum_add] using h1
    have hmul : 2 * (pow2_80 * phi12Sum singleFn N N) ≤
        2 ^ N * (trieGet tau tL S + trieGet tau tR S) := by
      calc 2 * (pow2_80 * phi12Sum singleFn N N)
        _ = pow2_80 * (2 * phi12Sum singleFn N N) := by rw [Nat.mul_left_comm]
        _ ≤ pow2_80 * (phi12 tau H l S + phi12 tau H r S) := Nat.mul_le_mul_left _ h2
        _ = pow2_80 * phi12 tau H l S + pow2_80 * phi12 tau H r S := Nat.mul_add _ _ _
        _ ≤ 2 ^ N * trieGet tau tL S + 2 ^ N * trieGet tau tR S :=
            Nat.add_le_add (hZL H S hHl hS1 hSlt) (hZR H S hHr hS1 hSlt)
        _ = 2 ^ N * (trieGet tau tL S + trieGet tau tR S) := (Nat.mul_add _ _ _).symm
    have hdiv2 : trieGet tau tL S + trieGet tau tR S ≤
        2 * ((trieGet tau tL S + trieGet tau tR S + 1) / 2) := by omega
    have hle : 2 * (pow2_80 * phi12Sum singleFn N N) ≤
        2 * (2 ^ N * ((trieGet tau tL S + trieGet tau tR S + 1) / 2)) := by
      rw [Nat.mul_left_comm 2 (2 ^ N)]
      exact Nat.le_trans hmul (Nat.mul_le_mul_left _ hdiv2)
    exact Nat.le_of_mul_le_mul_left hle (by decide : 0 < 2)
  have hBoth_bound : pow2_80 * phi12Sum bothFn N N ≤ 2 ^ N * sumSplits zhMulOp tau tL tR S := by
    have h1 : phi12Sum bothFn N N * 2 ^ N ≤
        sumDisjointOp Nat.mul (fun sL => phi12 tau H l sL) (fun sR => phi12 tau H r sR) tau S :=
      phi12_sumDisjointOp_le (fun sL => repTreeDP tau l sL) (fun sR => repTreeDP tau r sR) N tau S
    have h2 : pow2_80 * pow2_80 * (phi12Sum bothFn N N * 2 ^ N) ≤
        sumDisjointOp Nat.mul (fun sL => pow2_80 * phi12 tau H l sL)
          (fun sR => pow2_80 * phi12 tau H r sR) tau S := by
      rw [sumDisjointOp_mul_left, sumDisjointOp_mul_right, Nat.mul_assoc pow2_80 pow2_80]
      have hmul1 : pow2_80 * (pow2_80 * (phi12Sum bothFn N N * 2 ^ N)) ≤
          pow2_80 * (pow2_80 * sumDisjointOp Nat.mul (phi12 tau H l) (phi12 tau H r) tau S) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      simpa [Nat.mul_assoc] using hmul1
    have hzeroL : pow2_80 * phi12 tau H l 0 = 0 := by rw [phi12_zero, Nat.mul_zero]
    have hzeroR : pow2_80 * phi12 tau H r 0 = 0 := by rw [phi12_zero, Nat.mul_zero]
    have h3 : sumDisjointOp Nat.mul (fun sL => pow2_80 * phi12 tau H l sL)
          (fun sR => pow2_80 * phi12 tau H r sR) tau S ≤
        sumDisjointOp Nat.mul (fun sL => 2 ^ N * trieGet tau tL sL)
          (fun sR => 2 ^ N * trieGet tau tR sR) tau S := by
      apply sumDisjointOp_mono Nat.mul Nat.mul _ _ _ _
        (fun _ _ _ _ ha hb => Nat.mul_le_mul ha hb) tau S
      · intro sL hsL
        by_cases hs0 : sL = 0
        · subst hs0; rw [hzeroL]; exact Nat.zero_le _
        · exact hZL H sL hHl (by omega) hsL
      · intro sR hsR
        by_cases hs0 : sR = 0
        · subst hs0; rw [hzeroR]; exact Nat.zero_le _
        · exact hZR H sR hHr (by omega) hsR
    have h4 : sumDisjointOp Nat.mul (fun sL => 2 ^ N * trieGet tau tL sL)
          (fun sR => 2 ^ N * trieGet tau tR sR) tau S ≤
        (2 ^ N * 2 ^ N * pow2_80) * sumSplits zhMulOp tau tL tR S := by
      rw [sumDisjointOp_mul_left, sumDisjointOp_mul_right,
          sumSplits_eq_sumDisjointOp zhMulOp zhMulOp_zero_left zhMulOp_zero_right tau tL tR hwL hwR S]
      have h5 : sumDisjointOp Nat.mul (trieGet tau tL) (trieGet tau tR) tau S ≤
          sumDisjointOp (fun a b => zhMulOp a b * pow2_80) (trieGet tau tL) (trieGet tau tR) tau S := by
        apply sumDisjointOp_mono Nat.mul (fun a b => zhMulOp a b * pow2_80)
          _ _ _ _ (fun a1 a2 b1 b2 ha hb =>
            Nat.le_trans (Nat.mul_le_mul ha hb) (mul_le_zhMulOp_mul a2 b2))
          tau S (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
      have h6 : sumDisjointOp (fun a b => zhMulOp a b * pow2_80) (trieGet tau tL) (trieGet tau tR) tau S =
          pow2_80 * sumDisjointOp zhMulOp (trieGet tau tL) (trieGet tau tR) tau S := by
        clear h1 h2 h3 h5
        have heq : ∀ (d x : Nat) (f g : Nat → Nat),
            sumDisjointOp (fun a b => zhMulOp a b * pow2_80) f g d x =
            pow2_80 * sumDisjointOp zhMulOp f g d x := by
          intro d; induction d with
          | zero =>
              intro x f g; simp only [sumDisjointOp]
              split
              · exact Nat.mul_comm _ _
              · simp
          | succ d' ih =>
              intro x f g; simp only [sumDisjointOp]; split
              · exact ih (x / 2) _ _
              · rw [ih (x / 2) _ _, ih (x / 2) _ _, Nat.mul_add]
        exact heq tau S _ _
      calc 2 ^ N * (2 ^ N * sumDisjointOp Nat.mul (trieGet tau tL) (trieGet tau tR) tau S)
        _ ≤ 2 ^ N * (2 ^ N * sumDisjointOp (fun a b => zhMulOp a b * pow2_80) (trieGet tau tL) (trieGet tau tR) tau S) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
        _ = (2 ^ N * 2 ^ N * pow2_80) * sumDisjointOp zhMulOp (trieGet tau tL) (trieGet tau tR) tau S := by
            rw [h6, Nat.mul_assoc (2 ^ N) (2 ^ N) pow2_80, Nat.mul_assoc]
            congr 1; rw [Nat.mul_assoc, Nat.mul_comm pow2_80]
    have hcomb := Nat.le_trans h2 (Nat.le_trans h3 h4)
    have hpow_pos : 0 < pow2_80 * 2 ^ N :=
      Nat.mul_pos (by unfold pow2_80; decide) (Nat.two_pow_pos N)
    have hrewL : pow2_80 * pow2_80 * (phi12Sum bothFn N N * 2 ^ N) =
        (pow2_80 * 2 ^ N) * (pow2_80 * phi12Sum bothFn N N) := by
      rw [Nat.mul_assoc pow2_80 pow2_80, Nat.mul_comm pow2_80 (phi12Sum bothFn N N * 2 ^ N),
          Nat.mul_assoc (phi12Sum bothFn N N) (2 ^ N) pow2_80, Nat.mul_comm (2 ^ N) pow2_80,
          ← Nat.mul_assoc pow2_80 (phi12Sum bothFn N N) (pow2_80 * 2 ^ N),
          Nat.mul_comm (pow2_80 * phi12Sum bothFn N N) (pow2_80 * 2 ^ N)]
    have hrewR : (2 ^ N * 2 ^ N * pow2_80) * sumSplits zhMulOp tau tL tR S =
        (pow2_80 * 2 ^ N) * (2 ^ N * sumSplits zhMulOp tau tL tR S) := by
      rw [Nat.mul_assoc (2 ^ N) (2 ^ N) pow2_80, Nat.mul_comm (2 ^ N) pow2_80,
          Nat.mul_comm (2 ^ N) (pow2_80 * 2 ^ N), Nat.mul_assoc (pow2_80 * 2 ^ N) (2 ^ N)]
    rw [hrewL, hrewR] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb hpow_pos
  calc pow2_80 * phi12 tau H (.node l r) S
    _ = pow2_80 * phi12Sum singleFn N N + pow2_80 * phi12Sum bothFn N N := by
        rw [hphi_split, Nat.mul_add]
    _ ≤ 2 ^ N * ((trieGet tau tL S + trieGet tau tR S + 1) / 2) + 2 ^ N * sumSplits zhMulOp tau tL tR S :=
        Nat.add_le_add hSingle_bound hBoth_bound
    _ = 2 ^ N * zhStepFn tau tL tR S := (Nat.mul_add _ _ _).symm
    _ ≤ 2 ^ N * trieGet tau tbl S := Nat.mul_le_mul_left _ (hstep S hS1 hSlt)

theorem zhNode_sound {tau : Nat} (htau : 1 ≤ tau) {l r : RepBinTree} {tL tR : Trie}
    (hZL : ZHUpper tau tL l) (hZR : ZHUpper tau tR r) :
    ZHUpper tau (zhNode tau tL tR) (.node l r) :=
  zhComb_sound htau hZL hZR (trieWF_trieOfFn tau _) (fun S _ hSlt => by
    simp only [zhNode, trieGet_trieOfFn tau _ S hSlt]; exact Nat.le_refl _)

theorem zhUpper_shiftTree1 {tau : Nat} {tbl tblRot : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hZ : ZHUpper tau tbl t)
    (hwf : TrieWF tau tblRot)
    (hrot : ∀ S, 1 ≤ S → S < 2 ^ tau → trieGet tau tbl (rotR1 tau S) ≤ trieGet tau tblRot S) :
    ZHUpper tau tblRot (shiftTree1 tau t) := by
  rcases hZ with ⟨_, hZ⟩
  refine ⟨hwf, fun H S hH hS1 hSlt => ?_⟩
  rw [repForget_shiftTree1] at hH
  have hphi : phi12 tau H (shiftTree1 tau t) S = phi12 tau H t (rotR1 tau S) := by
    unfold phi12
    apply phi12Sum_congr_le; intro c _
    exact repTreeDP_shiftTree1 tau t ht S c hSlt
  rw [hphi]
  exact Nat.le_trans (hZ H (rotR1 tau S) hH (rotR1_ne_zero hS1 hSlt) (rotR1_lt tau S))
    (Nat.mul_le_mul_left _ (hrot S hS1 hSlt))

theorem zhUpper_of_rotInv {tau : Nat} (htau : 1 ≤ tau) {tbl : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hZ : ZHUpper tau tbl t)
    (hinv : ∀ S, 1 ≤ S → S < 2 ^ tau → trieGet tau tbl (rotR1 tau S) ≤ trieGet tau tbl S) :
    ∀ sh : Nat, ZHUpper tau tbl (shiftTree tau sh t)
  | 0 => hZ
  | sh + 1 =>
      zhUpper_shiftTree1 (allLabelsBelow_shiftTree htau t ht sh)
        (zhUpper_of_rotInv htau ht hZ hinv sh) hZ.1 hinv

theorem zhUpper_le_trie {tau : Nat} {t1 t2 : Trie} {tr : RepBinTree}
    (hZ : ZHUpper tau t1 tr) (hwf : TrieWF tau t2)
    (hle : ∀ S, 1 ≤ S → S < 2 ^ tau → trieGet tau t1 S ≤ trieGet tau t2 S) :
    ZHUpper tau t2 tr :=
  ⟨hwf, fun H S hH hS1 hSlt =>
    Nat.le_trans (hZ.2 H S hH hS1 hSlt) (Nat.mul_le_mul_left _ (hle S hS1 hSlt))⟩

theorem zhUpper_refute {tau K tOpen : Nat} {tbl : Trie}
    (htau : 1 ≤ tau)
    (hZ : ZHUpper tau tbl (canonicalRepHeap tau K))
    (href : trieGet tau tbl ((1 <<< tau) - 1) * 2 ^ (tOpen + 25) <
            2 ^ (tau * K + wGrind tau K) * pow2_80) :
    ¬ interleavedAdmissible tau K tOpen := by
  intro hadm
  let H := max (treeHeight (repForget (canonicalRepHeap tau K))) tOpen
  have hHT : tOpen ≤ tau * H := by
    have h1 : tOpen ≤ H := Nat.le_max_right _ _
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left H htau)
  have hH_tree : treeHeight (repForget (canonicalRepHeap tau K)) ≤ H := Nat.le_max_left _ _
  let S := (1 <<< tau) - 1
  have hS1 : 1 ≤ S := by
    dsimp [S]; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h2 : 2 ≤ 2 ^ tau := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) htau
    omega
  have hSlt : S < 2 ^ tau := by
    dsimp [S]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have hphi_lower : interleavedCumCount tau K tOpen * 2 ^ (tau * H - tOpen) ≤
      phi12 tau H (canonicalRepHeap tau K) S := by
    unfold interleavedCumCount phi12
    rw [phi12Sum_eq_sumOverCNat]
    have h1 : sumOverCNat (fun c => repTreeDP tau (canonicalRepHeap tau K) S c) tOpen * 2 ^ (tau * H - tOpen) ≤
        sumOverCNat (fun c => repTreeDP tau (canonicalRepHeap tau K) S c * 2 ^ (tau * H - c)) tOpen := by
      rw [sumOverCNat_mul_right]
      apply sumOverCNat_mono; intro c hc
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.le_trans h1 (sumOverCNat_le_of_le _ (tau * H) tOpen hHT)
  have hpow_z := hZ.2 H S hH_tree hS1 hSlt
  have hpow2 : pow2_80 * (interleavedCumCount tau K tOpen * 2 ^ (tau * H - tOpen)) ≤
      2 ^ (tau * H) * trieGet tau tbl S :=
    Nat.le_trans (Nat.mul_le_mul_left pow2_80 hphi_lower) hpow_z
  have hsplit : 2 ^ (tau * H) = 2 ^ tOpen * 2 ^ (tau * H - tOpen) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hHT]
  rw [hsplit, Nat.mul_comm (2 ^ tOpen) (2 ^ (tau * H - tOpen)), Nat.mul_assoc] at hpow2
  have hrewL : pow2_80 * (interleavedCumCount tau K tOpen * 2 ^ (tau * H - tOpen)) =
      2 ^ (tau * H - tOpen) * (pow2_80 * interleavedCumCount tau K tOpen) := by
    rw [Nat.mul_comm (interleavedCumCount tau K tOpen), ← Nat.mul_assoc, Nat.mul_comm pow2_80, Nat.mul_assoc]
  rw [hrewL] at hpow2
  have hcancel := Nat.le_of_mul_le_mul_left hpow2 (Nat.two_pow_pos (tau * H - tOpen))
  have hadm_cnt := hadm.2.2.2.2
  have hcontr : 2 ^ (tau * K + wGrind tau K) * pow2_80 ≤
      trieGet tau tbl S * 2 ^ (tOpen + 25) := by
    calc 2 ^ (tau * K + wGrind tau K) * pow2_80
      _ ≤ (interleavedCumCount tau K tOpen * 2 ^ 25) * pow2_80 := Nat.mul_le_mul_right _ hadm_cnt
      _ = (pow2_80 * interleavedCumCount tau K tOpen) * 2 ^ 25 := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 25) pow2_80, ← Nat.mul_assoc,
              Nat.mul_comm (interleavedCumCount tau K tOpen) pow2_80]
      _ ≤ (2 ^ tOpen * trieGet tau tbl S) * 2 ^ 25 := Nat.mul_le_mul_right _ hcancel
      _ = trieGet tau tbl S * 2 ^ (tOpen + 25) := by
          rw [Nat.pow_add, Nat.mul_comm (2 ^ tOpen) (trieGet tau tbl S), Nat.mul_assoc]
  dsimp only [S] at hcontr
  omega

theorem zhUpper_root_refute {tau K tOpen : Nat} {l r : RepBinTree} {tL tR : Trie}
    (htau : 1 ≤ tau)
    (heq : canonicalRepHeap tau K = .node l r)
    (hZL : ZHUpper tau tL l) (hZR : ZHUpper tau tR r)
    (href : zhStepFn tau tL tR ((1 <<< tau) - 1) * 2 ^ (tOpen + 25) <
            2 ^ (tau * K + wGrind tau K) * pow2_80) :
    ¬ interleavedAdmissible tau K tOpen := by
  have hZ : ZHUpper tau (zhNode tau tL tR) (canonicalRepHeap tau K) := by
    rw [heq]; exact zhNode_sound htau hZL hZR
  have hSlt : (1 <<< tau) - 1 < 2 ^ tau := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have href' : trieGet tau (zhNode tau tL tR) ((1 <<< tau) - 1) * 2 ^ (tOpen + 25) <
      2 ^ (tau * K + wGrind tau K) * pow2_80 := by
    simpa only [zhNode, trieGet_trieOfFn tau _ _ hSlt] using href
  exact zhUpper_refute htau hZ href'

theorem trieWF_nil (d : Nat) : TrieWF d .nil := by
  cases d <;> trivial

def trieSetOne : Nat → Nat → Trie → Trie
  | 0, _, _ => .val 1
  | d + 1, S, t =>
      let lr := match t with | .node l r => (l, r) | _ => (.nil, .nil)
      if S % 2 == 0 then .node (trieSetOne d (S / 2) lr.1) lr.2
      else .node lr.1 (trieSetOne d (S / 2) lr.2)

def trieSetList (d : Nat) : List Nat → Trie
  | [] => .nil
  | x :: xs => trieSetOne d x (trieSetList d xs)

theorem trieGet_trieSetOne_self : ∀ (d x y : Nat) (t : Trie),
    TrieWF d t → x < 2 ^ d → y < 2 ^ d →
    trieGet d (trieSetOne d x t) y = if x == y then 1 else trieGet d t y
  | 0, x, y, _, _, hx, hy => by
      have hx0 : x = 0 := by simp at hx; exact hx
      have hy0 : y = 0 := by simp at hy; exact hy
      subst hx0; subst hy0; simp [trieSetOne, trieGet]
  | d + 1, x, y, t, hwf, hx, hy => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have hxd : x / 2 < 2 ^ d := by omega
      have hyd : y / 2 < 2 ^ d := by omega
      have hlr : ∃ l r, (match t with | .node l r => (l, r) | _ => (.nil, .nil)) = (l, r) ∧
          TrieWF d l ∧ TrieWF d r ∧
          (if y % 2 == 0 then trieGet d l (y / 2) else trieGet d r (y / 2)) = trieGet (d + 1) t y := by
        cases t with
        | nil => exact ⟨.nil, .nil, rfl, trieWF_nil d, trieWF_nil d, by simp [trieGet]⟩
        | val _ => exact False.elim hwf
        | node l r => exact ⟨l, r, rfl, hwf.1, hwf.2, by simp [trieGet]⟩
      rcases hlr with ⟨l, r, hlr_eq, hl, hr, hget⟩
      simp only [trieSetOne, hlr_eq]
      by_cases hxm : x % 2 = 0 <;> by_cases hym : y % 2 = 0
      · have hxb : (x % 2 == 0) = true := Nat.beq_eq.mpr hxm
        have hyb : (y % 2 == 0) = true := Nat.beq_eq.mpr hym
        simp only [hxb, ↓reduceIte, trieGet, hyb]
        rw [trieGet_trieSetOne_self d (x / 2) (y / 2) l hl hxd hyd]
        have hif : (x / 2 == y / 2) = (x == y) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hif]
        by_cases hxy : x == y
        · simp [hxy]
        · simp [hxy, ← hget, hyb]
      · have hxb : (x % 2 == 0) = true := Nat.beq_eq.mpr hxm
        have hyb : (y % 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hym (Nat.beq_eq.mp e))
        have hxy : (x == y) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
        simp only [hxb, ↓reduceIte, trieGet, hyb, Bool.false_eq_true, hxy]
        rw [← hget]; simp [hyb]
      · have hxb : (x % 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hxm (Nat.beq_eq.mp e))
        have hyb : (y % 2 == 0) = true := Nat.beq_eq.mpr hym
        have hxy : (x == y) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
        simp only [hxb, Bool.false_eq_true, ↓reduceIte, trieGet, hyb, hxy]
        rw [← hget]; simp [hyb]
      · have hxb : (x % 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hxm (Nat.beq_eq.mp e))
        have hyb : (y % 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hym (Nat.beq_eq.mp e))
        simp only [hxb, Bool.false_eq_true, ↓reduceIte, trieGet, hyb]
        rw [trieGet_trieSetOne_self d (x / 2) (y / 2) r hr hxd hyd]
        have hif : (x / 2 == y / 2) = (x == y) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hif]
        by_cases hxy : x == y
        · simp [hxy]
        · simp [hxy, ← hget, hyb]

theorem trieWF_trieSetOne : ∀ (d x : Nat) (t : Trie), TrieWF d t → TrieWF d (trieSetOne d x t)
  | 0, _, _, _ => trivial
  | d + 1, x, t, hwf => by
      simp only [trieSetOne]
      cases t with
      | nil =>
          split
          · exact ⟨trieWF_trieSetOne d (x / 2) .nil (trieWF_nil d), trieWF_nil d⟩
          · exact ⟨trieWF_nil d, trieWF_trieSetOne d (x / 2) .nil (trieWF_nil d)⟩
      | val _ => exact False.elim hwf
      | node l r =>
          split
          · exact ⟨trieWF_trieSetOne d (x / 2) l hwf.1, hwf.2⟩
          · exact ⟨hwf.1, trieWF_trieSetOne d (x / 2) r hwf.2⟩

theorem trieWF_trieSetList (d : Nat) : ∀ xs : List Nat, TrieWF d (trieSetList d xs)
  | [] => trieWF_nil d
  | x :: xs => trieWF_trieSetOne d x (trieSetList d xs) (trieWF_trieSetList d xs)

theorem trieGet_trieSetList_eq_one (d : Nat) : ∀ (xs : List Nat) (_ : ∀ x ∈ xs, x < 2 ^ d)
    (y : Nat) (_ : y < 2 ^ d),
    trieGet d (trieSetList d xs) y = 1 → y ∈ xs
  | [], _, _, _, h => by simp [trieSetList, trieGet] at h
  | x :: xs, hx, y, hy, h => by
      simp only [trieSetList] at h
      rw [trieGet_trieSetOne_self d x y _ (trieWF_trieSetList d xs)
        (hx x (List.mem_cons_self ..)) hy] at h
      by_cases hxy : x = y
      · subst hxy; exact List.mem_cons_self ..
      · have hbf : (x == y) = false := Bool.eq_false_iff.mpr (fun e => hxy (Nat.beq_eq.mp e))
        rw [hbf] at h
        exact List.mem_cons_of_mem x (trieGet_trieSetList_eq_one d xs
          (fun z hz => hx z (List.mem_cons_of_mem x hz)) y hy h)

def trieMapIdx (valDepth : Nat) (valTrie : Trie) : Trie → Trie
  | .nil => .nil
  | .val idx => smartVal (trieGet valDepth valTrie idx)
  | .node l r => smartNode (trieMapIdx valDepth valTrie l) (trieMapIdx valDepth valTrie r)

theorem trieWF_trieMapIdx (valDepth : Nat) (valTrie : Trie) :
    ∀ (d : Nat) (idxTrie : Trie), TrieWF d idxTrie → TrieWF d (trieMapIdx valDepth valTrie idxTrie)
  | d', .nil, _ => trieWF_nil d'
  | 0, .val _, _ => trieWF_smartVal _
  | _ + 1, .val _, h => False.elim h
  | 0, .node _ _, h => False.elim h
  | d + 1, .node l r, ⟨hl, hr⟩ =>
      trieWF_smartNode (trieWF_trieMapIdx valDepth valTrie d l hl)
        (trieWF_trieMapIdx valDepth valTrie d r hr)

theorem trieGet_trieMapIdx (valDepth : Nat) (valTrie : Trie)
    (h0 : trieGet valDepth valTrie 0 = 0) :
    ∀ (d : Nat) (idxTrie : Trie) (_ : TrieWF d idxTrie) (S : Nat),
      trieGet d (trieMapIdx valDepth valTrie idxTrie) S = trieGet valDepth valTrie (trieGet d idxTrie S)
  | _, .nil, _, _ => by simp [trieMapIdx, trieGet, h0]
  | 0, .val idx, _, S => by
      simp only [trieMapIdx, trieGet, trieGet_smartVal]
      split <;> simp [h0]
  | _ + 1, .val _, h, _ => False.elim h
  | 0, .node _ _, h, _ => False.elim h
  | d + 1, .node l r, ⟨hl, hr⟩, S => by
      simp only [trieMapIdx, trieGet_smartNode, trieGet]
      split
      · exact trieGet_trieMapIdx valDepth valTrie h0 d l hl (S / 2)
      · exact trieGet_trieMapIdx valDepth valTrie h0 d r hr (S / 2)

def checkRotInv (tau : Nat) (tbl : Trie) : Bool :=
  checkRange (fun S => trieGet tau tbl (rotR1 tau S) == trieGet tau tbl S) (1 <<< tau)

theorem rotInv_of_checkRotInv {tau : Nat} {tbl : Trie} (h : checkRotInv tau tbl = true) :
    ∀ S, S < 2 ^ tau → trieGet tau tbl (rotR1 tau S) = trieGet tau tbl S := by
  intro S hS
  have hS' : S < 1 <<< tau := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hS
  have hc := checkRange_sound (1 <<< tau) _ h S hS'
  exact Nat.beq_eq.mp hc

theorem fn_rotR_of_rotR1 (tau : Nat) (f : Nat → Nat)
    (hf : ∀ S, S < 2 ^ tau → f (rotR1 tau S) = f S) :
    ∀ (sh S : Nat), S < 2 ^ tau → f (rotR tau sh S) = f S
  | 0, S, hS => by simp [rotR, Nat.mod_eq_of_lt hS]
  | sh + 1, S, hS => by
      simp only [rotR]
      rw [hf (rotR tau sh S) (rotR_lt tau sh S), fn_rotR_of_rotR1 tau f hf sh S hS]

def checkOrbCovers (tau : Nat) (orbReps : List Nat) : Bool :=
  let orbSet := trieSetList tau orbReps
  checkList (fun r => decide (1 ≤ r ∧ r < 1 <<< tau)) orbReps &&
  checkRange (fun S => (S == 0) || anyUpTo tau (fun k => trieGet tau orbSet (rotL tau k S) == 1)) (1 <<< tau)

theorem checkOrbCovers_sound {tau : Nat} {orbReps : List Nat} (h : checkOrbCovers tau orbReps = true) :
    ∀ S, 1 ≤ S → S < 2 ^ tau → ∃ k, rotL tau k S ∈ orbReps := by
  intro S hS1 hSlt
  simp only [checkOrbCovers, Bool.and_eq_true] at h
  have hmem_lt : ∀ r ∈ orbReps, r < 2 ^ tau := by
    intro r hr
    have hb := checkList_sound _ orbReps h.1 r hr
    rw [decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hb
    exact hb.2
  have hS' : S < 1 <<< tau := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hSlt
  have hcov := checkRange_sound (1 <<< tau) _ h.2 S hS'
  have hS0 : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  rw [hS0, Bool.false_or, anyUpTo_iff_exists] at hcov
  rcases hcov with ⟨k, _, hk⟩
  refine ⟨k, trieGet_trieSetList_eq_one tau orbReps hmem_lt (rotL tau k S) (rotL_lt tau k S) (Nat.beq_eq.mp hk)⟩

theorem rotInv_le_of_orbReps {tau : Nat} (f g : Nat → Nat) (orbReps : List Nat)
    (hCov : checkOrbCovers tau orbReps = true)
    (hf : ∀ S, S < 2 ^ tau → f (rotR1 tau S) = f S)
    (hg : ∀ S, S < 2 ^ tau → g (rotR1 tau S) = g S)
    (hOrbs : ∀ r ∈ orbReps, f r ≤ g r) :
    ∀ S, 1 ≤ S → S < 2 ^ tau → f S ≤ g S := by
  intro S hS1 hSlt
  rcases checkOrbCovers_sound hCov S hS1 hSlt with ⟨k, hk⟩
  have hR_lt : rotL tau k S < 2 ^ tau := rotL_lt tau k S
  have hfe : f S = f (rotL tau k S) := by
    conv => lhs; rw [← rotR_rotL tau k S hSlt]
    exact fn_rotR_of_rotR1 tau f hf k (rotL tau k S) hR_lt
  have hge : g S = g (rotL tau k S) := by
    conv => lhs; rw [← rotR_rotL tau k S hSlt]
    exact fn_rotR_of_rotR1 tau g hg k (rotL tau k S) hR_lt
  rw [hfe, hge]
  exact hOrbs (rotL tau k S) hk

theorem zhStepFn_rotR1 {tau : Nat} {tL tR : Trie}
    (hwL : TrieWF tau tL) (hwR : TrieWF tau tR)
    (hL : ∀ S, S < 2 ^ tau → trieGet tau tL (rotR1 tau S) = trieGet tau tL S)
    (hR : ∀ S, S < 2 ^ tau → trieGet tau tR (rotR1 tau S) = trieGet tau tR S) :
    ∀ S, S < 2 ^ tau → zhStepFn tau tL tR (rotR1 tau S) = zhStepFn tau tL tR S := by
  intro S hSlt
  unfold zhStepFn
  rw [hL S hSlt, hR S hSlt]
  congr 1
  rw [sumSplits_eq_sumDisjointOp zhMulOp zhMulOp_zero_left zhMulOp_zero_right tau tL tR hwL hwR (rotR1 tau S),
      sumSplits_eq_sumDisjointOp zhMulOp zhMulOp_zero_left zhMulOp_zero_right tau tL tR hwL hwR S,
      ← sumDisjointOp_rotR1 zhMulOp (trieGet tau tL) (trieGet tau tR) tau S hSlt]
  exact sumDisjointOp_congr zhMulOp tau S hL hR

theorem zhComb_sym_sound {tau : Nat} (htau : 1 ≤ tau) {l r : RepBinTree}
    {tL tR tbl : Trie} (orbReps : List Nat)
    (hZL : ZHUpper tau tL l) (hZR : ZHUpper tau tR r)
    (hwf : TrieWF tau tbl)
    (hInvL : checkRotInv tau tL = true)
    (hInvR : checkRotInv tau tR = true)
    (hInvT : checkRotInv tau tbl = true)
    (hCov : checkOrbCovers tau orbReps = true)
    (hStep : checkList (fun S => decide (zhStepFn tau tL tR S ≤ trieGet tau tbl S)) orbReps = true) :
    ZHUpper tau tbl (.node l r) := by
  refine zhComb_sound htau hZL hZR hwf (rotInv_le_of_orbReps (zhStepFn tau tL tR) (trieGet tau tbl) orbReps
    hCov (zhStepFn_rotR1 hZL.1 hZR.1 (rotInv_of_checkRotInv hInvL) (rotInv_of_checkRotInv hInvR))
    (rotInv_of_checkRotInv hInvT) (fun s hs => by
      have hb := checkList_sound _ orbReps hStep s hs
      exact decide_eq_true_eq.mp hb))

/-! ## Section 5: Packed `Trie` Kronecker DP (`kBase = 2^288`) & Cyclic-Orbit Compression -/

def checkNatLimbsAux : Nat → Nat → Nat → Bool
  | 0, x, _ => x == 0
  | M + 1, x, ba => decide (x % kBase < ba) && checkNatLimbsAux M (x / kBase) ba

theorem checkNatLimbsAux_sound : ∀ (M x ba : Nat), 0 < ba →
    checkNatLimbsAux M x ba = true →
    x < kBase ^ M ∧ ∀ c, kLimb x c < ba
  | 0, x, ba, hba, h => by
      have hx : x = 0 := Nat.beq_eq.mp h
      subst hx
      refine ⟨by decide, fun c => ?_⟩
      have hz : ∀ n, kLimb 0 n = 0 := by
        intro n; induction n with
        | zero => simp [kLimb]
        | succ _ ih => simp [kLimb]; exact ih
      rw [hz c]; exact hba
  | M + 1, x, ba, hba, h => by
      simp only [checkNatLimbsAux, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases checkNatLimbsAux_sound M (x / kBase) ba hba h.2 with ⟨ihPow, ihLimb⟩
      refine ⟨?_, fun c => ?_⟩
      · have hmod := Nat.mod_lt x kBase_pos
        have hdiv := Nat.div_add_mod x kBase
        have hp : kBase ^ (M + 1) = kBase * kBase ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]
        have h1 : x / kBase + 1 ≤ kBase ^ M := ihPow
        have h2 : kBase * (x / kBase + 1) = kBase * (x / kBase) + kBase := Nat.mul_add kBase _ 1
        have h3 := Nat.mul_le_mul_left kBase h1
        omega
      · cases c with
        | zero => exact h.1
        | succ c' => exact ihLimb c'

def TrieLimbBounded (tau M ba : Nat) (t : Trie) : Prop :=
  ∀ S, trieGet tau t S < kBase ^ M ∧ ∀ c, kLimb (trieGet tau t S) c < ba

def checkTrieLimbs (M ba : Nat) : Trie → Bool
  | .nil => true
  | .val v => checkNatLimbsAux M v ba
  | .node l r => checkTrieLimbs M ba l && checkTrieLimbs M ba r

theorem trieGet_kLimb_zero (c : Nat) : kLimb 0 c = 0 := by
  induction c with
  | zero => simp [kLimb]
  | succ _ ih => simp [kLimb]; exact ih

theorem checkTrieLimbs_sound (M ba : Nat) (hba : 0 < ba) :
    ∀ (tau : Nat) (t : Trie), TrieWF tau t → checkTrieLimbs M ba t = true →
      TrieLimbBounded tau M ba t
  | _, .nil, _, _, S => by
      simp only [trieGet]
      exact ⟨pow_pos_of_pos kBase_pos M, fun c => by rw [trieGet_kLimb_zero]; exact hba⟩
  | 0, .val v, _, h, S => by
      simp only [checkTrieLimbs] at h
      have hv := checkNatLimbsAux_sound M v ba hba h
      simp only [trieGet]
      split
      · exact hv
      · exact ⟨pow_pos_of_pos kBase_pos M, fun c => by rw [trieGet_kLimb_zero]; exact hba⟩
  | _ + 1, .val _, hwf, _, _ => False.elim hwf
  | 0, .node _ _, hwf, _, _ => False.elim hwf
  | tau + 1, .node l r, ⟨hl, hr⟩, h, S => by
      simp only [checkTrieLimbs, Bool.and_eq_true] at h
      simp only [trieGet]
      split
      · exact checkTrieLimbs_sound M ba hba tau l hl h.1 (S / 2)
      · exact checkTrieLimbs_sound M ba hba tau r hr h.2 (S / 2)

theorem trieLimbBounded_trieMapIdx {tau valDepth M ba : Nat} {valTrie idxTrie : Trie}
    (hba : 0 < ba) (h0 : trieGet valDepth valTrie 0 = 0)
    (hwV : TrieWF valDepth valTrie) (hwI : TrieWF tau idxTrie)
    (hchk : checkTrieLimbs M ba valTrie = true) :
    TrieLimbBounded tau M ba (trieMapIdx valDepth valTrie idxTrie) := by
  have hbV := checkTrieLimbs_sound M ba hba valDepth valTrie hwV hchk
  intro S
  rw [trieGet_trieMapIdx valDepth valTrie h0 tau idxTrie hwI S]
  exact hbV (trieGet tau idxTrie S)

theorem trieLimbBounded_trieOfFn (tau M ba : Nat) (hba : 0 < ba) (f : Nat → Nat)
    (hf : ∀ S, S < 2 ^ tau → f S < kBase ^ M ∧ ∀ c, kLimb (f S) c < ba) :
    TrieLimbBounded tau M ba (trieOfFn tau f) := by
  intro S
  by_cases hS : S < 2 ^ tau
  · rw [trieGet_trieOfFn tau f S hS]; exact hf S hS
  · have hz : trieGet tau (trieOfFn tau f) S = 0 := by
      have hs : ∀ (d : Nat) (t : Trie) (x : Nat), TrieWF d t → ¬ (x < 2 ^ d) → trieGet d t x = 0 := by
        intro d; induction d with
        | zero =>
            intro t x hw hx
            cases t with
            | nil => rfl
            | val v =>
                have hne : x ≠ 0 := by intro h; subst h; exact hx (by decide)
                have hbf : (x == 0) = false := Bool.eq_false_iff.mpr (fun e => hne (Nat.beq_eq.mp e))
                simp [trieGet, hbf]
            | node _ _ => exact False.elim hw
        | succ d' ih =>
            intro t x hw hx
            have hp : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ]; omega
            cases t with
            | nil => rfl
            | val _ => exact False.elim hw
            | node l r =>
                simp only [trieGet]
                split
                · exact ih l (x / 2) hw.1 (by omega)
                · exact ih r (x / 2) hw.2 (by omega)
      exact hs tau (trieOfFn tau f) S (trieWF_trieOfFn tau f) hS
    rw [hz]
    exact ⟨pow_pos_of_pos kBase_pos M, fun c => by rw [trieGet_kLimb_zero]; exact hba⟩

theorem sumOverC_eq_sumOverCNat (f g : Nat → Nat) : ∀ k c : Nat,
    sumOverC f g k c = sumOverCNat (fun cL => f cL * g (c - cL)) k
  | 0, _ => rfl
  | k + 1, c => by
      simp only [sumOverC, sumOverCNat, sumOverC_eq_sumOverCNat f g k c]

theorem sumDisjointOp_sumOverCNat (F : Nat → Nat → Nat → Nat) (f g : Nat → Nat) (n : Nat) :
    ∀ (d S : Nat),
      sumDisjointOp (fun x y => sumOverCNat (F x y) n) f g d S =
      sumOverCNat (fun cL => sumDisjointOp (fun x y => F x y cL) f g d S) n := by
  intro d S
  rw [sumDisjointOp_eq_sumOverPow2]
  induction n with
  | zero =>
      simp only [sumOverCNat]
      rw [sumDisjointOp_eq_sumOverPow2]
  | succ n' ih =>
      simp only [sumOverCNat]
      have hsplit_ite : ∀ (a b : Nat),
          (if (a &&& b == 0) && (a ||| b == S) then F (f a) (g b) (n' + 1) + sumOverCNat (F (f a) (g b)) n' else 0) =
          (if (a &&& b == 0) && (a ||| b == S) then F (f a) (g b) (n' + 1) else 0) +
          (if (a &&& b == 0) && (a ||| b == S) then sumOverCNat (F (f a) (g b)) n' else 0) := by
        intro a b; split <;> simp
      have hcon1 : sumOverPow2 (fun a => sumOverPow2 (fun b =>
          if (a &&& b == 0) && (a ||| b == S) then F (f a) (g b) (n' + 1) + sumOverCNat (F (f a) (g b)) n' else 0) d) d =
          sumOverPow2 (fun a => sumOverPow2 (fun b =>
            if (a &&& b == 0) && (a ||| b == S) then F (f a) (g b) (n' + 1) else 0) d) d +
          sumOverPow2 (fun a => sumOverPow2 (fun b =>
            if (a &&& b == 0) && (a ||| b == S) then sumOverCNat (F (f a) (g b)) n' else 0) d) d := by
        rw [← sumOverPow2_add]
        apply sumOverPow2_congr d; intro a _
        rw [← sumOverPow2_add]
        apply sumOverPow2_congr d; intro b _
        exact hsplit_ite a b
      rw [hcon1, ih, (sumDisjointOp_eq_sumOverPow2 (fun x y => F x y (n' + 1)) f g d S).symm]

theorem sumOverCNat_eq_zero {f : Nat → Nat} (h : ∀ c, f c = 0) : ∀ n : Nat, sumOverCNat f n = 0
  | 0 => h 0
  | n + 1 => by simp only [sumOverCNat, h (n + 1), sumOverCNat_eq_zero h n]

theorem sumDisjointOp_mul_kLimb_conv (M ba bb : Nat) (f g : Nat → Nat)
    (hfPow : ∀ x, f x < kBase ^ M) (hfLimb : ∀ x c, kLimb (f x) c < ba)
    (hgLimb : ∀ y c, kLimb (g y) c < bb) :
    ∀ (d S : Nat), (2 ^ d) * (M * (ba * bb)) < kBase →
      (∀ j, kLimb (sumDisjointOp Nat.mul f g d S) j ≤ (2 ^ d) * (M * (ba * bb))) ∧
      (∀ c, kLimb (sumDisjointOp Nat.mul f g d S) c =
        sumOverCNat (fun cL =>
          sumDisjointOp Nat.mul (fun x => kLimb (f x) cL) (fun y => kLimb (g y) (c - cL)) d S) c)
  | 0, S, hCap => by
      simp only [sumDisjointOp]
      split
      · have hMul := kLimb_mul_conv M (f 0) (g 0) ba bb (hfPow 0) (hfLimb 0) (hgLimb 0) (by
          simp only [Nat.pow_zero, Nat.one_mul] at hCap; omega)
        refine ⟨fun j => by simpa using hMul.2 j, fun c => ?_⟩
        simp only [Nat.mul_eq]
        rw [hMul.1 c, ← sumOverC_diag_eq_forward, sumOverC_eq_sumOverCNat]
      · refine ⟨fun j => by rw [trieGet_kLimb_zero]; exact Nat.zero_le _, fun c => ?_⟩
        rw [trieGet_kLimb_zero]
        exact (sumOverCNat_eq_zero (fun cL => by simp only [*]) c).symm
  | d + 1, S, hCap => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have hCapD : (2 ^ d) * (M * (ba * bb)) < kBase := by
        have hle : 2 ^ d * (M * (ba * bb)) ≤ 2 ^ (d + 1) * (M * (ba * bb)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
        omega
      simp only [sumDisjointOp]
      split
      · have ih := sumDisjointOp_mul_kLimb_conv M ba bb (fun k => f (2 * k)) (fun k => g (2 * k))
          (fun k => hfPow _) (fun k => hfLimb _) (fun k => hgLimb _) d (S / 2) hCapD
        refine ⟨fun j => ?_, fun c => ?_⟩
        · exact Nat.le_trans (ih.1 j) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
        · rw [ih.2 c]
      · have ih1 := sumDisjointOp_mul_kLimb_conv M ba bb (fun k => f (2 * k + 1)) (fun k => g (2 * k))
          (fun k => hfPow _) (fun k => hfLimb _) (fun k => hgLimb _) d (S / 2) hCapD
        have ih2 := sumDisjointOp_mul_kLimb_conv M ba bb (fun k => f (2 * k)) (fun k => g (2 * k + 1))
          (fun k => hfPow _) (fun k => hfLimb _) (fun k => hgLimb _) d (S / 2) hCapD
        have hAddLt : ∀ j,
            kLimb (sumDisjointOp Nat.mul (fun k => f (2 * k + 1)) (fun k => g (2 * k)) d (S / 2)) j +
            kLimb (sumDisjointOp Nat.mul (fun k => f (2 * k)) (fun k => g (2 * k + 1)) d (S / 2)) j < kBase := by
          intro j
          have h1 := ih1.1 j
          have h2 := ih2.1 j
          rw [hp, Nat.mul_assoc] at hCap
          omega
        refine ⟨fun j => ?_, fun c => ?_⟩
        · rw [kLimb_add j _ _ hAddLt]
          have h1 := ih1.1 j
          have h2 := ih2.1 j
          rw [hp, Nat.mul_assoc]; omega
        · rw [kLimb_add c _ _ hAddLt, ih1.2 c, ih2.2 c, ← sumOverCNat_add]

def kronStepFn (tau : Nat) (tL tR : Trie) (S : Nat) : Nat :=
  ((trieGet tau tL S) <<< 288) + ((trieGet tau tR S) <<< 288) +
    sumSplits Nat.mul tau tL tR S

theorem kLimb_kronStepFn {tau M ba bb : Nat} {tL tR : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (hwL : TrieWF tau tL) (hwR : TrieWF tau tR)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase) (S : Nat) :
    (∀ j, kLimb (kronStepFn tau tL tR S) j < (2 ^ tau) * (M * (ba * bb)) + (ba + bb)) ∧
    (kLimb (kronStepFn tau tL tR S) 0 =
      sumDisjointOp Nat.mul (fun x => kLimb (trieGet tau tL x) 0)
        (fun y => kLimb (trieGet tau tR y) 0) tau S) ∧
    (∀ c', kLimb (kronStepFn tau tL tR S) (c' + 1) =
      (kLimb (trieGet tau tL S) c' + kLimb (trieGet tau tR S) c') +
      sumOverCNat (fun cL => sumDisjointOp Nat.mul
        (fun x => kLimb (trieGet tau tL x) cL)
        (fun y => kLimb (trieGet tau tR y) (c' + 1 - cL)) tau S) (c' + 1)) := by
  have hMul0 : ∀ y : Nat, Nat.mul 0 y = 0 := Nat.zero_mul
  have h0Mul : ∀ x : Nat, Nat.mul x 0 = 0 := Nat.mul_zero
  have hQCap : (2 ^ tau) * (M * (ba * bb)) < kBase := by omega
  have hQuad := sumDisjointOp_mul_kLimb_conv M ba bb (trieGet tau tL) (trieGet tau tR)
    (fun x => (hbL x).1) (fun x => (hbL x).2) (fun y => (hbR y).2) tau S hQCap
  have hShiftL : ∀ j, kLimb ((trieGet tau tL S) <<< 288) j < ba := by
    intro j; rw [shift288_eq_mul_kBase]
    cases j with
    | zero => rw [(kLimb_mul_kBase _).1]; exact hba
    | succ j' => rw [(kLimb_mul_kBase _).2 j']; exact (hbL S).2 j'
  have hShiftR : ∀ j, kLimb ((trieGet tau tR S) <<< 288) j < bb := by
    intro j; rw [shift288_eq_mul_kBase]
    cases j with
    | zero => rw [(kLimb_mul_kBase _).1]; exact hbb
    | succ j' => rw [(kLimb_mul_kBase _).2 j']; exact (hbR S).2 j'
  have hLinLt : ∀ j, kLimb ((trieGet tau tL S) <<< 288) j + kLimb ((trieGet tau tR S) <<< 288) j < kBase := by
    intro j; have := hShiftL j; have := hShiftR j; omega
  let lin := ((trieGet tau tL S) <<< 288) + ((trieGet tau tR S) <<< 288)
  have hLinBound : ∀ j, kLimb lin j < ba + bb := by
    intro j; dsimp only [lin]; rw [kLimb_add j _ _ hLinLt]; have := hShiftL j; have := hShiftR j; omega
  have hTotLt : ∀ j, kLimb lin j + kLimb (sumSplits Nat.mul tau tL tR S) j < kBase := by
    intro j
    rw [sumSplits_eq_sumDisjointOp Nat.mul hMul0 h0Mul tau tL tR hwL hwR S]
    have h1 := hLinBound j
    have h2 := hQuad.1 j
    omega
  refine ⟨fun j => ?_, ?_, fun c' => ?_⟩
  · unfold kronStepFn
    rw [kLimb_add j _ _ hTotLt, sumSplits_eq_sumDisjointOp Nat.mul hMul0 h0Mul tau tL tR hwL hwR S]
    have h1 := hLinBound j; have h2 := hQuad.1 j; omega
  · unfold kronStepFn
    rw [kLimb_add 0 _ _ hTotLt, sumSplits_eq_sumDisjointOp Nat.mul hMul0 h0Mul tau tL tR hwL hwR S]
    have hlin0 : kLimb lin 0 = 0 := by
      dsimp only [lin]; rw [kLimb_add 0 _ _ hLinLt, shift288_eq_mul_kBase, shift288_eq_mul_kBase,
        (kLimb_mul_kBase _).1, (kLimb_mul_kBase _).1]
    rw [hlin0, Nat.zero_add, hQuad.2 0]; rfl
  · unfold kronStepFn
    rw [kLimb_add (c' + 1) _ _ hTotLt, sumSplits_eq_sumDisjointOp Nat.mul hMul0 h0Mul tau tL tR hwL hwR S]
    have hlinS : kLimb lin (c' + 1) = kLimb (trieGet tau tL S) c' + kLimb (trieGet tau tR S) c' := by
      dsimp only [lin]; rw [kLimb_add (c' + 1) _ _ hLinLt, shift288_eq_mul_kBase, shift288_eq_mul_kBase,
        (kLimb_mul_kBase _).2 c', (kLimb_mul_kBase _).2 c']
    rw [hlinS, hQuad.2 (c' + 1)]

theorem kronStepFn_rotR1 {tau : Nat} {tL tR : Trie}
    (hwL : TrieWF tau tL) (hwR : TrieWF tau tR)
    (hL : ∀ S, S < 2 ^ tau → trieGet tau tL (rotR1 tau S) = trieGet tau tL S)
    (hR : ∀ S, S < 2 ^ tau → trieGet tau tR (rotR1 tau S) = trieGet tau tR S) :
    ∀ S, S < 2 ^ tau → kronStepFn tau tL tR (rotR1 tau S) = kronStepFn tau tL tR S := by
  intro S hSlt
  unfold kronStepFn
  rw [hL S hSlt, hR S hSlt]
  congr 1
  rw [sumSplits_eq_sumDisjointOp Nat.mul Nat.zero_mul Nat.mul_zero tau tL tR hwL hwR (rotR1 tau S),
      sumSplits_eq_sumDisjointOp Nat.mul Nat.zero_mul Nat.mul_zero tau tL tR hwL hwR S,
      ← sumDisjointOp_rotR1 Nat.mul (trieGet tau tL) (trieGet tau tR) tau S hSlt]
  exact sumDisjointOp_congr Nat.mul tau S hL hR

def checkPackedLeAux : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, a, b => decide (a % kBase ≤ b % kBase) && checkPackedLeAux k (a / kBase) (b / kBase)

theorem checkPackedLeAux_sound : ∀ (k a b : Nat),
    checkPackedLeAux k a b = true → ∀ c, c < k → kLimb a c ≤ kLimb b c
  | 0, _, _, _, c, hc => absurd hc (Nat.not_lt_zero _)
  | k + 1, a, b, h, c, hc => by
      simp only [checkPackedLeAux, Bool.and_eq_true, decide_eq_true_eq] at h
      cases c with
      | zero => exact h.1
      | succ c' => exact checkPackedLeAux_sound k (a / kBase) (b / kBase) h.2 c' (by omega)

def checkPackedEqAux : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, a, b => decide (a % kBase = b % kBase) && checkPackedEqAux k (a / kBase) (b / kBase)

theorem checkPackedEqAux_sound : ∀ (k a b : Nat),
    checkPackedEqAux k a b = true → ∀ c, c < k → kLimb a c = kLimb b c
  | 0, _, _, _, c, hc => absurd hc (Nat.not_lt_zero _)
  | k + 1, a, b, h, c, hc => by
      simp only [checkPackedEqAux, Bool.and_eq_true, decide_eq_true_eq] at h
      cases c with
      | zero => exact h.1
      | succ c' => exact checkPackedEqAux_sound k (a / kBase) (b / kBase) h.2 c' (by omega)

def KronUpper (tau ccap : Nat) (tbl : Trie) (t : RepBinTree) : Prop :=
  TrieWF tau tbl ∧ trieGet tau tbl 0 = 0 ∧
  (∀ S c, 1 ≤ S → S < 2 ^ tau → c ≤ ccap → repTreeDP tau t S c ≤ kLimb (trieGet tau tbl S) c)

def KronExact (tau ccap : Nat) (tbl : Trie) (t : RepBinTree) : Prop :=
  TrieWF tau tbl ∧ trieGet tau tbl 0 = 0 ∧
  (∀ S c, 1 ≤ S → S < 2 ^ tau → c ≤ ccap → repTreeDP tau t S c = kLimb (trieGet tau tbl S) c)

theorem kronExact_implies_upper {tau ccap : Nat} {tbl : Trie} {t : RepBinTree}
    (h : KronExact tau ccap tbl t) : KronUpper tau ccap tbl t :=
  ⟨h.1, h.2.1, fun S c hS1 hSlt hc => Nat.le_of_eq (h.2.2 S c hS1 hSlt hc)⟩

def kronLeaf (tau r : Nat) : Trie :=
  trieOfFn tau (fun S => if S == 1 <<< r then 1 else 0)

theorem kronLeaf_zero (tau r : Nat) : trieGet tau (kronLeaf tau r) 0 = 0 := by
  rw [kronLeaf, trieGet_trieOfFn tau _ 0 (Nat.two_pow_pos tau)]
  have hpos : 0 < 1 <<< r := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos r
  have hne : (0 == 1 <<< r) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp [hne]

theorem kronLeaf_sound (tau r ccap : Nat) (_hr : r < tau) :
    KronExact tau ccap (kronLeaf tau r) (.leaf r) := by
  refine ⟨trieWF_trieOfFn tau _, kronLeaf_zero tau r, fun S c hS1 hSlt _ => ?_⟩
  rw [kronLeaf, trieGet_trieOfFn tau _ S hSlt]
  simp only [repTreeDP]
  have h1lt : 1 < kBase := by
    unfold kBase; rw [Nat.shiftLeft_eq, Nat.one_mul]
    simp
  by_cases hS : S = 1 <<< r <;> by_cases hc : c = 0
  · subst hS; subst hc
    have h1 : 1 % kBase = 1 := Nat.mod_eq_of_lt h1lt
    simp [kLimb, h1]
  · have hSb : (S == 1 <<< r) = true := Nat.beq_eq.mpr hS
    have hcb : (c == 0) = false := Bool.eq_false_iff.mpr (fun e => hc (Nat.beq_eq.mp e))
    simp only [hSb, hcb, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    have h1 : kLimb 1 c = 0 := by
      cases c with
      | zero => exact absurd rfl hc
      | succ c' =>
          have hd : 1 / kBase = 0 := Nat.div_eq_of_lt h1lt
          simp [kLimb, hd, trieGet_kLimb_zero]
    exact h1.symm
  · have hSf : (S == 1 <<< r) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
    simp [hSf, trieGet_kLimb_zero]
  · have hSf : (S == 1 <<< r) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
    simp [hSf, trieGet_kLimb_zero]

theorem kronLeaf_bounded (tau r M ba : Nat) (hba : 1 < ba) (hM : 1 ≤ M) :
    TrieLimbBounded tau M ba (kronLeaf tau r) := by
  apply trieLimbBounded_trieOfFn tau M ba (by omega)
  intro S _
  have h1lt : 1 < kBase := by
    unfold kBase; rw [Nat.shiftLeft_eq, Nat.one_mul]
    simp
  split
  · refine ⟨?_, fun c => ?_⟩
    · have hk1 : kBase ≤ kBase ^ M := by
        have h1 : kBase ^ 1 ≤ kBase ^ M := Nat.pow_le_pow_right kBase_pos hM
        simpa using h1
      omega
    · cases c with
      | zero =>
          have hmod : 1 % kBase = 1 := Nat.mod_eq_of_lt h1lt
          simp [kLimb, hmod]; exact hba
      | succ c' =>
          have hd : 1 / kBase = 0 := Nat.div_eq_of_lt h1lt
          simp [kLimb, hd, trieGet_kLimb_zero]; omega
  · exact ⟨pow_pos_of_pos kBase_pos M, fun c => by rw [trieGet_kLimb_zero]; omega⟩

theorem kronComb_sound {tau ccap M ba bb : Nat} {l r : RepBinTree} {tL tR tbl : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronUpper tau ccap tL l) (hKR : KronUpper tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hwf : TrieWF tau tbl) (hz : trieGet tau tbl 0 = 0)
    (hstep : ∀ S c, 1 ≤ S → S < 2 ^ tau → c ≤ ccap →
      kLimb (kronStepFn tau tL tR S) c ≤ kLimb (trieGet tau tbl S) c) :
    KronUpper tau ccap tbl (.node l r) := by
  refine ⟨hwf, hz, fun S c hS1 hSlt hc => ?_⟩
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  have hK := kLimb_kronStepFn hba hbb hKL.1 hKR.1 hbL hbR hCap S
  have hDomL : ∀ c' ≤ ccap, ∀ x, x < 2 ^ tau → repTreeDP tau l x c' ≤ kLimb (trieGet tau tL x) c' := by
    intro c' hc' x hx
    by_cases hx0 : x = 0
    · subst hx0; rw [repTreeDP_zero]; exact Nat.zero_le _
    · exact hKL.2.2 x c' (by omega) hx hc'
  have hDomR : ∀ c' ≤ ccap, ∀ y, y < 2 ^ tau → repTreeDP tau r y c' ≤ kLimb (trieGet tau tR y) c' := by
    intro c' hc' y hy
    by_cases hy0 : y = 0
    · subst hy0; rw [repTreeDP_zero]; exact Nat.zero_le _
    · exact hKR.2.2 y c' (by omega) hy hc'
  have hLe : repTreeDP tau (.node l r) S c ≤ kLimb (kronStepFn tau tL tR S) c := by
    cases c with
    | zero =>
        simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, sumOverCNat, Nat.sub_zero]
        rw [hK.2.1]
        exact sumDisjointOp_mono Nat.mul Nat.mul _ _ _ _ (fun _ _ _ _ ha hb => Nat.mul_le_mul ha hb)
          tau S (hDomL 0 (by omega)) (hDomR 0 (by omega))
    | succ c' =>
        simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte]
        rw [hK.2.2 c']
        apply Nat.add_le_add
        · exact Nat.add_le_add (hDomL c' (by omega) S hSlt) (hDomR c' (by omega) S hSlt)
        · apply sumOverCNat_mono (c' + 1); intro cL hcL
          exact sumDisjointOp_mono Nat.mul Nat.mul _ _ _ _ (fun _ _ _ _ ha hb => Nat.mul_le_mul ha hb)
            tau S (hDomL cL (by omega)) (hDomR (c' + 1 - cL) (by omega))
  exact Nat.le_trans hLe (hstep S c hS1 hSlt hc)

theorem kronExactComb_sound {tau ccap M ba bb : Nat} {l r : RepBinTree} {tL tR tbl : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronExact tau ccap tL l) (hKR : KronExact tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hwf : TrieWF tau tbl) (hz : trieGet tau tbl 0 = 0)
    (hstep : ∀ S c, 1 ≤ S → S < 2 ^ tau → c ≤ ccap →
      kLimb (kronStepFn tau tL tR S) c = kLimb (trieGet tau tbl S) c) :
    KronExact tau ccap tbl (.node l r) := by
  refine ⟨hwf, hz, fun S c hS1 hSlt hc => ?_⟩
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  have hK := kLimb_kronStepFn hba hbb hKL.1 hKR.1 hbL hbR hCap S
  have hDomL : ∀ c' ≤ ccap, ∀ x, x < 2 ^ tau → repTreeDP tau l x c' = kLimb (trieGet tau tL x) c' := by
    intro c' hc' x hx
    by_cases hx0 : x = 0
    · subst hx0; rw [repTreeDP_zero, hKL.2.1, trieGet_kLimb_zero]
    · exact hKL.2.2 x c' (by omega) hx hc'
  have hDomR : ∀ c' ≤ ccap, ∀ y, y < 2 ^ tau → repTreeDP tau r y c' = kLimb (trieGet tau tR y) c' := by
    intro c' hc' y hy
    by_cases hy0 : y = 0
    · subst hy0; rw [repTreeDP_zero, hKR.2.1, trieGet_kLimb_zero]
    · exact hKR.2.2 y c' (by omega) hy hc'
  rw [← hstep S c hS1 hSlt hc]
  cases c with
  | zero =>
      simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, sumOverCNat, Nat.sub_zero]
      rw [hK.2.1]
      exact sumDisjointOp_congr Nat.mul tau S (hDomL 0 (by omega)) (hDomR 0 (by omega))
  | succ c' =>
      simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte]
      rw [hK.2.2 c']
      congr 1
      · rw [hDomL c' (by omega) S hSlt, hDomR c' (by omega) S hSlt]
      · apply sumOverCNat_congr_le (c' + 1); intro cL hcL
        exact sumDisjointOp_congr Nat.mul tau S (hDomL cL (by omega)) (hDomR (c' + 1 - cL) (by omega))

theorem kronComb_sym_sound {tau ccap M ba bb : Nat} {l r : RepBinTree} {tL tR tbl : Trie}
    (orbReps : List Nat) (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronUpper tau ccap tL l) (hKR : KronUpper tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hwf : TrieWF tau tbl) (hz : trieGet tau tbl 0 = 0)
    (hInvL : checkRotInv tau tL = true)
    (hInvR : checkRotInv tau tR = true)
    (hInvT : checkRotInv tau tbl = true)
    (hCov : checkOrbCovers tau orbReps = true)
    (hStep : checkList (fun S => checkPackedLeAux (ccap + 1) (kronStepFn tau tL tR S) (trieGet tau tbl S)) orbReps = true) :
    KronUpper tau ccap tbl (.node l r) := by
  refine kronComb_sound hba hbb hKL hKR hbL hbR hCap hwf hz (fun S c hS1 hSlt hc => ?_)
  have hf : ∀ x, x < 2 ^ tau → kLimb (kronStepFn tau tL tR (rotR1 tau x)) c = kLimb (kronStepFn tau tL tR x) c := by
    intro x hx
    rw [kronStepFn_rotR1 hKL.1 hKR.1 (rotInv_of_checkRotInv hInvL) (rotInv_of_checkRotInv hInvR) x hx]
  have hg : ∀ x, x < 2 ^ tau → kLimb (trieGet tau tbl (rotR1 tau x)) c = kLimb (trieGet tau tbl x) c := by
    intro x hx; rw [rotInv_of_checkRotInv hInvT x hx]
  exact rotInv_le_of_orbReps (fun x => kLimb (kronStepFn tau tL tR x) c)
    (fun x => kLimb (trieGet tau tbl x) c) orbReps hCov hf hg
    (fun s hs => checkPackedLeAux_sound (ccap + 1) _ _ (checkList_sound _ orbReps hStep s hs) c (by omega))
    S hS1 hSlt

theorem kronUpper_shiftTree1 {tau ccap : Nat} {tbl tblRot : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hK : KronUpper tau ccap tbl t)
    (hwf : TrieWF tau tblRot) (hz : trieGet tau tblRot 0 = 0)
    (hrot : ∀ S c, 1 ≤ S → S < 2 ^ tau → c ≤ ccap →
      kLimb (trieGet tau tbl (rotR1 tau S)) c ≤ kLimb (trieGet tau tblRot S) c) :
    KronUpper tau ccap tblRot (shiftTree1 tau t) := by
  refine ⟨hwf, hz, fun S c hS1 hSlt hc => ?_⟩
  rw [repTreeDP_shiftTree1 tau t ht S c hSlt]
  exact Nat.le_trans (hK.2.2 (rotR1 tau S) c (rotR1_ne_zero hS1 hSlt) (rotR1_lt tau S) hc)
    (hrot S c hS1 hSlt hc)

theorem kronUpper_of_rotInv {tau ccap : Nat} (htau : 1 ≤ tau) {tbl : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hK : KronUpper tau ccap tbl t)
    (hInv : checkRotInv tau tbl = true) :
    ∀ sh : Nat, KronUpper tau ccap tbl (shiftTree tau sh t)
  | 0 => hK
  | sh + 1 =>
      kronUpper_shiftTree1 (allLabelsBelow_shiftTree htau t ht sh)
        (kronUpper_of_rotInv htau ht hK hInv sh) hK.1 hK.2.1
        (fun S _ _ hSlt _ => by rw [rotInv_of_checkRotInv hInv S hSlt]; exact Nat.le_refl _)

def trieRotL (tau sh : Nat) (tbl : Trie) : Trie :=
  trieOfFn tau (fun S => trieGet tau tbl (rotR tau sh S))

theorem trieWF_trieRotL (tau sh : Nat) (tbl : Trie) : TrieWF tau (trieRotL tau sh tbl) :=
  trieWF_trieOfFn tau _

theorem trieLimbBounded_trieRotL {tau sh M ba : Nat} {tbl : Trie} (hba : 0 < ba)
    (hb : TrieLimbBounded tau M ba tbl) :
    TrieLimbBounded tau M ba (trieRotL tau sh tbl) :=
  trieLimbBounded_trieOfFn tau M ba hba _ (fun S _ => hb (rotR tau sh S))

theorem kronExact_trieRotL {tau sh ccap : Nat} (htau : 1 ≤ tau) {tbl : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hK : KronExact tau ccap tbl t) :
    KronExact tau ccap (trieRotL tau sh tbl) (shiftTree tau sh t) := by
  refine ⟨trieWF_trieRotL tau sh tbl, ?_, fun S c hS1 hSlt hc => ?_⟩
  · rw [trieRotL, trieGet_trieOfFn tau _ 0 (Nat.two_pow_pos tau)]
    have hr0 : rotR tau sh 0 = 0 := by
      clear hK ht
      induction sh with
      | zero => simp [rotR]
      | succ sh' ih =>
          simp only [rotR, ih]
          cases tau with
          | zero => rfl
          | succ _ => simp [rotR1]
    rw [hr0, hK.2.1]
  · rw [repTreeDP_shiftTree tau htau t ht sh S c hSlt,
        trieRotL, trieGet_trieOfFn tau _ S hSlt]
    exact hK.2.2 (rotR tau sh S) c (rotR_ne_zero tau hS1 hSlt) (rotR_lt tau sh S) hc

def packedPrefixSum (v : Nat) : Nat → Nat
  | 0 => kLimb v 0
  | c + 1 => packedPrefixSum v c + kLimb v (c + 1)

theorem packedPrefixSum_eq_sumOverCNat (v : Nat) :
    ∀ t : Nat, packedPrefixSum v t = sumOverCNat (kLimb v) t
  | 0 => rfl
  | t + 1 => by
      simp only [packedPrefixSum, sumOverCNat, packedPrefixSum_eq_sumOverCNat v t]
      omega

theorem kronUpper_refute {tau K tOpen ccap : Nat} {tbl : Trie}
    (hc : tOpen ≤ ccap) (hK : KronUpper tau ccap tbl (canonicalRepHeap tau K))
    (href : packedPrefixSum (trieGet tau tbl ((1 <<< tau) - 1)) tOpen * 2 ^ 25 <
            2 ^ (tau * K + wGrind tau K)) :
    ¬ interleavedAdmissible tau K tOpen := by
  intro hadm
  have htau := hadm.1
  have hS1 : 1 ≤ (1 <<< tau) - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h2 : 2 ≤ 2 ^ tau := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) htau
    omega
  have hSlt : (1 <<< tau) - 1 < 2 ^ tau := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have hcnt : interleavedCumCount tau K tOpen ≤ packedPrefixSum (trieGet tau tbl ((1 <<< tau) - 1)) tOpen := by
    unfold interleavedCumCount
    rw [packedPrefixSum_eq_sumOverCNat]
    exact sumOverCNat_mono tOpen (fun c hcc => hK.2.2 ((1 <<< tau) - 1) c hS1 hSlt (by omega))
  have hmul := Nat.mul_le_mul_right (2 ^ 25) hcnt
  have hadm_cnt := hadm.2.2.2.2
  omega

theorem kronUpper_root_refute {tau K tOpen ccap M ba bb : Nat} {l r : RepBinTree} {tL tR : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (heq : canonicalRepHeap tau K = .node l r)
    (hKL : KronUpper tau ccap tL l) (hKR : KronUpper tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hc : tOpen ≤ ccap)
    (href : packedPrefixSum (kronStepFn tau tL tR ((1 <<< tau) - 1)) tOpen * 2 ^ 25 <
            2 ^ (tau * K + wGrind tau K)) :
    ¬ interleavedAdmissible tau K tOpen := by
  intro hadm
  have htau := hadm.1
  have hS1 : 1 ≤ (1 <<< tau) - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h2 : 2 ≤ 2 ^ tau := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) htau
    omega
  have hSlt : (1 <<< tau) - 1 < 2 ^ tau := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have hKt := kLimb_kronStepFn hba hbb hKL.1 hKR.1 hbL hbR hCap
  have hDomL : ∀ c' ≤ ccap, ∀ x, x < 2 ^ tau → repTreeDP tau l x c' ≤ kLimb (trieGet tau tL x) c' := by
    intro c' hc' x hx
    by_cases hx0 : x = 0
    · subst hx0; rw [repTreeDP_zero]; exact Nat.zero_le _
    · exact hKL.2.2 x c' (by omega) hx hc'
  have hDomR : ∀ c' ≤ ccap, ∀ y, y < 2 ^ tau → repTreeDP tau r y c' ≤ kLimb (trieGet tau tR y) c' := by
    intro c' hc' y hy
    by_cases hy0 : y = 0
    · subst hy0; rw [repTreeDP_zero]; exact Nat.zero_le _
    · exact hKR.2.2 y c' (by omega) hy hc'
  have hSf : (((1 <<< tau) - 1) == 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  have hcnt : interleavedCumCount tau K tOpen ≤
      packedPrefixSum (kronStepFn tau tL tR ((1 <<< tau) - 1)) tOpen := by
    unfold interleavedCumCount
    rw [heq, packedPrefixSum_eq_sumOverCNat]
    apply sumOverCNat_mono tOpen; intro c hcc
    have hKc := hKt ((1 <<< tau) - 1)
    cases c with
    | zero =>
        simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, sumOverCNat, Nat.sub_zero]
        rw [hKc.2.1]
        exact sumDisjointOp_mono Nat.mul Nat.mul _ _ _ _ (fun _ _ _ _ ha hb => Nat.mul_le_mul ha hb)
          tau ((1 <<< tau) - 1) (hDomL 0 (by omega)) (hDomR 0 (by omega))
    | succ c' =>
        simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte]
        rw [hKc.2.2 c']
        apply Nat.add_le_add
        · exact Nat.add_le_add (hDomL c' (by omega) ((1 <<< tau) - 1) hSlt) (hDomR c' (by omega) ((1 <<< tau) - 1) hSlt)
        · apply sumOverCNat_mono (c' + 1); intro cL hcL
          exact sumDisjointOp_mono Nat.mul Nat.mul _ _ _ _ (fun _ _ _ _ ha hb => Nat.mul_le_mul ha hb)
            tau ((1 <<< tau) - 1) (hDomL cL (by omega)) (hDomR (c' + 1 - cL) (by omega))
  have hmul := Nat.mul_le_mul_right (2 ^ 25) hcnt
  have hadm_cnt := hadm.2.2.2.2
  omega

theorem kronExact_admissible {tau K tOpen ccap M ba bb : Nat} {l r : RepBinTree} {tL tR : Trie}
    (htau : 1 ≤ tau) (hK1 : 1 ≤ K) (hcap : tau * 2 ^ K ≤ 2 ^ 20) (hwg : wGrind tau K ≤ 25)
    (hba : 0 < ba) (hbb : 0 < bb)
    (heq : canonicalRepHeap tau K = .node l r)
    (hKL : KronExact tau ccap tL l) (hKR : KronExact tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hc : tOpen ≤ ccap)
    (hwit : 2 ^ (tau * K + wGrind tau K) ≤
            packedPrefixSum (kronStepFn tau tL tR ((1 <<< tau) - 1)) tOpen * 2 ^ 25) :
    interleavedAdmissible tau K tOpen := by
  refine ⟨htau, hK1, hcap, hwg, ?_⟩
  have hS1 : 1 ≤ (1 <<< tau) - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h2 : 2 ≤ 2 ^ tau := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) htau
    omega
  have hSlt : (1 <<< tau) - 1 < 2 ^ tau := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have hKt := kLimb_kronStepFn hba hbb hKL.1 hKR.1 hbL hbR hCap
  have hDomL : ∀ c' ≤ ccap, ∀ x, x < 2 ^ tau → repTreeDP tau l x c' = kLimb (trieGet tau tL x) c' := by
    intro c' hc' x hx
    by_cases hx0 : x = 0
    · subst hx0; rw [repTreeDP_zero, hKL.2.1, trieGet_kLimb_zero]
    · exact hKL.2.2 x c' (by omega) hx hc'
  have hDomR : ∀ c' ≤ ccap, ∀ y, y < 2 ^ tau → repTreeDP tau r y c' = kLimb (trieGet tau tR y) c' := by
    intro c' hc' y hy
    by_cases hy0 : y = 0
    · subst hy0; rw [repTreeDP_zero, hKR.2.1, trieGet_kLimb_zero]
    · exact hKR.2.2 y c' (by omega) hy hc'
  have hSf : (((1 <<< tau) - 1) == 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  have hcnt : packedPrefixSum (kronStepFn tau tL tR ((1 <<< tau) - 1)) tOpen =
      interleavedCumCount tau K tOpen := by
    unfold interleavedCumCount
    rw [heq, packedPrefixSum_eq_sumOverCNat]
    symm
    apply sumOverCNat_congr_le tOpen; intro c hcc
    have hKc := hKt ((1 <<< tau) - 1)
    cases c with
    | zero =>
        simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, sumOverCNat, Nat.sub_zero]
        rw [hKc.2.1]
        exact sumDisjointOp_congr Nat.mul tau ((1 <<< tau) - 1) (hDomL 0 (by omega)) (hDomR 0 (by omega))
    | succ c' =>
        simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte]
        rw [hKc.2.2 c']
        congr 1
        · rw [hDomL c' (by omega) ((1 <<< tau) - 1) hSlt, hDomR c' (by omega) ((1 <<< tau) - 1) hSlt]
        · apply sumOverCNat_congr_le (c' + 1); intro cL hcL
          exact sumDisjointOp_congr Nat.mul tau ((1 <<< tau) - 1)
            (hDomL cL (by omega)) (hDomR (c' + 1 - cL) (by omega))
  rw [← hcnt]
  exact hwit

/-! ## Section 6: Exact `graftTree` + `seqDP` Factorization (`τ = 8`) & Packed Dot Bound -/

def graftTree : BinTree → RepBinTree → RepBinTree
  | .leaf, sub => sub
  | .node l r, sub => .node (graftTree l sub) (graftTree r sub)

theorem allLabelsBelow_graftTree {tau : Nat} (sub : RepBinTree) (hs : AllLabelsBelow tau sub) :
    ∀ top : BinTree, AllLabelsBelow tau (graftTree top sub)
  | .leaf => hs
  | .node l r => ⟨allLabelsBelow_graftTree sub hs l, allLabelsBelow_graftTree sub hs r⟩

theorem repPerfect_add_mul (tau : Nat) (htau : 1 ≤ tau) :
    ∀ (h start q : Nat), repPerfect tau h (start + tau * q) = repPerfect tau h start
  | 0, start, q => by
      simp only [repPerfect]; congr 1; exact Nat.add_mul_mod_self_left start tau q
  | h + 1, start, q => by
      simp only [repPerfect]
      rw [repPerfect_add_mul tau htau h start q,
          show start + tau * q + 2 ^ h = (start + 2 ^ h) + tau * q by omega,
          repPerfect_add_mul tau htau h (start + 2 ^ h) q]

theorem repPerfect_8_graft : ∀ (K start : Nat),
    repPerfect 8 (K + 3) start = graftTree (perfectTree K) (repPerfect 8 3 start)
  | 0, _ => rfl
  | K + 1, start => by
      have hL : repPerfect 8 (K + 1 + 3) start =
          .node (repPerfect 8 (K + 3) start) (repPerfect 8 (K + 3) (start + 2 ^ (K + 3))) := rfl
      have hR : graftTree (perfectTree (K + 1)) (repPerfect 8 3 start) =
          .node (graftTree (perfectTree K) (repPerfect 8 3 start))
                (graftTree (perfectTree K) (repPerfect 8 3 start)) := rfl
      have hpow : 2 ^ (K + 3) = 8 * 2 ^ K := by
        rw [show K + 3 = 3 + K by omega, Nat.pow_add]
      rw [hL, hR, hpow, repPerfect_add_mul 8 (by decide) (K + 3) start (2 ^ K), repPerfect_8_graft K start]

theorem canonicalRepHeap_8_of_log2 {K : Nat} (hlog : Nat.log2 (8 * 2 ^ K - 1) = K + 2) :
    canonicalRepHeap 8 K = graftTree (perfectTree K) (repPerfect 8 3 0) := by
  have hL : 2 ≤ 8 * 2 ^ K := by
    have hp := Nat.two_pow_pos K
    omega
  have hnot : ¬ (8 * 2 ^ K ≤ 1) := by omega
  have hp3 : 2 ^ (K + 2 + 1) = 8 * 2 ^ K := by
    rw [show K + 2 + 1 = 3 + K by omega, Nat.pow_add]
  simp only [canonicalRepHeap, hnot, ↓reduceIte, hlog, hp3, Nat.sub_self]
  rw [show 8 * 2 ^ K = 2 ^ (K + 2 + 1) by omega,
      repBuildHeapOctave_perfect_end 8 (K + 2) 0,
      show K + 2 + 1 = K + 3 by omega,
      repPerfect_8_graft K 0]

theorem sumDisjointOp_add_left (f1 f2 g : Nat → Nat) : ∀ (d S : Nat),
    sumDisjointOp Nat.mul (fun x => f1 x + f2 x) g d S =
    sumDisjointOp Nat.mul f1 g d S + sumDisjointOp Nat.mul f2 g d S
  | 0, S => by
      simp only [sumDisjointOp]
      split
      · simp [Nat.mul_eq, Nat.add_mul]
      · rfl
  | d + 1, S => by
      simp only [sumDisjointOp]
      split
      · exact sumDisjointOp_add_left (fun k => f1 (2 * k)) (fun k => f2 (2 * k)) (fun k => g (2 * k)) d (S / 2)
      · rw [sumDisjointOp_add_left (fun k => f1 (2 * k + 1)) (fun k => f2 (2 * k + 1)) (fun k => g (2 * k)) d (S / 2),
            sumDisjointOp_add_left (fun k => f1 (2 * k)) (fun k => f2 (2 * k)) (fun k => g (2 * k + 1)) d (S / 2)]
        omega

theorem sumDisjointOp_add_right (f g1 g2 : Nat → Nat) : ∀ (d S : Nat),
    sumDisjointOp Nat.mul f (fun y => g1 y + g2 y) d S =
    sumDisjointOp Nat.mul f g1 d S + sumDisjointOp Nat.mul f g2 d S
  | 0, S => by
      simp only [sumDisjointOp]
      split
      · simp [Nat.mul_eq, Nat.mul_add]
      · rfl
  | d + 1, S => by
      simp only [sumDisjointOp]
      split
      · exact sumDisjointOp_add_right (fun k => f (2 * k)) (fun k => g1 (2 * k)) (fun k => g2 (2 * k)) d (S / 2)
      · rw [sumDisjointOp_add_right (fun k => f (2 * k + 1)) (fun k => g1 (2 * k)) (fun k => g2 (2 * k)) d (S / 2),
            sumDisjointOp_add_right (fun k => f (2 * k)) (fun k => g1 (2 * k + 1)) (fun k => g2 (2 * k + 1)) d (S / 2)]
        omega

theorem sumDisjointOp_assoc (f g h : Nat → Nat) : ∀ (d S : Nat),
    sumDisjointOp Nat.mul (fun s1 => sumDisjointOp Nat.mul f g d s1) h d S =
    sumDisjointOp Nat.mul f (fun s2 => sumDisjointOp Nat.mul g h d s2) d S
  | 0, S => by
      simp only [sumDisjointOp]
      split
      · simp [Nat.mul_eq, Nat.mul_assoc]
      · rfl
  | d + 1, S => by
      have hev : ∀ (a b : Nat → Nat),
          (fun k => sumDisjointOp Nat.mul a b (d + 1) (2 * k)) =
          (fun k => sumDisjointOp Nat.mul (fun j => a (2 * j)) (fun j => b (2 * j)) d k) := by
        intro a b; funext k; simp only [sumDisjointOp, show (2 * k) % 2 = 0 by omega,
          beq_self_eq_true, ↓reduceIte, show (2 * k) / 2 = k by omega]
      have hod : ∀ (a b : Nat → Nat),
          (fun k => sumDisjointOp Nat.mul a b (d + 1) (2 * k + 1)) =
          (fun k => sumDisjointOp Nat.mul (fun j => a (2 * j + 1)) (fun j => b (2 * j)) d k +
                    sumDisjointOp Nat.mul (fun j => a (2 * j)) (fun j => b (2 * j + 1)) d k) := by
        intro a b; funext k; simp only [sumDisjointOp, show ((2 * k + 1) % 2 == 0) = false by
          apply Bool.eq_false_iff.mpr; intro e; have := Nat.beq_eq.mp e; omega,
          Bool.false_eq_true, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]
      conv => lhs; rw [sumDisjointOp]
      conv => rhs; rw [sumDisjointOp]
      split
      · rw [hev f g, hev g h]
        exact sumDisjointOp_assoc (fun k => f (2 * k)) (fun k => g (2 * k)) (fun k => h (2 * k)) d (S / 2)
      · rw [hod f g, hev f g, hev g h, hod g h]
        rw [sumDisjointOp_add_left, sumDisjointOp_add_right,
            sumDisjointOp_assoc (fun k => f (2 * k + 1)) (fun k => g (2 * k)) (fun k => h (2 * k)) d (S / 2),
            sumDisjointOp_assoc (fun k => f (2 * k)) (fun k => g (2 * k + 1)) (fun k => h (2 * k)) d (S / 2),
            sumDisjointOp_assoc (fun k => f (2 * k)) (fun k => g (2 * k)) (fun k => h (2 * k + 1)) d (S / 2)]
        exact Nat.add_assoc _ _ _

theorem sumDisjointOp_sumOverCNat_left (F : Nat → Nat → Nat) (g : Nat → Nat) (n d S : Nat) :
    sumDisjointOp Nat.mul (fun x => sumOverCNat (F x) n) g d S =
    sumOverCNat (fun i => sumDisjointOp Nat.mul (fun x => F x i) g d S) n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
      simp only [sumOverCNat]
      rw [sumDisjointOp_add_left (fun x => F x (n' + 1)) (fun x => sumOverCNat (F x) n') g d S, ih]

theorem sumDisjointOp_sumOverCNat_right (f : Nat → Nat) (G : Nat → Nat → Nat) (n d S : Nat) :
    sumDisjointOp Nat.mul f (fun y => sumOverCNat (G y) n) d S =
    sumOverCNat (fun i => sumDisjointOp Nat.mul f (fun y => G y i) d S) n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
      simp only [sumOverCNat]
      rw [sumDisjointOp_add_right f (fun y => G y (n' + 1)) (fun y => sumOverCNat (G y) n') d S, ih]

theorem sumOverCNat_assoc : ∀ (n : Nat) (A : Nat → Nat → Nat → Nat),
    sumOverCNat (fun ab => sumOverCNat (fun a => A a (ab - a) (n - ab)) ab) n =
    sumOverCNat (fun a => sumOverCNat (fun b => A a b (n - a - b)) (n - a)) n
  | 0, _ => rfl
  | n + 1, A => by
      have ih := sumOverCNat_assoc n (fun a b d => A a b (d + 1))
      have hL : sumOverCNat (fun ab => sumOverCNat (fun a => A a (ab - a) (n + 1 - ab)) ab) (n + 1) =
          sumOverCNat (fun a => A a (n + 1 - a) 0) (n + 1) +
          sumOverCNat (fun ab => sumOverCNat (fun a => A a (ab - a) (n - ab + 1)) ab) n := by
        simp only [sumOverCNat, Nat.sub_self]
        congr 1
        apply sumOverCNat_congr_le n; intro ab hab
        rw [show n + 1 - ab = n - ab + 1 by omega]
      have hR : sumOverCNat (fun a => sumOverCNat (fun b => A a b (n + 1 - a - b)) (n + 1 - a)) (n + 1) =
          A (n + 1) 0 0 +
          sumOverCNat (fun a => A a (n + 1 - a) 0 +
            sumOverCNat (fun b => A a b (n - a - b + 1)) (n - a)) n := by
        simp only [sumOverCNat, Nat.sub_self]
        congr 1
        apply sumOverCNat_congr_le n; intro a ha
        rw [show n + 1 - a = (n - a) + 1 by omega]
        simp only [sumOverCNat, Nat.sub_self]
        congr 1
        apply sumOverCNat_congr_le (n - a); intro b hb
        rw [show n - a + 1 - b = n - a - b + 1 by omega]
      rw [hL, hR, sumOverCNat_add, ← ih]
      simp only [sumOverCNat, Nat.sub_self]
      omega

def convDisj (tau : Nat) (F G : Nat → Nat → Nat) (S c : Nat) : Nat :=
  sumOverCNat (fun cL => sumDisjointOp Nat.mul (fun sL => F sL cL) (fun sR => G sR (c - cL)) tau S) c

theorem convDisj_congr {tau : Nat} {F1 F2 G1 G2 : Nat → Nat → Nat} (S c : Nat)
    (hF : ∀ s c', s < 2 ^ tau → c' ≤ c → F1 s c' = F2 s c')
    (hG : ∀ s c', s < 2 ^ tau → c' ≤ c → G1 s c' = G2 s c') :
    convDisj tau F1 G1 S c = convDisj tau F2 G2 S c := by
  unfold convDisj
  apply sumOverCNat_congr_le c; intro cL hcL
  exact sumDisjointOp_congr Nat.mul tau S (fun x hx => hF x cL hx hcL) (fun y hy => hG y (c - cL) hy (by omega))

theorem convDisj_add_left (tau : Nat) (F1 F2 G : Nat → Nat → Nat) (S c : Nat) :
    convDisj tau (fun s x => F1 s x + F2 s x) G S c =
    convDisj tau F1 G S c + convDisj tau F2 G S c := by
  unfold convDisj
  rw [← sumOverCNat_add]
  apply sumOverCNat_congr; intro cL
  exact sumDisjointOp_add_left (fun sL => F1 sL cL) (fun sL => F2 sL cL) (fun sR => G sR (c - cL)) tau S

theorem convDisj_add_right (tau : Nat) (F G1 G2 : Nat → Nat → Nat) (S c : Nat) :
    convDisj tau F (fun s x => G1 s x + G2 s x) S c =
    convDisj tau F G1 S c + convDisj tau F G2 S c := by
  unfold convDisj
  rw [← sumOverCNat_add]
  apply sumOverCNat_congr; intro cL
  exact sumDisjointOp_add_right (fun sL => F sL cL) (fun sR => G1 sR (c - cL)) (fun sR => G2 sR (c - cL)) tau S

theorem convDisj_assoc (tau : Nat) (F G H : Nat → Nat → Nat) (S c : Nat) :
    convDisj tau (convDisj tau F G) H S c = convDisj tau F (convDisj tau G H) S c := by
  unfold convDisj
  have hL : sumOverCNat (fun cL => sumDisjointOp Nat.mul
      (fun sL => sumOverCNat (fun a => sumDisjointOp Nat.mul (fun s1 => F s1 a) (fun s2 => G s2 (cL - a)) tau sL) cL)
      (fun sR => H sR (c - cL)) tau S) c =
      sumOverCNat (fun ab => sumOverCNat (fun a =>
        sumDisjointOp Nat.mul (fun s1 => F s1 a)
          (fun s23 => sumDisjointOp Nat.mul (fun s2 => G s2 (ab - a)) (fun s3 => H s3 (c - ab)) tau s23) tau S) ab) c := by
    apply sumOverCNat_congr_le c; intro ab _
    rw [sumDisjointOp_sumOverCNat_left]
    apply sumOverCNat_congr_le ab; intro a _
    exact sumDisjointOp_assoc (fun s1 => F s1 a) (fun s2 => G s2 (ab - a)) (fun s3 => H s3 (c - ab)) tau S
  have hR : sumOverCNat (fun a => sumDisjointOp Nat.mul (fun s1 => F s1 a)
      (fun s23 => sumOverCNat (fun b => sumDisjointOp Nat.mul (fun s2 => G s2 b) (fun s3 => H s3 (c - a - b)) tau s23) (c - a)) tau S) c =
      sumOverCNat (fun a => sumOverCNat (fun b =>
        sumDisjointOp Nat.mul (fun s1 => F s1 a)
          (fun s23 => sumDisjointOp Nat.mul (fun s2 => G s2 b) (fun s3 => H s3 (c - a - b)) tau s23) tau S) (c - a)) c := by
    apply sumOverCNat_congr_le c; intro a _
    exact sumDisjointOp_sumOverCNat_right _ _ _ tau S
  rw [hL, hR]
  exact sumOverCNat_assoc c (fun a b d =>
    sumDisjointOp Nat.mul (fun s1 => F s1 a)
      (fun s23 => sumDisjointOp Nat.mul (fun s2 => G s2 b) (fun s3 => H s3 d) tau s23) tau S)

def seqDP (tau : Nat) (sub : RepBinTree) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | 1, S, c => repTreeDP tau sub S c
  | r + 2, S, c => convDisj tau (seqDP tau sub (r + 1)) (repTreeDP tau sub) S c

theorem sumDisjointOp_eq_zero_of (op : Nat → Nat → Nat) (f g : Nat → Nat) (d S : Nat)
    (h : ∀ x y, x < 2 ^ d → y < 2 ^ d → (x &&& y = 0) → (x ||| y = S) → op (f x) (g y) = 0) :
    sumDisjointOp op f g d S = 0 := by
  rw [sumDisjointOp_eq_sumOverPow2]
  conv => rhs; rw [← sumOverPow2_zero d]
  apply sumOverPow2_congr d; intro a ha
  conv => rhs; rw [← sumOverPow2_zero d]
  apply sumOverPow2_congr d; intro b hb
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact h a b ha hb hc.1 hc.2
  · rfl

theorem bitPopK_eq_zero_iff_zero : ∀ {d x : Nat}, x < 2 ^ d → (bitPopK d x = 0 ↔ x = 0)
  | 0, x, hx => by simp at hx; subst hx; simp [bitPopK]
  | d + 1, x, hx => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      simp only [bitPopK]
      have ih := @bitPopK_eq_zero_iff_zero d (x / 2) (by omega)
      omega

theorem seqDP_zero (tau : Nat) (sub : RepBinTree) : ∀ (r c : Nat), seqDP tau sub r 0 c = 0
  | 0, _ => rfl
  | 1, c => repTreeDP_zero tau sub c
  | r + 2, c => by
      simp only [seqDP, convDisj]
      apply sumOverCNat_eq_zero; intro cL
      apply sumDisjointOp_eq_zero_of; intro a _ _ _ _ hor
      have ⟨ha0, _⟩ := nat_lor_eq_zero hor
      subst ha0
      rw [seqDP_zero tau sub (r + 1) cL, Nat.mul_eq, Nat.zero_mul]

theorem seqDP_gt_bitPopK (tau : Nat) (sub : RepBinTree) :
    ∀ (r S c : Nat), S < 2 ^ tau → bitPopK tau S < r → seqDP tau sub r S c = 0
  | 0, _, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | 1, S, c, hS, hr => by
      have hb0 : bitPopK tau S = 0 := by omega
      have hS0 := (bitPopK_eq_zero_iff_zero hS).mp hb0
      subst hS0; exact repTreeDP_zero tau sub c
  | r + 2, S, c, hS, hr => by
      simp only [seqDP, convDisj]
      apply sumOverCNat_eq_zero; intro cL
      apply sumDisjointOp_eq_zero_of; intro x y hx hy hdisj hor
      by_cases hy0 : y = 0
      · subst hy0; rw [repTreeDP_zero, Nat.mul_eq, Nat.mul_zero]
      · have hypos : 1 ≤ bitPopK tau y := by
          have := mt (bitPopK_eq_zero_iff_zero hy).mp hy0
          omega
        have hpop : bitPopK tau S = bitPopK tau x + bitPopK tau y := by
          rw [← hor]; exact bitPopK_disjoint_add tau x y hdisj
        rw [seqDP_gt_bitPopK tau sub (r + 1) x cL hx (by omega), Nat.mul_eq, Nat.zero_mul]

theorem seqDP_add (tau : Nat) (sub : RepBinTree) (r1 : Nat) (hr1 : 1 ≤ r1) :
    ∀ (r2 : Nat) (_ : 1 ≤ r2) (S c : Nat),
      seqDP tau sub (r1 + r2) S c = convDisj tau (seqDP tau sub r1) (seqDP tau sub r2) S c
  | 0, hr2, _, _ => absurd hr2 (Nat.not_lt_zero _)
  | 1, _, S, c => by
      have h1 : ∃ k, r1 = k + 1 := ⟨r1 - 1, by omega⟩
      rcases h1 with ⟨k, rfl⟩
      rfl
  | r2' + 2, _, S, c => by
      have ih := seqDP_add tau sub r1 hr1 (r2' + 1) (by omega)
      have hL : seqDP tau sub (r1 + (r2' + 2)) S c =
          convDisj tau (seqDP tau sub (r1 + (r2' + 1))) (repTreeDP tau sub) S c := by
        have h1 : ∃ k, r1 + r2' = k := ⟨r1 + r2', rfl⟩
        rw [show r1 + (r2' + 2) = (r1 + r2') + 2 by omega]
        rfl
      rw [hL]
      have hcon1 : convDisj tau (seqDP tau sub (r1 + (r2' + 1))) (repTreeDP tau sub) S c =
          convDisj tau (convDisj tau (seqDP tau sub r1) (seqDP tau sub (r2' + 1))) (repTreeDP tau sub) S c := by
        apply convDisj_congr S c
        · intro s c' _ _; exact ih s c'
        · intro _ _ _ _; rfl
      rw [hcon1, convDisj_assoc]
      rfl

def sum1toM : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sum1toM m f + f (m + 1)

theorem sum1toM_add (f g : Nat → Nat) : ∀ m : Nat,
    sum1toM m (fun r => f r + g r) = sum1toM m f + sum1toM m g
  | 0 => rfl
  | m + 1 => by simp only [sum1toM, sum1toM_add f g m]; omega

theorem sum1toM_congr {f g : Nat → Nat} : ∀ m : Nat,
    (∀ r, 1 ≤ r → r ≤ m → f r = g r) → sum1toM m f = sum1toM m g
  | 0, _ => rfl
  | m + 1, h => by
      simp only [sum1toM, sum1toM_congr m (fun r hr1 hrm => h r hr1 (by omega)), h (m + 1) (by omega) (by omega)]

theorem sum1toM_eq_zero {f : Nat → Nat} : ∀ m : Nat,
    (∀ r, 1 ≤ r → r ≤ m → f r = 0) → sum1toM m f = 0
  | 0, _ => rfl
  | m + 1, h => by simp only [sum1toM, sum1toM_eq_zero m (fun r hr1 hrm => h r hr1 (by omega)), h (m + 1) (by omega) (by omega)]

theorem sum1toM_mono {f g : Nat → Nat} : ∀ m : Nat,
    (∀ r, 1 ≤ r → r ≤ m → f r ≤ g r) → sum1toM m f ≤ sum1toM m g
  | 0, _ => Nat.le_refl 0
  | m + 1, h => by
      simp only [sum1toM]
      exact Nat.add_le_add (sum1toM_mono m (fun r hr1 hrm => h r hr1 (by omega))) (h (m + 1) (by omega) (by omega))

theorem sum1toM_sumOverCNat (F : Nat → Nat → Nat) (m : Nat) : ∀ n : Nat,
    sum1toM m (fun r => sumOverCNat (F r) n) = sumOverCNat (fun c => sum1toM m (fun r => F r c)) n := by
  intro n; induction m with
  | zero => exact (sumOverCNat_eq_zero (fun _ => rfl) n).symm
  | succ m' ih => simp only [sum1toM, ih, sumOverCNat_add]

theorem convDisj_sum1toM_left (tau : Nat) (F : Nat → Nat → Nat → Nat) (G : Nat → Nat → Nat)
    (m S c : Nat) :
    convDisj tau (fun s x => sum1toM m (fun r => F r s x)) G S c =
    sum1toM m (fun r => convDisj tau (F r) G S c) := by
  induction m with
  | zero =>
      unfold convDisj
      exact sumOverCNat_eq_zero (fun _ => sumDisjointOp_zero_left Nat.mul Nat.zero_mul _ tau S) c
  | succ m' ih =>
      simp only [sum1toM]
      rw [convDisj_add_left tau (fun s x => sum1toM m' (fun r => F r s x)) (F (m' + 1)) G S c, ih]

theorem convDisj_sum1toM_right (tau : Nat) (F : Nat → Nat → Nat) (G : Nat → Nat → Nat → Nat)
    (m S c : Nat) :
    convDisj tau F (fun s x => sum1toM m (fun r => G r s x)) S c =
    sum1toM m (fun r => convDisj tau F (G r) S c) := by
  induction m with
  | zero =>
      unfold convDisj
      exact sumOverCNat_eq_zero (fun _ => sumDisjointOp_zero_right Nat.mul Nat.mul_zero _ tau S) c
  | succ m' ih =>
      simp only [sum1toM]
      rw [convDisj_add_right tau F (fun s x => sum1toM m' (fun r => G r s x)) (G (m' + 1)) S c, ih]

theorem sumOverCNat_rev : ∀ (n : Nat) (f : Nat → Nat),
    sumOverCNat (fun x => f (n - x)) n = sumOverCNat f n
  | 0, _ => rfl
  | n + 1, f => by
      have ih := sumOverCNat_rev n (fun k => f (k + 1))
      have hL : sumOverCNat (fun x => f (n + 1 - x)) (n + 1) =
          f 0 + sumOverCNat (fun x => f (n - x + 1)) n := by
        simp only [sumOverCNat, Nat.sub_self]
        congr 1
        apply sumOverCNat_congr_le n; intro x hx
        rw [show n + 1 - x = n - x + 1 by omega]
      have hR : sumOverCNat f (n + 1) = f 0 + sumOverCNat (fun k => f (k + 1)) n := by
        clear ih hL
        induction n with
        | zero => simp [sumOverCNat]; omega
        | succ n' ih2 =>
            rw [sumOverCNat, ih2]
            have hs : sumOverCNat (fun k => f (k + 1)) (n' + 1) =
                f (n' + 1 + 1) + sumOverCNat (fun k => f (k + 1)) n' := rfl
            rw [hs]; omega
      rw [hL, hR, ih]

theorem sumOverCNat_swap_triangle : ∀ (n : Nat) (H : Nat → Nat → Nat),
    sumOverCNat (fun x => sumOverCNat (fun y => H x y) (n - x)) n =
    sumOverCNat (fun y => sumOverCNat (fun x => H x y) (n - y)) n
  | 0, _ => rfl
  | n + 1, H => by
      have ih := sumOverCNat_swap_triangle n H
      have hL : sumOverCNat (fun x => sumOverCNat (fun y => H x y) (n + 1 - x)) (n + 1) =
          H (n + 1) 0 +
          sumOverCNat (fun x => H x (n + 1 - x) + sumOverCNat (fun y => H x y) (n - x)) n := by
        simp only [sumOverCNat, Nat.sub_self]
        congr 1
        apply sumOverCNat_congr_le n; intro x hx
        rw [show n + 1 - x = (n - x) + 1 by omega, sumOverCNat, show n - x + 1 = n + 1 - x by omega]
      have hR : sumOverCNat (fun y => sumOverCNat (fun x => H x y) (n + 1 - y)) (n + 1) =
          H 0 (n + 1) +
          sumOverCNat (fun y => H (n + 1 - y) y + sumOverCNat (fun x => H x y) (n - y)) n := by
        simp only [sumOverCNat, Nat.sub_self]
        congr 1
        apply sumOverCNat_congr_le n; intro y hy
        rw [show n + 1 - y = (n - y) + 1 by omega, sumOverCNat, show n - y + 1 = n + 1 - y by omega]
      have hdiag : H (n + 1) 0 + sumOverCNat (fun x => H x (n + 1 - x)) n =
          H 0 (n + 1) + sumOverCNat (fun y => H (n + 1 - y) y) n := by
        have hr := sumOverCNat_rev (n + 1) (fun y => H (n + 1 - y) y)
        have hl : sumOverCNat (fun x => H (n + 1 - (n + 1 - x)) (n + 1 - x)) (n + 1) =
            sumOverCNat (fun x => H x (n + 1 - x)) (n + 1) := by
          apply sumOverCNat_congr_le (n + 1); intro x hx
          rw [show n + 1 - (n + 1 - x) = x by omega]
        rw [hl] at hr
        simp only [sumOverCNat, Nat.sub_self] at hr
        omega
      rw [hL, hR, sumOverCNat_add, sumOverCNat_add, ih]
      omega

theorem convDisj_scalar_assoc (tau : Nat) (A B : Nat → Nat) (F G : Nat → Nat → Nat) (S c : Nat) :
    convDisj tau (fun sL cL => sumOverCNat (fun a => A a * F sL (cL - a)) cL)
                 (fun sR cR => sumOverCNat (fun b => B b * G sR (cR - b)) cR) S c =
    sumOverCNat (fun ct => sumOverCNat (fun a => A a * B (ct - a)) ct * convDisj tau F G S (c - ct)) c := by
  unfold convDisj
  have h1 : sumOverCNat (fun cL => sumDisjointOp Nat.mul
      (fun sL => sumOverCNat (fun a => A a * F sL (cL - a)) cL)
      (fun sR => sumOverCNat (fun b => B b * G sR (c - cL - b)) (c - cL)) tau S) c =
      sumOverCNat (fun cL => sumOverCNat (fun a =>
        A a * sumOverCNat (fun b =>
          B b * sumDisjointOp Nat.mul (fun sL => F sL (cL - a)) (fun sR => G sR (c - cL - b)) tau S) (c - cL)) cL) c := by
    apply sumOverCNat_congr_le c; intro cL _
    rw [sumDisjointOp_sumOverCNat_left]
    apply sumOverCNat_congr_le cL; intro a _
    rw [sumDisjointOp_sumOverCNat_right, sumOverCNat_mul_left]
    apply sumOverCNat_congr_le (c - cL); intro b _
    rw [sumDisjointOp_mul_left (A a), sumDisjointOp_mul_right (B b)]
  have h2 := sumOverCNat_assoc c (fun a x d =>
    A a * sumOverCNat (fun b => B b * sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (d - b)) tau S) d)
  have h3 : sumOverCNat (fun a => sumOverCNat (fun x =>
      A a * sumOverCNat (fun b => B b * sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (c - a - x - b)) tau S) (c - a - x)) (c - a)) c =
      sumOverCNat (fun a => A a * sumOverCNat (fun b => B b *
        sumOverCNat (fun x => sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (c - a - b - x)) tau S) (c - a - b)) (c - a)) c := by
    apply sumOverCNat_congr_le c; intro a ha
    rw [← sumOverCNat_mul_left]
    congr 1
    rw [sumOverCNat_swap_triangle (c - a) (fun x b =>
      B b * sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (c - a - x - b)) tau S)]
    apply sumOverCNat_congr_le (c - a); intro b hb
    rw [← sumOverCNat_mul_left]
    congr 1
    apply sumOverCNat_congr_le (c - a - b); intro x hx
    rw [show c - a - x - b = c - a - b - x by omega]
  have hR : sumOverCNat (fun ct => sumOverCNat (fun a => A a * B (ct - a)) ct *
      sumOverCNat (fun x => sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (c - ct - x)) tau S) (c - ct)) c =
      sumOverCNat (fun a => A a * sumOverCNat (fun b => B b *
        sumOverCNat (fun x => sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (c - a - b - x)) tau S) (c - a - b)) (c - a)) c := by
    have hr1 : sumOverCNat (fun ct => sumOverCNat (fun a => A a * B (ct - a)) ct *
        sumOverCNat (fun x => sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (c - ct - x)) tau S) (c - ct)) c =
        sumOverCNat (fun ct => sumOverCNat (fun a => (A a * B (ct - a)) *
          sumOverCNat (fun x => sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (c - ct - x)) tau S) (c - ct)) ct) c := by
      apply sumOverCNat_congr_le c; intro ct _
      rw [sumOverCNat_mul_right]
    rw [hr1]
    rw [sumOverCNat_assoc c (fun a b d => (A a * B b) *
      sumOverCNat (fun x => sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (d - x)) tau S) d)]
    apply sumOverCNat_congr_le c; intro a ha
    have hassoc : sumOverCNat (fun b => A a * B b * sumOverCNat (fun x =>
        sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (c - a - b - x)) tau S) (c - a - b)) (c - a) =
        sumOverCNat (fun b => A a * (B b * sumOverCNat (fun x =>
        sumDisjointOp Nat.mul (fun sL => F sL x) (fun sR => G sR (c - a - b - x)) tau S) (c - a - b))) (c - a) := by
      apply sumOverCNat_congr_le (c - a); intro b _; exact Nat.mul_assoc _ _ _
    rw [hassoc, ← sumOverCNat_mul_left]
  exact (h1.trans h2).trans (h3.trans hR.symm)

theorem sum1toM_diag_eq (G : Nat → Nat → Nat) : ∀ M : Nat,
    (∀ r1 r2, 1 ≤ r1 → 1 ≤ r2 → M < r1 + r2 → G r1 r2 = 0) →
    sum1toM M (fun r1 => sum1toM M (fun r2 => G r1 r2)) =
    sum1toM M (fun r => sum1toM (r - 1) (fun r1 => G r1 (r - r1)))
  | 0, _ => rfl
  | M + 1, h => by
      have ih := sum1toM_diag_eq (fun r1 r2 => if r1 + r2 = M + 1 then 0 else G r1 r2) M (fun r1 r2 hr1 hr2 hgt => by
        split
        · rfl
        · exact h r1 r2 hr1 hr2 (by omega))
      have hTop : sum1toM (M + 1) (fun r2 => G (M + 1) r2) = 0 :=
        sum1toM_eq_zero (M + 1) (fun r2 hr2 _ => h (M + 1) r2 (by omega) hr2 (by omega))
      have hSplit : sum1toM M (fun r1 => sum1toM (M + 1) (fun r2 => G r1 r2)) =
          sum1toM M (fun r1 => sum1toM M (fun r2 => G r1 r2)) := by
        apply sum1toM_congr M; intro r1 hr1 _
        simp only [sum1toM, h r1 (M + 1) hr1 (by omega) (by omega), Nat.add_zero]
      have hDecomp : sum1toM M (fun r1 => sum1toM M (fun r2 => G r1 r2)) =
          sum1toM M (fun r1 => sum1toM M (fun r2 => if r1 + r2 = M + 1 then 0 else G r1 r2)) +
          sum1toM M (fun r1 => sum1toM M (fun r2 => if r1 + r2 = M + 1 then G r1 r2 else 0)) := by
        rw [← sum1toM_add]
        apply sum1toM_congr M; intro r1 _ _
        rw [← sum1toM_add]
        apply sum1toM_congr M; intro r2 _ _
        split <;> omega
      have hDiag : sum1toM M (fun r1 => sum1toM M (fun r2 => if r1 + r2 = M + 1 then G r1 r2 else 0)) =
          sum1toM M (fun r1 => G r1 (M + 1 - r1)) := by
        apply sum1toM_congr M; intro r1 hr1 hr1M
        have hgen : ∀ k, sum1toM k (fun r2 => if r1 + r2 = M + 1 then G r1 r2 else 0) =
            if M + 1 - r1 ≤ k then G r1 (M + 1 - r1) else 0 := by
          intro k; induction k with
          | zero =>
              have hn : ¬ (M + 1 - r1 ≤ 0) := by omega
              simp [sum1toM, hn]
          | succ k' ihk =>
              simp only [sum1toM, ihk]
              by_cases heq : k' + 1 = M + 1 - r1
              · have h1 : r1 + (k' + 1) = M + 1 := by omega
                have h2 : ¬ (M + 1 - r1 ≤ k') := by omega
                have h3 : M + 1 - r1 ≤ k' + 1 := by omega
                rw [← heq] at h2 h3 ⊢
                simp [h1, h2]
              · have h1 : r1 + (k' + 1) ≠ M + 1 := by omega
                simp only [h1, ↓reduceIte, Nat.add_zero]
                by_cases hle : M + 1 - r1 ≤ k'
                · have hle1 : M + 1 - r1 ≤ k' + 1 := by omega
                  simp [hle, hle1]
                · have hle1 : ¬ (M + 1 - r1 ≤ k' + 1) := by omega
                  simp [hle, hle1]
        have hM : M + 1 - r1 ≤ M := by omega
        simpa [hM] using hgen M
      have hRest : sum1toM M (fun r => sum1toM (r - 1) (fun r1 =>
          if r1 + (r - r1) = M + 1 then 0 else G r1 (r - r1))) =
          sum1toM M (fun r => sum1toM (r - 1) (fun r1 => G r1 (r - r1))) := by
        apply sum1toM_congr M; intro r hr1 hrM
        apply sum1toM_congr (r - 1); intro r1 hr1' hr1r
        have hne : r1 + (r - r1) ≠ M + 1 := by omega
        simp [hne]
      have hM1 : sum1toM (M + 1) (fun r1 => sum1toM (M + 1) (fun r2 => G r1 r2)) =
          sum1toM M (fun r1 => sum1toM (M + 1) (fun r2 => G r1 r2)) + sum1toM (M + 1) (fun r2 => G (M + 1) r2) := rfl
      have hM2 : sum1toM (M + 1) (fun r => sum1toM (r - 1) (fun r1 => G r1 (r - r1))) =
          (sum1toM M (fun r => sum1toM (r - 1) (fun r1 => G r1 (r - r1)))) + sum1toM M (fun r1 => G r1 (M + 1 - r1)) := rfl
      rw [hM1, hM2, hTop, Nat.add_zero, hSplit, hDecomp, ih, hRest, hDiag]

theorem sumOverM_eq_sum1toM (dL dR : Nat → Nat → Nat) (m c : Nat) : ∀ k : Nat,
    sumOverM dL dR m c k =
    sum1toM k (fun rL => sumOverCNat (fun ctL => dL rL ctL * dR (m - rL) (c - ctL)) c)
  | 0 => rfl
  | k + 1 => by
      simp only [sumOverM, sum1toM, sumOverC_eq_sumOverCNat, sumOverM_eq_sum1toM dL dR m c k]
      omega

theorem repTreeDP_graftTree (tau : Nat) (htau : 1 ≤ tau) (sub : RepBinTree) :
    ∀ (top : BinTree) (S c : Nat), 1 ≤ S → S < 2 ^ tau →
      repTreeDP tau (graftTree top sub) S c =
      sum1toM tau (fun r => sumOverCNat (fun ct => treeDP top r ct * seqDP tau sub r S (c - ct)) c)
  | .leaf, S, c, _, _ => by
      simp only [graftTree]
      have hterm : ∀ r, 1 ≤ r → r ≤ tau →
          sumOverCNat (fun ct => treeDP .leaf r ct * seqDP tau sub r S (c - ct)) c =
          if r = 1 then repTreeDP tau sub S c else 0 := by
        intro r _ _
        by_cases hr : r = 1
        · subst hr
          have hc0 : sumOverCNat (fun ct => treeDP .leaf 1 ct * seqDP tau sub 1 S (c - ct)) c =
              seqDP tau sub 1 S c := by
            have hd0 : ∀ k, sumOverCNat (fun ct => treeDP .leaf 1 ct * seqDP tau sub 1 S (k - ct)) k =
                seqDP tau sub 1 S k := by
              intro k
              have haux : ∀ (m : Nat) (g : Nat → Nat),
                  sumOverCNat (fun ct => treeDP .leaf 1 ct * g (k - ct)) m = g k := by
                intro m; induction m with
                | zero => intro g; simp [sumOverCNat, treeDP]
                | succ m' ihm =>
                    intro g
                    rw [sumOverCNat, show treeDP .leaf 1 (m' + 1) = 0 by simp [treeDP], Nat.zero_mul, Nat.zero_add]
                    exact ihm g
              exact haux k (seqDP tau sub 1 S)
            exact hd0 c
          rw [hc0]; simp [seqDP]
        · simp only [hr, ↓reduceIte]
          apply sumOverCNat_eq_zero; intro ct
          have : treeDP .leaf r ct = 0 := by
            have hrb : (r == 1) = false := Bool.eq_false_iff.mpr (fun e => hr (Nat.beq_eq.mp e))
            simp [treeDP, hrb]
          rw [this, Nat.zero_mul]
      rw [sum1toM_congr tau hterm]
      clear hterm
      have hsing : ∀ t, 1 ≤ t → sum1toM t (fun r => if r = 1 then repTreeDP tau sub S c else 0) =
          repTreeDP tau sub S c := by
        intro t ht; induction t with
        | zero => exact absurd ht (Nat.not_lt_zero _)
        | succ t' ih =>
            simp only [sum1toM]
            by_cases ht0 : t' = 0
            · subst ht0; simp [sum1toM]
            · have hne : t' + 1 ≠ 1 := by omega
              simp only [hne, ↓reduceIte, Nat.add_zero]
              exact ih (by omega)
      exact (hsing tau htau).symm
  | .node l r, S, c, hS1, hSlt => by
      have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
      simp only [graftTree, repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte]
      have hSingle : (match c with
          | 0 => 0
          | c' + 1 => repTreeDP tau (graftTree l sub) S c' + repTreeDP tau (graftTree r sub) S c') =
          sum1toM tau (fun rr => sumOverCNat (fun ct =>
            (singleTreeStep l rr ct + singleTreeStep r rr ct) * seqDP tau sub rr S (c - ct)) c) := by
        cases c with
        | zero =>
            symm; apply sum1toM_eq_zero tau; intro rr _ _
            simp [sumOverCNat, singleTreeStep]
        | succ c' =>
            dsimp only
            rw [repTreeDP_graftTree tau htau sub l S c' hS1 hSlt,
                repTreeDP_graftTree tau htau sub r S c' hS1 hSlt,
                ← sum1toM_add]
            apply sum1toM_congr tau; intro rr _ _
            rw [← sumOverCNat_add]
            have hshift : ∀ k (f : Nat → Nat), f 0 = 0 →
                sumOverCNat f (k + 1) = sumOverCNat (fun x => f (x + 1)) k := by
              intro k f hf0
              induction k with
              | zero => simp [sumOverCNat, hf0]
              | succ k' ihk => simp only [sumOverCNat] at ihk ⊢; rw [ihk]
            have hzero : (singleTreeStep l rr 0 + singleTreeStep r rr 0) * seqDP tau sub rr S (c' + 1 - 0) = 0 := by
              simp [singleTreeStep]
            rw [hshift c' (fun ct => (singleTreeStep l rr ct + singleTreeStep r rr ct) *
                seqDP tau sub rr S (c' + 1 - ct)) hzero]
            apply sumOverCNat_congr_le c'; intro ct _
            simp only [singleTreeStep, show c' + 1 - (ct + 1) = c' - ct by omega, Nat.add_mul]
      have hBoth : sumOverCNat (fun cL => sumDisjointOp Nat.mul
          (fun sL => repTreeDP tau (graftTree l sub) sL cL)
          (fun sR => repTreeDP tau (graftTree r sub) sR (c - cL)) tau S) c =
          sum1toM tau (fun rr => sumOverCNat (fun ct =>
            sumOverM (treeDP l) (treeDP r) rr ct (rr - 1) * seqDP tau sub rr S (c - ct)) c) := by
        have hcL : convDisj tau (fun sL cL => repTreeDP tau (graftTree l sub) sL cL)
            (fun sR cR => repTreeDP tau (graftTree r sub) sR cR) S c =
            convDisj tau
              (fun sL cL => sum1toM tau (fun rL => sumOverCNat (fun ctL => treeDP l rL ctL * seqDP tau sub rL sL (cL - ctL)) cL))
              (fun sR cR => sum1toM tau (fun rR => sumOverCNat (fun ctR => treeDP r rR ctR * seqDP tau sub rR sR (cR - ctR)) cR)) S c := by
          apply convDisj_congr S c
          · intro s c' hs _; by_cases hs0 : s = 0
            · subst hs0; rw [repTreeDP_zero]; symm; apply sum1toM_eq_zero; intro rL _ _
              apply sumOverCNat_eq_zero; intro ctL; rw [seqDP_zero, Nat.mul_zero]
            · exact repTreeDP_graftTree tau htau sub l s c' (by omega) hs
          · intro s c' hs _; by_cases hs0 : s = 0
            · subst hs0; rw [repTreeDP_zero]; symm; apply sum1toM_eq_zero; intro rR _ _
              apply sumOverCNat_eq_zero; intro ctR; rw [seqDP_zero, Nat.mul_zero]
            · exact repTreeDP_graftTree tau htau sub r s c' (by omega) hs
        change convDisj tau (fun sL cL => repTreeDP tau (graftTree l sub) sL cL)
            (fun sR cR => repTreeDP tau (graftTree r sub) sR cR) S c = _
        rw [hcL, convDisj_sum1toM_left]
        have hstep1 : sum1toM tau (fun rL => convDisj tau
            (fun sL cL => sumOverCNat (fun ctL => treeDP l rL ctL * seqDP tau sub rL sL (cL - ctL)) cL)
            (fun sR cR => sum1toM tau (fun rR => sumOverCNat (fun ctR => treeDP r rR ctR * seqDP tau sub rR sR (cR - ctR)) cR)) S c) =
            sum1toM tau (fun rL => sum1toM tau (fun rR =>
              sumOverCNat (fun ct => sumOverCNat (fun ctL => treeDP l rL ctL * treeDP r rR (ct - ctL)) ct *
                seqDP tau sub (rL + rR) S (c - ct)) c)) := by
          apply sum1toM_congr tau; intro rL hrL _
          rw [convDisj_sum1toM_right]
          apply sum1toM_congr tau; intro rR hrR _
          rw [convDisj_scalar_assoc]
          apply sumOverCNat_congr_le c; intro ct _
          rw [seqDP_add tau sub rL hrL rR hrR S (c - ct)]
        rw [hstep1]
        rw [sum1toM_diag_eq _ tau (fun rL rR _ _ hgt => by
          apply sumOverCNat_eq_zero; intro ct
          have hbp : bitPopK tau S ≤ tau := bitPopK_le tau S
          rw [seqDP_gt_bitPopK tau sub (rL + rR) S (c - ct) hSlt (by omega), Nat.mul_zero])]
        apply sum1toM_congr tau; intro rr _ _
        have hsimpl : (sum1toM (rr - 1) fun r1 => sumOverCNat (fun ct =>
            sumOverCNat (fun ctL => treeDP l r1 ctL * treeDP r (rr - r1) (ct - ctL)) ct *
              seqDP tau sub (r1 + (rr - r1)) S (c - ct)) c) =
            sum1toM (rr - 1) fun r1 => sumOverCNat (fun ct =>
            sumOverCNat (fun ctL => treeDP l r1 ctL * treeDP r (rr - r1) (ct - ctL)) ct *
              seqDP tau sub rr S (c - ct)) c := by
          apply sum1toM_congr (rr - 1); intro r1 _ hr1r
          apply sumOverCNat_congr_le c; intro ct _
          rw [show r1 + (rr - r1) = rr by omega]
        rw [hsimpl, sum1toM_sumOverCNat]
        apply sumOverCNat_congr_le c; intro ct _
        have hfac : ∀ (k : Nat) (A : Nat → Nat) (v : Nat),
            sum1toM k (fun i => A i * v) = sum1toM k A * v := by
          intro k A v; induction k with
          | zero => simp [sum1toM]
          | succ k' ihk => simp only [sum1toM, ihk, Nat.add_mul]
        rw [hfac, ← sumOverM_eq_sum1toM]
      rw [hSingle, hBoth, ← sum1toM_add]
      apply sum1toM_congr tau; intro rr _ _
      rw [← sumOverCNat_add]
      apply sumOverCNat_congr_le c; intro ct _
      rw [← Nat.add_mul]
      congr 1
      cases ct with
      | zero => simp [treeDP, singleTreeStep]
      | succ ct' => simp [treeDP, singleTreeStep]

def seqStepTrie (tau : Nat) (tPrev tSub : Trie) : Trie :=
  trieOfFn tau (fun S => sumSplits Nat.mul tau tPrev tSub S)

def SeqExact (tau r ccap : Nat) (tbl : Trie) (sub : RepBinTree) : Prop :=
  TrieWF tau tbl ∧ trieGet tau tbl 0 = 0 ∧
  (∀ S c, 1 ≤ S → S < 2 ^ tau → c ≤ ccap → seqDP tau sub r S c = kLimb (trieGet tau tbl S) c)

theorem seqExact_one {tau ccap : Nat} {tbl : Trie} {sub : RepBinTree}
    (h : KronExact tau ccap tbl sub) : SeqExact tau 1 ccap tbl sub := h

theorem seqExact_succ {tau r ccap M ba bb : Nat} {tPrev tSub : Trie} {sub : RepBinTree}
    (hr : 1 ≤ r)
    (hPrev : SeqExact tau r ccap tPrev sub) (hSub : KronExact tau ccap tSub sub)
    (hbP : TrieLimbBounded tau M ba tPrev) (hbS : TrieLimbBounded tau M bb tSub)
    (hCap : (2 ^ tau) * (M * (ba * bb)) < kBase) :
    SeqExact tau (r + 1) ccap (seqStepTrie tau tPrev tSub) sub := by
  refine ⟨trieWF_trieOfFn tau _, ?_, fun S c hS1 hSlt hc => ?_⟩
  · rw [seqStepTrie, trieGet_trieOfFn tau _ 0 (Nat.two_pow_pos tau)]
    rw [sumSplits_eq_sumDisjointOp Nat.mul Nat.zero_mul Nat.mul_zero tau tPrev tSub hPrev.1 hSub.1 0]
    exact sumDisjointOp_eq_zero_of _ _ _ tau 0 (fun a _ _ _ _ hor => by
      have ⟨ha0, _⟩ := nat_lor_eq_zero hor
      subst ha0; simp only [Nat.mul_eq, hPrev.2.1, Nat.zero_mul])
  · rw [seqStepTrie, trieGet_trieOfFn tau _ S hSlt]
    have hMul := sumDisjointOp_mul_kLimb_conv M ba bb (trieGet tau tPrev) (trieGet tau tSub)
      (fun x => (hbP x).1) (fun x => (hbP x).2) (fun y => (hbS y).2) tau S hCap
    rw [sumSplits_eq_sumDisjointOp Nat.mul Nat.zero_mul Nat.mul_zero tau tPrev tSub hPrev.1 hSub.1 S, hMul.2 c]
    have hR : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rcases hR with ⟨k, rfl⟩
    simp only [seqDP, convDisj]
    apply sumOverCNat_congr_le c; intro cL hcL
    apply sumDisjointOp_congr Nat.mul tau S
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0; rw [seqDP_zero, hPrev.2.1, trieGet_kLimb_zero]
      · exact hPrev.2.2 x cL (by omega) hx (by omega)
    · intro y hy
      by_cases hy0 : y = 0
      · subst hy0; rw [repTreeDP_zero, hSub.2.1, trieGet_kLimb_zero]
      · exact hSub.2.2 y (c - cL) (by omega) hy (by omega)

def sumRange (r0 : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => f r0 + sumRange (r0 + 1) m f

theorem sumRange_add_right (r0 : Nat) : ∀ (m : Nat) (f : Nat → Nat),
    sumRange r0 (m + 1) f = sumRange r0 m f + f (r0 + m)
  | 0, f => by simp [sumRange]
  | m + 1, f => by
      have ih := sumRange_add_right (r0 + 1) m f
      have hL : sumRange r0 (m + 2) f = f r0 + sumRange (r0 + 1) (m + 1) f := rfl
      have hR : sumRange r0 (m + 1) f = f r0 + sumRange (r0 + 1) m f := rfl
      rw [hL, hR, ih, show r0 + 1 + m = r0 + (m + 1) by omega]; omega

theorem sumRange_eq_sum1toM : ∀ (m : Nat) (f : Nat → Nat), sumRange 1 m f = sum1toM m f
  | 0, _ => rfl
  | m + 1, f => by
      rw [sumRange_add_right 1 m f, sum1toM, sumRange_eq_sum1toM m f, show 1 + m = m + 1 by omega]

def SeqAtMask (tau r0 ccap S : Nat) (sub : RepBinTree) : List Nat → Prop
  | [] => True
  | sp :: sps => (∀ c ≤ ccap, seqDP tau sub r0 S c = kLimb sp c) ∧ SeqAtMask tau (r0 + 1) ccap S sub sps

theorem seqAtMask_of_list {tau ccap S : Nat} {sub : RepBinTree} (hS1 : 1 ≤ S) (hSlt : S < 2 ^ tau) :
    ∀ (r0 : Nat) (ts : List Trie),
      (∀ (i : Nat) (hi : i < ts.length), SeqExact tau (r0 + i) ccap (ts[i]) sub) →
      SeqAtMask tau r0 ccap S sub (ts.map (fun t => trieGet tau t S))
  | _, [], _ => by simp [SeqAtMask]
  | r0, t :: ts, hts => by
      simp only [List.map_cons, SeqAtMask]
      refine ⟨fun c hc => (hts 0 (by simp)).2.2 S c hS1 hSlt hc, ?_⟩
      apply seqAtMask_of_list hS1 hSlt (r0 + 1) ts
      intro i hi
      have h := hts (i + 1) (by simp at hi ⊢; omega)
      simpa only [List.getElem_cons_succ, show r0 + (i + 1) = r0 + 1 + i by omega] using h

def graftDotList : PolyTbl → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | row :: rows, sp :: sps => packPoly row * sp + graftDotList rows sps

theorem graftDotList_kLimb_and_dom {tau ccap S bb : Nat} {top : BinTree} {sub : RepBinTree}
    (hbb : 0 < bb) :
    ∀ (m r0 : Nat) (rows : PolyTbl) (sps : List Nat),
      1 ≤ r0 → sps.length = m → m ≤ rows.length →
      checkBoundedRows rows = true →
      (∀ (i : Nat) (hi : i < sps.length), ∀ c, kLimb (sps[i]) c < bb) →
      (∀ r c, r0 ≤ r → r < r0 + m → c ≤ ccap → treeDP top r c ≤ coeff (tblRowAt rows (r - r0)) c) →
      SeqAtMask tau r0 ccap S sub sps →
      m * (117 * (limbBound * bb)) < kBase →
      (∀ j, kLimb (graftDotList rows sps) j ≤ m * (117 * (limbBound * bb))) ∧
      (∀ c ≤ ccap, sumRange r0 m (fun r => sumOverCNat (fun ct => treeDP top r ct * seqDP tau sub r S (c - ct)) c) ≤
        kLimb (graftDotList rows sps) c)
  | 0, _, rows, [], _, _, _, _, _, _, _, _ =>
      ⟨fun j => by
         have hz : graftDotList rows [] = 0 := by cases rows <;> rfl
         rw [hz, trieGet_kLimb_zero]; exact Nat.zero_le _,
       fun _ _ => by simp [sumRange]⟩
  | 0, _, _, _ :: _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ + 1, _, _, [], _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ + 1, _, [], _ :: _, _, _, hm, _, _, _, _, _ => by simp at hm
  | m' + 1, r0, row :: rows, sp :: sps, hr0, hlen, hm, hBR, hSB, hDom, hSeq, hCap => by
      simp only [checkBoundedRows, Bool.and_eq_true, Nat.ble_eq] at hBR
      rcases hBR with ⟨⟨hLenR, hBPoly⟩, hBR'⟩
      rcases kLimb_packPoly row hBPoly with ⟨hEqR, hLtR, hPowR⟩
      have hPow117 : packPoly row < kBase ^ 117 :=
        Nat.lt_of_lt_of_le hPowR (Nat.pow_le_pow_right kBase_pos hLenR)
      have hCap1 : 117 * (limbBound * bb) ≤ kBase := by
        have h1 : 1 * (117 * (limbBound * bb)) ≤ (m' + 1) * (117 * (limbBound * bb)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hMul := kLimb_mul_conv 117 (packPoly row) sp limbBound bb hPow117 hLtR
        (hSB 0 (by simp)) hCap1
      have hCap' : m' * (117 * (limbBound * bb)) < kBase := by
        have h1 : m' * (117 * (limbBound * bb)) ≤ (m' + 1) * (117 * (limbBound * bb)) :=
          Nat.mul_le_mul_right _ (Nat.le_succ m')
        omega
      have ih := graftDotList_kLimb_and_dom hbb m' (r0 + 1) rows sps (by omega)
        (by simp at hlen; omega) (by simp at hm; omega) hBR'
        (fun i hi => hSB (i + 1) (by simp at hi ⊢; omega))
        (fun r c hr1 hr2 hc => by
          have h := hDom r c (by omega) (by omega) hc
          have hidx : r - r0 = (r - (r0 + 1)) + 1 := by omega
          rw [hidx] at h; exact h)
        hSeq.2 hCap'
      have hAddLt : ∀ j, kLimb (packPoly row * sp) j + kLimb (graftDotList rows sps) j < kBase := by
        intro j; have h1 := hMul.2 j; have h2 := ih.1 j
        have heq : (m' + 1) * (117 * (limbBound * bb)) =
            117 * (limbBound * bb) + m' * (117 * (limbBound * bb)) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega
      refine ⟨fun j => ?_, fun c hc => ?_⟩
      · simp only [graftDotList]
        rw [kLimb_add j _ _ hAddLt]
        have h1 := hMul.2 j; have h2 := ih.1 j
        rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [graftDotList, sumRange]
        rw [kLimb_add c _ _ hAddLt, hMul.1 c, ← sumOverC_diag_eq_forward, sumOverC_eq_sumOverCNat]
        apply Nat.add_le_add _ (ih.2 c hc)
        apply sumOverCNat_mono c; intro ct hct
        have h1 := hDom r0 ct (Nat.le_refl r0) (by omega) (by omega)
        simp only [Nat.sub_self, tblRowAt] at h1
        have h2 := hSeq.1 (c - ct) (by omega)
        rw [hEqR ct, h2]
        exact Nat.mul_le_mul h1 (Nat.le_refl _)

theorem graftDot_refute {K tOpen bb : Nat} (hbb : 0 < bb)
    (hK : K ≤ 30) (ht : tOpen ≤ cmaxOf 8)
    (hcanon : canonicalRepHeap 8 K = graftTree (perfectTree K) (repPerfect 8 3 0))
    (ts : List Trie) (hlen : ts.length = 8)
    (hSeq : ∀ (i : Nat) (hi : i < 8), SeqExact 8 (i + 1) tOpen (ts[i]'(by omega)) (repPerfect 8 3 0))
    (hSB : ∀ (i : Nat) (hi : i < 8), ∀ c, kLimb (trieGet 8 (ts[i]'(by omega)) 255) c < bb)
    (hCap : 8 * (117 * (limbBound * bb)) < kBase)
    (href : packedPrefixSum (graftDotList (getTblAt certPAll K) (ts.map (fun t => trieGet 8 t 255))) tOpen * 2 ^ 25 <
            2 ^ (8 * K + wGrind 8 K)) :
    ¬ interleavedAdmissible 8 K tOpen := by
  intro hadm
  let tbl := getTblAt certPAll K
  have hB := certP_bounded K hK
  simp only [checkBoundedTbl, Bool.and_eq_true, Nat.beq_eq] at hB
  have hDomP := certP_sound K hK
  have hS1 : 1 ≤ 255 := by decide
  have hSlt : 255 < 2 ^ 8 := by decide
  have hcmax : ∀ r, 1 ≤ r → r ≤ 8 → cmaxOf 8 ≤ cmaxOf r := by
    intro r hr1 hr8; unfold cmaxOf; exact Nat.div_le_div_right (by omega)
  let sps := ts.map (fun t => trieGet 8 t 255)
  have hSeqMask := seqAtMask_of_list hS1 hSlt 1 ts (fun i hi => by
    simpa [Nat.add_comm 1 i] using hSeq i (by omega))
  have hDot := graftDotList_kLimb_and_dom (tau := 8) (ccap := tOpen) (S := 255)
    (top := perfectTree K) (sub := repPerfect 8 3 0) hbb 8 1 tbl sps (Nat.le_refl 1)
    (by simp [sps, hlen]) (by rw [hB.1]; decide) hB.2
    (fun i hi c => by
      simp only [sps, List.getElem_map]
      exact hSB i (by simp [sps, hlen] at hi; exact hi) c)
    (fun r c hr1 hr2 hc => by
      have hr8 : r ≤ 8 := by omega
      have h1 := hDomP r c hr1 (by omega) (Nat.le_trans hc (Nat.le_trans ht (hcmax r hr1 hr8)))
      simpa only [show 1 + r - 1 = r by omega] using h1)
    hSeqMask hCap
  have hcnt : interleavedCumCount 8 K tOpen ≤ packedPrefixSum (graftDotList tbl sps) tOpen := by
    unfold interleavedCumCount
    rw [hcanon, packedPrefixSum_eq_sumOverCNat]
    apply sumOverCNat_mono tOpen; intro c hc
    have h8 : (1 <<< 8) - 1 = 255 := by decide
    rw [h8, repTreeDP_graftTree 8 (by decide) (repPerfect 8 3 0) (perfectTree K) 255 c hS1 hSlt,
        ← sumRange_eq_sum1toM 8]
    exact hDot.2 c hc
  dsimp only [tbl, sps] at hcnt
  have hmul := Nat.mul_le_mul_right (2 ^ 25) hcnt
  have hadm_cnt := hadm.2.2.2.2
  omega

end InkPoolProofs.SteinerInterleaved


