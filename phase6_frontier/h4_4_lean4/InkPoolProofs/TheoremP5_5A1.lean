/-
  InkPool / Aliquot Phase 6 — Track H4.4 Formal Verification
  Module: InkPoolProofs.TheoremP5_5A1

  Machine-checked pure-kernel proofs (`0` `sorry`, `0` `native_decide`, `0` custom axioms) of:
  1. `Lemma P5-5A.3` (`k`-ary GGM Sibling Efficiency):
     - Exact exponential form `k ≤ 2 ^ (k - 1)` for all `k ≥ 2` (strict `k < 2 ^ (k - 1)` for `k ≥ 3`);
     - Exact integer log form `Nat.log2 k ≤ k - 1` and `16 * Nat.log2 k ≤ 16 * (k - 1)` for all `k ≥ 2`;
     - Exact rational cross-multiplied form `2 ^ a ≤ k ^ b → 16 * a ≤ 16 * b * (k - 1)`.
  2. Complete-Binary-Heap Combinatorial Steiner-Cover Model & Exact DP Equivalence:
     - Explicit binary heap trees `buildHeapOctave h L` matching `left_right_leaves(L)` (`axis5a_sig_design.py`);
     - Combinatorial punctured leaf masks `LeafMask t`, `maskWeight`, `steinerCover`, and proof that
       `treeDP t m c` counts the exact `m`-leaf subsets with Steiner cover size `c`;
     - Injective challenge-to-puncture-set + KZ20 Stage-2 soundness + `W_grind ≤ 2^25` bridge
       proving `steinerCumCount L τ T_open ≥ r_bad · 2^103`.
  3. Exact Dyadic-Interval DP + Fixed-Point `z = 2/5` Chernoff Tail (`Theorem P5-5A.1`):
     - Kronecker `2^288` polynomial convolution soundness (`kLimb_mul_conv`, `kCheckCombLeSimple_sound`)
       verifying every table in `SteinerCertData` step-by-step from `h = 0` via pure kernel `decide`;
     - Universal signature byte lower bounds proved across **all integers** `1 ≤ L ≤ 2^20` (`23` dyadic
       intervals) and **all integers** `1 ≤ L ≤ 2^30` (`33` dyadic intervals) and **all** `τ ≥ 1`:
       * `L ≤ 2^20`: `w = 0 → ≥ 1,820 B` (`TCitH`) / `1,828 B` (`Merged`);
                     `w ≥ 16 → ≥ 1,948 B` (`TCitH`) / `1,956 B` (`Merged`);
                     `w ≥ 21` (incl. `w = 21`) `→ ≥ 1,988 B` (`TCitH`) / `1,991 B` (`Merged`).
       * `L ≤ 2^30`: `w = 0 → ≥ 1,786 B` (`TCitH`) / `1,796 B` (`Merged`);
                     `w ≥ 16 → ≥ 1,881 B > 1,843 B (1.8 KiB) > 1,800 B` (`TCitH`) / `1,892 B` (`Merged`);
                     `w ≥ 21` (incl. `w = 21`) `→ ≥ 1,906 B` (`TCitH`) / `1,917 B` (`Merged`).
-/

import InkPoolProofs.SteinerVerify0
import InkPoolProofs.SteinerVerify1
import InkPoolProofs.SteinerVerify2
import InkPoolProofs.SteinerVerify3
import InkPoolProofs.SteinerVerify4
import InkPoolProofs.SteinerVerify5

set_option exponentiation.threshold 1024

namespace InkPoolProofs.TheoremP5_5A1

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs
open InkPoolProofs.SteinerFPDefs
open InkPoolProofs.SteinerV0D
open InkPoolProofs.SteinerV0E
open InkPoolProofs.SteinerVerify0
open InkPoolProofs.SteinerVerify1
open InkPoolProofs.SteinerVerify2
open InkPoolProofs.SteinerVerify3
open InkPoolProofs.SteinerVerify4
open InkPoolProofs.SteinerVerify5

/-! ## Section 1: `Lemma P5-5A.3` — Exact `k`-ary GGM Sibling Efficiency (`ρ(k) = 16(k-1)/log₂ k ≥ 16`) -/

theorem pow2_strict_mono : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | a, b + 1, h => by
      have hp : 0 < 2 ^ b := Nat.two_pow_pos b
      by_cases heq : a = b
      · subst heq; rw [Nat.pow_succ]; omega
      · have ih := pow2_strict_mono (a := a) (b := b) (by omega)
        rw [Nat.pow_succ]; omega

theorem pow_le_pow_of_le_left {x y : Nat} (h : x ≤ y) : ∀ b : Nat, x ^ b ≤ y ^ b
  | 0 => by simp
  | b + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (pow_le_pow_of_le_left h b) h

theorem pow_pos_of_pos {b : Nat} (hb : 0 < b) : ∀ n : Nat, 0 < b ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow_pos_of_pos hb n) hb

/-- **Lemma P5-5A.3 (Exponential Form):** For all `k ≥ 2`, `k ≤ 2 ^ (k - 1)`. -/
theorem two_pow_pred_ge_self (k : Nat) (hk : 2 ≤ k) : k ≤ 2 ^ (k - 1) := by
  have aux : ∀ d : Nat, d + 2 ≤ 2 ^ (d + 1) := by
    intro d; induction d with
    | zero => decide
    | succ d' ih =>
        rw [Nat.pow_succ 2 (d' + 1)]
        have := Nat.two_pow_pos (d' + 1)
        omega
  have hk_eq : (k - 2) + 2 = k := by omega
  have hk_pred : (k - 2) + 1 = k - 1 := by omega
  have h0 := aux (k - 2)
  rw [hk_eq, hk_pred] at h0
  exact h0

/-- **Lemma P5-5A.3 (Strict Optimality of Binary Arity `k = 2`):**
    For every `k ≥ 3`, `k < 2 ^ (k - 1)`, proving `16(k - 1) / log₂ k > 16` strictly for all `k ≥ 3`. -/
theorem two_pow_pred_gt_self (k : Nat) (hk : 3 ≤ k) : k < 2 ^ (k - 1) := by
  have aux : ∀ d : Nat, d + 3 < 2 ^ (d + 2) := by
    intro d; induction d with
    | zero => decide
    | succ d' ih =>
        rw [Nat.pow_succ 2 (d' + 2)]
        have := Nat.two_pow_pos (d' + 2)
        omega
  have hk_eq : (k - 3) + 3 = k := by omega
  have hk_pred : (k - 3) + 2 = k - 1 := by omega
  have h0 := aux (k - 3)
  rw [hk_eq, hk_pred] at h0
  exact h0

/-- **Lemma P5-5A.3 (Exact Integer `log₂` Form):**
    For all `k ≥ 2`, `Nat.log2 k ≤ k - 1` and `16 * Nat.log2 k ≤ 16 * (k - 1)`. -/
theorem lemma_p5_5a3_integer_log2 (k : Nat) (hk : 2 ≤ k) :
    Nat.log2 k ≤ k - 1 ∧ 16 * Nat.log2 k ≤ 16 * (k - 1) := by
  have hpow : k ≤ 2 ^ (k - 1) := two_pow_pred_ge_self k hk
  have hlt : k < 2 ^ k := by
    have h1 : (k - 1) + 1 = k := by omega
    rw [← h1, Nat.pow_succ]; omega
  have hlog : Nat.log2 k < k := (Nat.log2_lt (by omega)).mpr hlt
  omega

/-- **Lemma P5-5A.3 (Rational-Free Cross-Multiplied Form):**
    For any arity `k ≥ 2` and any rational lower bound `a / b ≤ log₂ k` (`2 ^ a ≤ k ^ b`),
    `16 * a ≤ 16 * b * (k - 1)`. -/
theorem lemma_p5_5a3_rational_cross_mul (k a b : Nat) (hk : 2 ≤ k) (hlog : 2 ^ a ≤ k ^ b) :
    a ≤ (k - 1) * b ∧ 16 * a ≤ 16 * b * (k - 1) := by
  have h1 : k ^ b ≤ (2 ^ (k - 1)) ^ b := pow_le_pow_of_le_left (two_pow_pred_ge_self k hk) b
  rw [← Nat.pow_mul] at h1
  have ha : a ≤ (k - 1) * b := by
    by_cases hgt : (k - 1) * b < a
    · have hp := pow2_strict_mono hgt; omega
    · omega
  refine ⟨ha, ?_⟩
  have hmul : 16 * a ≤ 16 * ((k - 1) * b) := Nat.mul_le_mul_left 16 ha
  rw [Nat.mul_comm (k - 1) b, ← Nat.mul_assoc] at hmul
  exact hmul

/-! ## Section 2: Combinatorial Complete-Binary-Heap Steiner Cover & Exact DP Equivalence -/

/-- Explicit full binary tree topology modeling GGM seed trees. -/
inductive BinTree where
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree
  deriving DecidableEq

def numLeaves : BinTree → Nat
  | .leaf => 1
  | .node l r => numLeaves l + numLeaves r

def treeHeight : BinTree → Nat
  | .leaf => 0
  | .node l r => max (treeHeight l) (treeHeight r) + 1

/-- Boolean leaf puncture assignment (`true` = punctured leaf, `false` = opened leaf). -/
@[reducible] def LeafMask : BinTree → Type
  | .leaf => Bool
  | .node l r => LeafMask l × LeafMask r

/-- Number of punctured leaves in `s`. -/
def maskWeight : {t : BinTree} → LeafMask t → Nat
  | .leaf, b => if b then 1 else 0
  | .node _ _, (sL, sR) => maskWeight sL + maskWeight sR

/-- Exact GGM Steiner cover size (number of maximal unpunctured sibling subtrees revealed). -/
def steinerCover : {t : BinTree} → LeafMask t → Nat
  | .leaf, _ => 0
  | .node _ _, (sL, sR) =>
      if maskWeight sL == 0 then
        if maskWeight sR == 0 then 0 else steinerCover sR + 1
      else
        if maskWeight sR == 0 then steinerCover sL + 1
        else steinerCover sL + steinerCover sR

def listProd {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x, y)) ++ listProd xs ys

def allMasks : (t : BinTree) → List (LeafMask t)
  | .leaf => [false, true]
  | .node l r => listProd (allMasks l) (allMasks r)

def countPred {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countPred p xs

/-- Combinatorial count of `m`-punctured leaf subsets of `t` having Steiner cover size `c`. -/
def steinerSubsetCount (t : BinTree) (m c : Nat) : Nat :=
  countPred (fun s => (maskWeight s == m) && (steinerCover s == c)) (allMasks t)

def sumOverC (f g : Nat → Nat) : Nat → Nat → Nat
  | 0, c => f 0 * g c
  | cL + 1, c => f (cL + 1) * g (c - (cL + 1)) + sumOverC f g cL c

def sumOverM (dL dR : Nat → Nat → Nat) (m c : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumOverC (dL (k + 1)) (dR (m - (k + 1))) c c + sumOverM dL dR m c k

/-- Exact untruncated recursive Steiner DP on `BinTree` (`m ≥ 1`). -/
def treeDP : BinTree → Nat → Nat → Nat
  | .leaf, m, c => if m == 1 && c == 0 then 1 else 0
  | .node l r, m, c =>
      let single := match c with
        | 0 => 0
        | c' + 1 => treeDP l m c' + treeDP r m c'
      single + sumOverM (treeDP l) (treeDP r) m c (m - 1)

theorem countPred_append {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), countPred p (xs ++ ys) = countPred p xs + countPred p ys
  | [], _ => by simp [countPred]
  | _ :: xs, ys => by
      simp only [List.cons_append, countPred]
      rw [countPred_append p xs ys, Nat.add_assoc]

theorem countPred_congr {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) :
    ∀ (xs : List α), countPred p xs = countPred q xs
  | [] => rfl
  | x :: xs => by simp only [countPred, h x, countPred_congr h xs]

theorem countPred_false {α : Type} : ∀ (xs : List α), countPred (fun _ => false) xs = 0
  | [] => rfl
  | _ :: xs => by simp [countPred, countPred_false xs]

theorem countPred_or_disjoint {α : Type} (p q : α → Bool)
    (hdisj : ∀ x, ¬(p x = true ∧ q x = true)) :
    ∀ (xs : List α), countPred (fun x => p x || q x) xs = countPred p xs + countPred q xs
  | [] => rfl
  | x :: xs => by
      simp only [countPred]
      rw [countPred_or_disjoint p q hdisj xs]
      by_cases hp : p x = true
      · have hqf : q x = false := Bool.eq_false_iff.mpr (fun hq => hdisj x ⟨hp, hq⟩)
        simp only [hp, hqf, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
        omega
      · have hpf : p x = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        omega

theorem countPred_map_pair {α β : Type} (x : α) (f : α × β → Bool) :
    ∀ (ys : List β), countPred f (ys.map (fun y => (x, y))) = countPred (fun y => f (x, y)) ys
  | [] => rfl
  | _ :: ys => by simp only [List.map, countPred, countPred_map_pair x f ys]

theorem countPred_listProd_and {α β : Type} (p : α → Bool) (q : β → Bool) :
    ∀ (xs : List α) (ys : List β),
      countPred (fun xy => p xy.1 && q xy.2) (listProd xs ys) = countPred p xs * countPred q ys
  | [], _ => by simp [listProd, countPred]
  | x :: xs, ys => by
      simp only [listProd, countPred]
      rw [countPred_append, countPred_map_pair, countPred_listProd_and p q xs ys]
      cases hp : p x
      · have h0 : (fun y => p x && q y) = (fun _ => false) := by funext y; simp [hp]
        rw [h0, countPred_false]; simp
      · have h1 : (fun y => p x && q y) = q := by funext y; simp [hp]
        rw [h1]; simp [Nat.add_mul]

theorem countZeroWeight : ∀ (t : BinTree),
    countPred (fun s => maskWeight s == 0) (allMasks t) = 1
  | .leaf => rfl
  | .node l r => by
      simp only [allMasks]
      have heq : countPred (fun s : LeafMask l × LeafMask r => maskWeight (t := .node l r) s == 0)
          (listProd (allMasks l) (allMasks r)) =
          countPred (fun s : LeafMask l × LeafMask r => (maskWeight s.1 == 0) && (maskWeight s.2 == 0))
          (listProd (allMasks l) (allMasks r)) := by
        apply countPred_congr
        rintro ⟨sL, sR⟩
        simp only [maskWeight]
        cases hwL : maskWeight sL <;> cases hwR : maskWeight sR <;> rfl
      rw [heq,
          countPred_listProd_and (fun x => maskWeight x == 0) (fun y => maskWeight y == 0),
          countZeroWeight l, countZeroWeight r]

def anyUpTo (k : Nat) (f : Nat → Bool) : Bool :=
  match k with
  | 0 => f 0
  | k' + 1 => f (k' + 1) || anyUpTo k' f

theorem anyUpTo_iff_exists : ∀ (k : Nat) (f : Nat → Bool),
    anyUpTo k f = true ↔ ∃ i, i ≤ k ∧ f i = true
  | 0, f => by
      simp only [anyUpTo]
      constructor
      · intro h; exact ⟨0, Nat.le_refl 0, h⟩
      · rintro ⟨i, hi, hf⟩
        have hi0 : i = 0 := by omega
        rw [hi0] at hf
        exact hf
  | k' + 1, f => by
      simp only [anyUpTo, Bool.or_eq_true, anyUpTo_iff_exists k' f]
      constructor
      · rintro (h1 | ⟨i, hi, hf⟩)
        · exact ⟨k' + 1, Nat.le_refl _, h1⟩
        · exact ⟨i, by omega, hf⟩
      · rintro ⟨i, hi, hf⟩
        by_cases heq : i = k' + 1
        · subst heq; exact Or.inl hf
        · exact Or.inr ⟨i, by omega, hf⟩

theorem countPred_anyUpTo_disjoint {α : Type} (f : Nat → α → Bool)
    (hdisj : ∀ i j x, i ≠ j → ¬(f i x = true ∧ f j x = true)) :
    ∀ (k : Nat) (xs : List α),
      countPred (fun x => anyUpTo k (fun i => f i x)) xs =
        match k with
        | 0 => countPred (f 0) xs
        | k' + 1 => countPred (f (k' + 1)) xs + countPred (fun x => anyUpTo k' (fun i => f i x)) xs
  | 0, _ => rfl
  | k' + 1, _ => by
      simp only [anyUpTo]
      apply countPred_or_disjoint
      rintro x ⟨h1, h2⟩
      rcases (anyUpTo_iff_exists k' (fun i => f i x)).mp h2 with ⟨i, hi, hfi⟩
      exact hdisj (k' + 1) i x (by omega) ⟨h1, hfi⟩

def singleTreeStep (t : BinTree) (m : Nat) : Nat → Nat
  | 0 => 0
  | c' + 1 => treeDP t m c'

/-- **Theorem (Combinatorial Exactness of `treeDP`):**
    For every binary tree `t`, every `m ≥ 1`, and every `c ≥ 0`, `treeDP t m c` equals the exact
    number of `m`-leaf puncture masks on `t` whose GGM Steiner cover size is `c`. -/
theorem treeDP_eq_steinerSubsetCount : ∀ (t : BinTree) (m c : Nat),
    1 ≤ m → treeDP t m c = steinerSubsetCount t m c
  | .leaf, m, c, hm => by
      by_cases hm1 : m = 1 <;> by_cases hc0 : c = 0
      · subst hm1; subst hc0; decide
      · subst hm1
        have hcf1 : (0 == c) = false := Bool.eq_false_iff.mpr (fun h => hc0 (Nat.beq_eq.mp h).symm)
        have hcf2 : (c == 0) = false := Bool.eq_false_iff.mpr (fun h => hc0 (Nat.beq_eq.mp h))
        simp [treeDP, steinerSubsetCount, allMasks, countPred, maskWeight, steinerCover, hcf1, hcf2]
      · subst hc0
        have hm0 : (0 == m) = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.beq_eq.mp h; omega)
        have hmf1 : (1 == m) = false := Bool.eq_false_iff.mpr (fun h => hm1 (Nat.beq_eq.mp h).symm)
        have hmf2 : (m == 1) = false := Bool.eq_false_iff.mpr (fun h => hm1 (Nat.beq_eq.mp h))
        simp [treeDP, steinerSubsetCount, allMasks, countPred, maskWeight, steinerCover, hm0, hmf1, hmf2]
      · have hcf1 : (0 == c) = false := Bool.eq_false_iff.mpr (fun h => hc0 (Nat.beq_eq.mp h).symm)
        have hcf2 : (c == 0) = false := Bool.eq_false_iff.mpr (fun h => hc0 (Nat.beq_eq.mp h))
        simp [treeDP, steinerSubsetCount, allMasks, countPred, maskWeight, steinerCover, hcf1, hcf2]
  | .node l r, m, c, hm => by
      simp only [treeDP, steinerSubsetCount, allMasks]
      let pred0 : LeafMask l × LeafMask r → Bool :=
        fun s => (maskWeight s.1 == 0) && (maskWeight s.2 == m) && (steinerCover (t := .node l r) s == c)
      let predM : LeafMask l × LeafMask r → Bool :=
        fun s => (maskWeight s.1 == m) && (maskWeight s.2 == 0) && (steinerCover (t := .node l r) s == c)
      let predMid : Nat → LeafMask l × LeafMask r → Bool :=
        fun k s => (maskWeight s.1 == k + 1) && (maskWeight s.2 == m - (k + 1)) &&
                   (steinerCover s.1 + steinerCover s.2 == c)
      let predMidAll : LeafMask l × LeafMask r → Bool :=
        if m == 1 then fun _ => false else fun s => anyUpTo (m - 2) (fun k => predMid k s)
      have hpart : ∀ s : LeafMask l × LeafMask r,
          ((maskWeight (t := .node l r) s == m) && (steinerCover (t := .node l r) s == c)) =
          ((pred0 s || predM s) || predMidAll s) := by
        rintro ⟨sL, sR⟩
        by_cases hL0 : maskWeight sL = 0
        · by_cases hR0 : maskWeight sR = 0
          · have hne : (maskWeight (t := .node l r) (sL, sR) == m) = false := by
              apply Bool.eq_false_iff.mpr; intro he
              have := Nat.beq_eq.mp he; simp [maskWeight, hL0, hR0] at this; omega
            have hp0 : pred0 (sL, sR) = false := by
              dsimp only [pred0]; apply Bool.eq_false_iff.mpr; intro he
              simp [Bool.and_eq_true, hR0] at he; omega
            have hpM : predM (sL, sR) = false := by
              dsimp only [predM]; apply Bool.eq_false_iff.mpr; intro he
              simp [Bool.and_eq_true, hL0] at he; omega
            have hpMid : predMidAll (sL, sR) = false := by
              dsimp only [predMidAll]
              split
              · rfl
              · apply Bool.eq_false_iff.mpr; intro he
                rcases (anyUpTo_iff_exists _ _).mp he with ⟨k, _, hk⟩
                dsimp only [predMid] at hk
                simp [hL0] at hk
            simp [hne, hp0, hpM, hpMid]
          · have hpM : predM (sL, sR) = false := by
              dsimp only [predM]; apply Bool.eq_false_iff.mpr; intro he
              simp [Bool.and_eq_true, hL0] at he; omega
            have hpMid : predMidAll (sL, sR) = false := by
              dsimp only [predMidAll]
              split
              · rfl
              · apply Bool.eq_false_iff.mpr; intro he
                rcases (anyUpTo_iff_exists _ _).mp he with ⟨k, _, hk⟩
                dsimp only [predMid] at hk
                simp [hL0] at hk
            dsimp only [pred0]
            simp [maskWeight, hL0, hpM, hpMid]
        · by_cases hR0 : maskWeight sR = 0
          · have hp0 : pred0 (sL, sR) = false := by
              dsimp only [pred0]; apply Bool.eq_false_iff.mpr; intro he
              simp [Bool.and_eq_true, hL0] at he
            have hpMid : predMidAll (sL, sR) = false := by
              dsimp only [predMidAll]
              by_cases hm_eq1 : m = 1
              · subst hm_eq1; rfl
              · have hm1f : (m == 1) = false := Bool.eq_false_iff.mpr (fun z => hm_eq1 (Nat.beq_eq.mp z))
                rw [hm1f]; simp only [Bool.false_eq_true, ↓reduceIte]
                apply Bool.eq_false_iff.mpr; intro he
                rcases (anyUpTo_iff_exists _ _).mp he with ⟨k, hk_le, hk⟩
                dsimp only [predMid] at hk
                rw [Bool.and_eq_true, Bool.and_eq_true] at hk
                have := Nat.beq_eq.mp hk.1.2
                omega
            dsimp only [predM]
            simp [maskWeight, hR0, hp0, hpMid]
          · have hp0 : pred0 (sL, sR) = false := by
              dsimp only [pred0]; apply Bool.eq_false_iff.mpr; intro he
              simp [Bool.and_eq_true, hL0] at he
            have hpM : predM (sL, sR) = false := by
              dsimp only [predM]; apply Bool.eq_false_iff.mpr; intro he
              simp [Bool.and_eq_true, hR0] at he
            have hcov : steinerCover (t := .node l r) (sL, sR) = steinerCover sL + steinerCover sR := by
              have hbL : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun h => hL0 (Nat.beq_eq.mp h))
              have hbR : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun h => hR0 (Nat.beq_eq.mp h))
              simp [steinerCover, hbL, hbR]
            rw [hp0, hpM, Bool.false_or, Bool.false_or, hcov]
            by_cases hm1 : m = 1
            · subst hm1
              have hfalse : (maskWeight (t := .node l r) (sL, sR) == 1) = false := by
                apply Bool.eq_false_iff.mpr; intro he
                have := Nat.beq_eq.mp he; simp [maskWeight] at this; omega
              simp [predMidAll, hfalse]
            · have hm1b : (m == 1) = false := Bool.eq_false_iff.mpr (fun h => hm1 (Nat.beq_eq.mp h))
              dsimp only [predMidAll]
              rw [hm1b]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hlhs : ((maskWeight (t := .node l r) (sL, sR) == m) && (steinerCover sL + steinerCover sR == c)) = true
              · rw [hlhs]; symm; rw [anyUpTo_iff_exists]
                rw [Bool.and_eq_true] at hlhs
                have hw := Nat.beq_eq.mp hlhs.1
                simp only [maskWeight] at hw
                refine ⟨maskWeight sL - 1, by omega, ?_⟩
                dsimp only [predMid]
                rw [Bool.and_eq_true, Bool.and_eq_true]
                exact ⟨⟨Nat.beq_eq.mpr (by omega), Nat.beq_eq.mpr (by omega)⟩, hlhs.2⟩
              · have hfl : ((maskWeight (t := .node l r) (sL, sR) == m) && (steinerCover sL + steinerCover sR == c)) = false :=
                  Bool.eq_false_iff.mpr hlhs
                rw [hfl]; symm; apply Bool.eq_false_iff.mpr; intro hrhs
                rcases (anyUpTo_iff_exists _ _).mp hrhs with ⟨k, _, hk⟩
                dsimp only [predMid] at hk
                rw [Bool.and_eq_true, Bool.and_eq_true] at hk
                have hw1 := Nat.beq_eq.mp hk.1.1
                have hw2 := Nat.beq_eq.mp hk.1.2
                apply hlhs
                rw [Bool.and_eq_true]
                exact ⟨Nat.beq_eq.mpr (by simp [maskWeight]; omega), hk.2⟩
      rw [countPred_congr hpart]
      rw [countPred_or_disjoint _ _ (by
        rintro ⟨sL, sR⟩ ⟨h1, h2⟩
        dsimp only [predMidAll] at h2
        by_cases hm_eq1 : m = 1
        · subst hm_eq1; simp at h2
        · have hm1f : (m == 1) = false := Bool.eq_false_iff.mpr (fun z => hm_eq1 (Nat.beq_eq.mp z))
          rw [hm1f] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
          rcases (anyUpTo_iff_exists _ _).mp h2 with ⟨k, hk_le, hk⟩
          dsimp only [predMid] at hk
          rw [Bool.and_eq_true, Bool.and_eq_true] at hk
          have hw1 := Nat.beq_eq.mp hk.1.1
          have hw2 := Nat.beq_eq.mp hk.1.2
          cases Bool.or_eq_true _ _ |>.mp h1 with
          | inl hp0 =>
              dsimp only [pred0] at hp0
              rw [Bool.and_eq_true, Bool.and_eq_true] at hp0
              have := Nat.beq_eq.mp hp0.1.1; omega
          | inr hpM =>
              dsimp only [predM] at hpM
              rw [Bool.and_eq_true, Bool.and_eq_true] at hpM
              have := Nat.beq_eq.mp hpM.1.2; omega)]
      rw [countPred_or_disjoint pred0 predM (by
        rintro ⟨sL, sR⟩ ⟨hp0, hpM⟩
        dsimp only [pred0, predM] at hp0 hpM
        rw [Bool.and_eq_true, Bool.and_eq_true] at hp0 hpM
        have h1 := Nat.beq_eq.mp hp0.1.1
        have h2 := Nat.beq_eq.mp hpM.1.1
        omega)]
      have hm_ne0 : m ≠ 0 := by omega
      have hc0 : countPred pred0 (listProd (allMasks l) (allMasks r)) = singleTreeStep r m c := by
        rcases Nat.eq_zero_or_pos c with hc_zero | hc_pos
        · have hf : ∀ s, pred0 s = false := by
            rintro ⟨sL, sR⟩; dsimp only [pred0]; apply Bool.eq_false_iff.mpr; intro h
            rw [Bool.and_eq_true, Bool.and_eq_true] at h
            have hL := Nat.beq_eq.mp h.1.1
            have hR := Nat.beq_eq.mp h.1.2
            have hcov := Nat.beq_eq.mp h.2
            have hbR : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun z => by have := Nat.beq_eq.mp z; omega)
            simp [steinerCover, hL, hbR, hc_zero] at hcov
          rw [countPred_congr hf, countPred_false, hc_zero]; rfl
        · let c' := c - 1
          have hc_eq : c = c' + 1 := by omega
          have heq0 : ∀ s, pred0 s = ((maskWeight s.1 == 0) && ((maskWeight s.2 == m) && (steinerCover s.2 == c'))) := by
            rintro ⟨sL, sR⟩; dsimp only [pred0]; rw [hc_eq]
            by_cases hL : maskWeight sL = 0
            · by_cases hR : maskWeight sR = m
              · simp [steinerCover, hL, hR, hm_ne0]
              · have hbRm : (maskWeight sR == m) = false := Bool.eq_false_iff.mpr (fun z => hR (Nat.beq_eq.mp z))
                simp [hL, hbRm]
            · have hbL : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun z => hL (Nat.beq_eq.mp z))
              simp [hbL]
          rw [countPred_congr heq0,
              countPred_listProd_and (fun x => maskWeight x == 0) (fun y => (maskWeight y == m) && (steinerCover y == c')),
              countZeroWeight l, Nat.one_mul, hc_eq]
          dsimp only [singleTreeStep]
          have hsub_eq := treeDP_eq_steinerSubsetCount r m c' hm
          unfold steinerSubsetCount at hsub_eq
          exact hsub_eq.symm
      have hcM : countPred predM (listProd (allMasks l) (allMasks r)) = singleTreeStep l m c := by
        rcases Nat.eq_zero_or_pos c with hc_zero | hc_pos
        · have hf : ∀ s, predM s = false := by
            rintro ⟨sL, sR⟩; dsimp only [predM]; apply Bool.eq_false_iff.mpr; intro h
            rw [Bool.and_eq_true, Bool.and_eq_true] at h
            have hL := Nat.beq_eq.mp h.1.1
            have hR := Nat.beq_eq.mp h.1.2
            have hcov := Nat.beq_eq.mp h.2
            have hbL : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun z => by have := Nat.beq_eq.mp z; omega)
            simp [steinerCover, hR, hbL, hc_zero] at hcov
          rw [countPred_congr hf, countPred_false, hc_zero]; rfl
        · let c' := c - 1
          have hc_eq : c = c' + 1 := by omega
          have heqM : ∀ s, predM s = (((maskWeight s.1 == m) && (steinerCover s.1 == c')) && (maskWeight s.2 == 0)) := by
            rintro ⟨sL, sR⟩; dsimp only [predM]; rw [hc_eq]
            by_cases hL : maskWeight sL = m
            · by_cases hR : maskWeight sR = 0
              · simp [steinerCover, hL, hR, hm_ne0]
              · have hbR0 : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun z => hR (Nat.beq_eq.mp z))
                simp [hL, hbR0]
            · have hbLm : (maskWeight sL == m) = false := Bool.eq_false_iff.mpr (fun z => hL (Nat.beq_eq.mp z))
              simp [hbLm]
          rw [countPred_congr heqM,
              countPred_listProd_and (fun x => (maskWeight x == m) && (steinerCover x == c')) (fun y => maskWeight y == 0),
              countZeroWeight r, Nat.mul_one, hc_eq]
          dsimp only [singleTreeStep]
          have hsub_eq := treeDP_eq_steinerSubsetCount l m c' hm
          unfold steinerSubsetCount at hsub_eq
          exact hsub_eq.symm
      have hcMid : countPred predMidAll (listProd (allMasks l) (allMasks r)) =
          sumOverM (treeDP l) (treeDP r) m c (m - 1) := by
        by_cases hm1 : m = 1
        · subst hm1
          simp [predMidAll, countPred_false, sumOverM]
        · have hm1b : (m == 1) = false := Bool.eq_false_iff.mpr (fun z => hm1 (Nat.beq_eq.mp z))
          have hm2 : m - 1 = (m - 2) + 1 := by omega
          dsimp only [predMidAll]
          rw [hm1b]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hm2]
          have hmid_rec : ∀ k : Nat, k ≤ m - 2 →
              countPred (fun s => anyUpTo k (fun i => predMid i s)) (listProd (allMasks l) (allMasks r)) =
              sumOverM (treeDP l) (treeDP r) m c (k + 1) := by
            intro k hk
            have hk_term : ∀ j : Nat, j ≤ m - 2 →
                countPred (predMid j) (listProd (allMasks l) (allMasks r)) =
                sumOverC (treeDP l (j + 1)) (treeDP r (m - (j + 1))) c c := by
              intro j hj
              let g : Nat → LeafMask l × LeafMask r → Bool :=
                fun cL s => ((maskWeight s.1 == j + 1) && (steinerCover s.1 == cL)) &&
                            ((maskWeight s.2 == m - (j + 1)) && (steinerCover s.2 == c - cL))
              have hgp : ∀ s, predMid j s = anyUpTo c (fun cL => g cL s) := by
                rintro ⟨sL, sR⟩; dsimp only [predMid, g]
                by_cases hw : (maskWeight sL == j + 1) = true ∧ (maskWeight sR == m - (j + 1)) = true
                · rw [hw.1, hw.2]
                  by_cases hc_ok : (steinerCover sL + steinerCover sR == c) = true
                  · simp only [hc_ok, Bool.true_and]; symm; rw [anyUpTo_iff_exists]
                    have hsum := Nat.beq_eq.mp hc_ok
                    refine ⟨steinerCover sL, by omega, ?_⟩
                    have hself : (steinerCover sL == steinerCover sL) = true := Nat.beq_eq.mpr rfl
                    have hdiff : (steinerCover sR == c - steinerCover sL) = true := Nat.beq_eq.mpr (by omega)
                    rw [hself, hdiff]
                    rfl
                  · have hc_f : (steinerCover sL + steinerCover sR == c) = false := Bool.eq_false_iff.mpr hc_ok
                    simp only [hc_f, Bool.and_false]; symm; apply Bool.eq_false_iff.mpr; intro ht
                    rcases (anyUpTo_iff_exists _ _).mp ht with ⟨cL, _, hg⟩
                    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hg
                    have h1 := Nat.beq_eq.mp hg.1.2
                    have h2 := Nat.beq_eq.mp hg.2.2
                    exact hc_ok (Nat.beq_eq.mpr (by omega))
                · have hwf : ((maskWeight sL == j + 1) && (maskWeight sR == m - (j + 1))) = false := by
                    apply Bool.eq_false_iff.mpr; intro ht; rw [Bool.and_eq_true] at ht; exact hw ht
                  rw [hwf, Bool.false_and]; symm; apply Bool.eq_false_iff.mpr; intro ht
                  rcases (anyUpTo_iff_exists _ _).mp ht with ⟨cL, _, hg⟩
                  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hg
                  exact hw ⟨hg.1.1, hg.2.1⟩
              rw [countPred_congr hgp]
              have hcrec : ∀ t_c : Nat, t_c ≤ c →
                  countPred (fun s => anyUpTo t_c (fun cL => g cL s)) (listProd (allMasks l) (allMasks r)) =
                  sumOverC (treeDP l (j + 1)) (treeDP r (m - (j + 1))) t_c c := by
                intro t_c htc
                induction t_c with
                | zero =>
                    simp only [anyUpTo, sumOverC, g, Nat.sub_zero]
                    rw [countPred_listProd_and
                          (fun x => (maskWeight x == j + 1) && (steinerCover x == 0))
                          (fun y => (maskWeight y == m - (j + 1)) && (steinerCover y == c))]
                    have hL := treeDP_eq_steinerSubsetCount l (j + 1) 0 (by omega)
                    have hR := treeDP_eq_steinerSubsetCount r (m - (j + 1)) c (by omega)
                    unfold steinerSubsetCount at hL hR
                    rw [hL, hR]
                | succ tc' ihc =>
                    rw [countPred_anyUpTo_disjoint g (by
                      rintro a b s hab ⟨ha, hb⟩
                      dsimp only [g] at ha hb
                      rw [Bool.and_eq_true, Bool.and_eq_true] at ha hb
                      have h1 := Nat.beq_eq.mp ha.1.2
                      have h2 := Nat.beq_eq.mp hb.1.2
                      omega) (tc' + 1)]
                    simp only [sumOverC]
                    rw [← ihc (by omega)]
                    dsimp only [g]
                    rw [countPred_listProd_and
                          (fun x => (maskWeight x == j + 1) && (steinerCover x == tc' + 1))
                          (fun y => (maskWeight y == m - (j + 1)) && (steinerCover y == c - (tc' + 1)))]
                    have hL := treeDP_eq_steinerSubsetCount l (j + 1) (tc' + 1) (by omega)
                    have hR := treeDP_eq_steinerSubsetCount r (m - (j + 1)) (c - (tc' + 1)) (by omega)
                    unfold steinerSubsetCount at hL hR
                    rw [hL, hR]
              exact hcrec c (Nat.le_refl c)
            induction k with
            | zero =>
                simp only [anyUpTo, sumOverM, Nat.add_zero]
                exact hk_term 0 hk
            | succ k' ih =>
                rw [countPred_anyUpTo_disjoint predMid (by
                  rintro a b s hab ⟨ha, hb⟩
                  dsimp only [predMid] at ha hb
                  rw [Bool.and_eq_true, Bool.and_eq_true] at ha hb
                  have h1 := Nat.beq_eq.mp ha.1.1
                  have h2 := Nat.beq_eq.mp hb.1.1
                  omega) (k' + 1)]
                dsimp only
                change countPred (predMid (k' + 1)) (listProd (allMasks l) (allMasks r)) +
                    countPred (fun x => anyUpTo k' fun i => predMid i x) (listProd (allMasks l) (allMasks r)) =
                  sumOverC (treeDP l (k' + 2)) (treeDP r (m - (k' + 2))) c c +
                    sumOverM (treeDP l) (treeDP r) m c (k' + 1)
                rw [hk_term (k' + 1) hk, ih (by omega)]
          exact hmid_rec (m - 2) (Nat.le_refl _)
      rw [hc0, hcM, hcMid]
      cases c <;> simp [singleTreeStep, Nat.add_comm]

theorem countPred_listProd_swap {α β : Type} (p : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      countPred (fun xy => p xy.1 xy.2) (listProd xs ys) =
      countPred (fun yx => p yx.2 yx.1) (listProd ys xs)
  | [], ys => by
      simp only [listProd, countPred]
      induction ys with
      | nil => rfl
      | cons _ ys' ih => simp [listProd, ih]
  | _ :: xs, ys => by
      simp only [listProd, countPred_append, countPred_map_pair]
      rw [countPred_listProd_swap p xs ys]
      induction ys with
      | nil => rfl
      | cons _ _ ih =>
          simp only [listProd, countPred, countPred_append, countPred_map_pair] at ih ⊢
          omega

theorem treeDP_node_comm (l r : BinTree) (m c : Nat) (hm : 1 ≤ m) :
    treeDP (.node l r) m c = treeDP (.node r l) m c := by
  rw [treeDP_eq_steinerSubsetCount (.node l r) m c hm,
      treeDP_eq_steinerSubsetCount (.node r l) m c hm]
  simp only [steinerSubsetCount, allMasks]
  rw [countPred_listProd_swap (fun x y => (maskWeight (t := .node l r) (x, y) == m) && (steinerCover (t := .node l r) (x, y) == c))]
  apply countPred_congr
  rintro ⟨sR, sL⟩
  have hw : maskWeight (t := .node l r) (sL, sR) = maskWeight (t := .node r l) (sR, sL) := by
    simp [maskWeight, Nat.add_comm]
  have hc : steinerCover (t := .node l r) (sL, sR) = steinerCover (t := .node r l) (sR, sL) := by
    simp only [steinerCover]
    cases hwL : (maskWeight sL == 0) <;> cases hwR : (maskWeight sR == 0) <;> simp [Nat.add_comm]
  rw [hw, hc]

theorem steinerCover_le_mul_height : ∀ (t : BinTree) (s : LeafMask t),
    1 ≤ maskWeight s → steinerCover s ≤ maskWeight s * treeHeight t
  | .leaf, _, _ => by simp [steinerCover]
  | .node l r, (sL, sR), hw => by
      simp only [maskWeight, treeHeight, steinerCover] at hw ⊢
      have hmaxL : treeHeight l ≤ max (treeHeight l) (treeHeight r) := Nat.le_max_left _ _
      have hmaxR : treeHeight r ≤ max (treeHeight l) (treeHeight r) := Nat.le_max_right _ _
      have hb00 : (0 == 0) = true := rfl
      by_cases hL0 : maskWeight sL = 0
      · have hR1 : 1 ≤ maskWeight sR := by omega
        have hbR : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun z => by have := Nat.beq_eq.mp z; omega)
        simp only [hL0, hb00, ↓reduceIte, hbR, Bool.false_eq_true, Nat.zero_add]
        have ihr := steinerCover_le_mul_height r sR hR1
        have hstep : maskWeight sR * treeHeight r + 1 ≤ maskWeight sR * (max (treeHeight l) (treeHeight r) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hmaxR) hR1
        omega
      · have hL1 : 1 ≤ maskWeight sL := by omega
        have hbL : (maskWeight sL == 0) = false := Bool.eq_false_iff.mpr (fun z => hL0 (Nat.beq_eq.mp z))
        by_cases hR0 : maskWeight sR = 0
        · simp only [hbL, Bool.false_eq_true, ↓reduceIte, hR0, hb00, Nat.add_zero]
          have ihl := steinerCover_le_mul_height l sL hL1
          have hstep : maskWeight sL * treeHeight l + 1 ≤ maskWeight sL * (max (treeHeight l) (treeHeight r) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            exact Nat.add_le_add (Nat.mul_le_mul_left _ hmaxL) hL1
          omega
        · have hR1 : 1 ≤ maskWeight sR := by omega
          have hbR : (maskWeight sR == 0) = false := Bool.eq_false_iff.mpr (fun z => hR0 (Nat.beq_eq.mp z))
          simp only [hbL, hbR, Bool.false_eq_true, ↓reduceIte]
          have ihl := steinerCover_le_mul_height l sL hL1
          have ihr := steinerCover_le_mul_height r sR hR1
          let H := max (treeHeight l) (treeHeight r)
          have h1 : maskWeight sL * treeHeight l ≤ maskWeight sL * H := Nat.mul_le_mul_left _ hmaxL
          have h2 : maskWeight sR * treeHeight r ≤ maskWeight sR * H := Nat.mul_le_mul_left _ hmaxR
          have h3 : maskWeight sL * H + maskWeight sR * H ≤ (maskWeight sL + maskWeight sR) * (H + 1) := by
            rw [← Nat.add_mul, Nat.mul_add, Nat.mul_one]
            exact Nat.le_add_right _ _
          exact Nat.le_trans (Nat.add_le_add ihl ihr) (Nat.le_trans (Nat.add_le_add h1 h2) h3)

theorem treeDP_eq_zero_of_gt_height (t : BinTree) (m c : Nat) (hm : 1 ≤ m)
    (hc : m * treeHeight t < c) : treeDP t m c = 0 := by
  rw [treeDP_eq_steinerSubsetCount t m c hm]
  simp only [steinerSubsetCount]
  have hf : ∀ s : LeafMask t, ((maskWeight s == m) && (steinerCover s == c)) = false := by
    intro s
    apply Bool.eq_false_iff.mpr; intro ht
    rw [Bool.and_eq_true] at ht
    have hw := Nat.beq_eq.mp ht.1
    have hcov := Nat.beq_eq.mp ht.2
    have hb := steinerCover_le_mul_height t s (by omega)
    rw [hw, hcov] at hb
    omega
  rw [countPred_congr hf, countPred_false]

/-! ### Complete Binary Heap Construction & Exact Match with Python `left_right_leaves` -/

def perfectTree : Nat → BinTree
  | 0 => .leaf
  | h + 1 => .node (perfectTree h) (perfectTree h)

/-- Complete binary heap on `n ∈ [2^h, 2^(h+1)]` leaves, defined structurally on `h`. -/
def buildHeapOctave : Nat → Nat → BinTree
  | 0, n => if n ≤ 1 then .leaf else .node .leaf .leaf
  | h + 1, n =>
      if n ≤ 2 ^ (h + 1) + 2 ^ h then
        .node (buildHeapOctave h (n - 2 ^ h)) (perfectTree h)
      else
        .node (perfectTree (h + 1)) (buildHeapOctave h (n - 2 ^ (h + 1)))

theorem numLeaves_perfectTree : ∀ h : Nat, numLeaves (perfectTree h) = 2 ^ h
  | 0 => rfl
  | h + 1 => by
      simp only [perfectTree, numLeaves, numLeaves_perfectTree h, Nat.pow_succ]; omega

theorem treeHeight_perfectTree : ∀ h : Nat, treeHeight (perfectTree h) = h
  | 0 => rfl
  | h + 1 => by simp [perfectTree, treeHeight, treeHeight_perfectTree h]

theorem numLeaves_buildHeapOctave : ∀ (h n : Nat),
    2 ^ h ≤ n → n ≤ 2 ^ (h + 1) → numLeaves (buildHeapOctave h n) = n
  | 0, n, hlo, hhi => by
      simp only [buildHeapOctave]
      by_cases hn1 : n ≤ 1
      · have : n = 1 := by simp at hlo; omega
        subst this; rfl
      · have : n = 2 := by simp at hlo hhi; omega
        subst this; rfl
  | h + 1, n, hlo, hhi => by
      simp only [buildHeapOctave]
      have hp1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; omega
      have hp2 : 2 ^ (h + 2) = 4 * 2 ^ h := by rw [Nat.pow_succ, hp1]; omega
      split
      · simp only [numLeaves, numLeaves_perfectTree h]
        rw [numLeaves_buildHeapOctave h (n - 2 ^ h) (by omega) (by omega)]; omega
      · simp only [numLeaves, numLeaves_perfectTree (h + 1)]
        rw [numLeaves_buildHeapOctave h (n - 2 ^ (h + 1)) (by omega) (by omega)]; omega

theorem buildHeapOctave_left_end : ∀ h : Nat, buildHeapOctave h (2 ^ h) = perfectTree h
  | 0 => rfl
  | h + 1 => by
      simp only [buildHeapOctave]
      have hle : 2 ^ (h + 1) ≤ 2 ^ (h + 1) + 2 ^ h := Nat.le_add_right _ _
      simp only [hle, ↓reduceIte]
      have hsub : 2 ^ (h + 1) - 2 ^ h = 2 ^ h := by rw [Nat.pow_succ]; omega
      rw [hsub, buildHeapOctave_left_end h]; rfl

theorem buildHeapOctave_right_end : ∀ h : Nat, buildHeapOctave h (2 ^ (h + 1)) = perfectTree (h + 1)
  | 0 => rfl
  | h + 1 => by
      simp only [buildHeapOctave]
      have hp1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; omega
      have hp2 : 2 ^ (h + 2) = 4 * 2 ^ h := by rw [Nat.pow_succ, hp1]; omega
      have hppos : 0 < 2 ^ h := Nat.two_pow_pos h
      have hgt : ¬ (2 ^ (h + 2) ≤ 2 ^ (h + 1) + 2 ^ h) := by omega
      simp only [hgt, ↓reduceIte]
      have hsub : 2 ^ (h + 2) - 2 ^ (h + 1) = 2 ^ (h + 1) := by omega
      rw [hsub, buildHeapOctave_right_end h]; rfl

/-- Canonical complete binary heap on `L ≥ 1` leaves. -/
def canonicalHeap (L : Nat) : BinTree :=
  if L ≤ 1 then .leaf else buildHeapOctave (Nat.log2 (L - 1)) L

theorem canonicalHeap_eq_buildHeapOctave (h L : Nat) (hlo : 2 ^ h ≤ L) (hhi : L ≤ 2 ^ (h + 1)) :
    canonicalHeap L = buildHeapOctave h L := by
  unfold canonicalHeap
  by_cases hL1 : L ≤ 1
  · have hL_eq : L = 1 := by have := Nat.two_pow_pos h; omega
    have hh0 : h = 0 := by
      by_cases hz : h = 0
      · exact hz
      · have hp := pow2_strict_mono (a := 0) (b := h) (by omega); omega
    subst hL_eq; subst hh0; rfl
  · simp only [hL1, ↓reduceIte]
    by_cases heq_lo : L = 2 ^ h
    · subst heq_lo
      have hh_pos : 1 ≤ h := by
        by_cases hz : h = 0
        · subst hz; simp at hL1
        · omega
      have hlog : Nat.log2 (2 ^ h - 1) = h - 1 := by
        apply Nat.le_antisymm
        · have hlt : Nat.log2 (2 ^ h - 1) < h := by
            apply (Nat.log2_lt (by have := pow2_strict_mono (a := 0) (b := h) (by omega); omega)).mpr
            have := Nat.two_pow_pos h; omega
          omega
        · apply (Nat.le_log2 (by have := pow2_strict_mono (a := 0) (b := h) (by omega); omega)).mpr
          have h1 : (h - 1) + 1 = h := by omega
          have hpow : 2 ^ h = 2 ^ (h - 1) * 2 := by
            rw [← Nat.pow_succ 2 (h - 1)]
            exact congrArg (2 ^ ·) h1.symm
          have hpos := Nat.two_pow_pos (h - 1)
          omega
      have h1 : (h - 1) + 1 = h := by omega
      have hp_eq : 2 ^ h = 2 ^ ((h - 1) + 1) := congrArg (2 ^ ·) h1.symm
      rw [hlog, buildHeapOctave_left_end h]
      rw [hp_eq, buildHeapOctave_right_end (h - 1), h1]
    · have hlog : Nat.log2 (L - 1) = h := by
        apply Nat.le_antisymm
        · have hlt : Nat.log2 (L - 1) < h + 1 := (Nat.log2_lt (by omega)).mpr (by omega)
          omega
        · exact (Nat.le_log2 (by omega)).mpr (by omega)
      rw [hlog]

theorem exists_octave_below_cap : ∀ (K L : Nat), 1 ≤ L → L ≤ 2 ^ K →
    (K = 0 ∧ L = 1) ∨ ∃ h : Nat, h < K ∧ 2 ^ h ≤ L ∧ L ≤ 2 ^ (h + 1)
  | 0, L, h1, hhi => Or.inl ⟨rfl, by simp at hhi; omega⟩
  | K' + 1, L, h1, hhi => by
      apply Or.inr
      by_cases hmid : L ≤ 2 ^ K'
      · cases exists_octave_below_cap K' L h1 hmid with
        | inl h0 =>
            rcases h0 with ⟨rfl, rfl⟩
            exact ⟨0, by omega, by decide, by decide⟩
        | inr hex =>
            rcases hex with ⟨h, hh, hlo, hup⟩
            exact ⟨h, by omega, hlo, hup⟩
      · exact ⟨K', by omega, by omega, hhi⟩

set_option maxRecDepth 4000 in
/-- Cross-check on non-power-of-2 (`L = 5`) and power-of-2 (`L = 8`) heaps via pure kernel `decide`. -/
theorem brute_vs_dp_crosscheck_L5_L16 :
    let t5 := canonicalHeap 5
    let t8 := canonicalHeap 8
    numLeaves t5 = 5 ∧ numLeaves t8 = 8 ∧
    (List.map (fun c => treeDP t5 2 c) [0, 1, 2, 3, 4] =
      List.map (fun c => steinerSubsetCount t5 2 c) [0, 1, 2, 3, 4]) ∧
    (List.map (fun c => treeDP t8 3 c) [0, 1, 2, 3, 4, 5, 6, 7] =
      List.map (fun c => steinerSubsetCount t8 3 c) [0, 1, 2, 3, 4, 5, 6, 7]) := by
  dsimp only
  rw [canonicalHeap_eq_buildHeapOctave 2 5 (by decide) (by decide),
      canonicalHeap_eq_buildHeapOctave 3 8 (by decide) (by decide)]
  decide

/-! ## Section 3: Kronecker `2^288` Polynomial Convolution Soundness (`1 ≤ τ ≤ 12`) -/

def dpPrefixSum (d : Nat → Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => d m 0
  | t + 1 => dpPrefixSum d m t + d m (t + 1)

def PolyDom (d : Nat → Nat → Nat) (tbl : PolyTbl) : Prop :=
  ∀ m c : Nat, 1 ≤ m → m ≤ 12 → c ≤ cmaxOf m → d m c ≤ coeff (tblRowAt tbl (m - 1)) c

theorem dpPrefixSum_le_polyPrefixSum {d : Nat → Nat → Nat} {tbl : PolyTbl}
    (hDom : PolyDom d tbl) (m : Nat) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    ∀ t : Nat, t ≤ cmaxOf m → dpPrefixSum d m t ≤ polyPrefixSum t (tblRowAt tbl (m - 1))
  | 0, ht => hDom m 0 hm1 hm12 ht
  | t' + 1, ht => by
      simp only [dpPrefixSum, polyPrefixSum]
      exact Nat.add_le_add
        (dpPrefixSum_le_polyPrefixSum hDom m hm1 hm12 t' (by omega))
        (hDom m (t' + 1) hm1 hm12 ht)

theorem kBase_eq_pow : kBase = 2 ^ 288 := by
  unfold kBase; rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem limbBound_eq_pow : limbBound = 2 ^ 128 := by
  unfold limbBound; rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem kBase_pos : 0 < kBase := by rw [kBase_eq_pow]; exact Nat.two_pow_pos 288
theorem limbBound_pos : 0 < limbBound := by rw [limbBound_eq_pow]; exact Nat.two_pow_pos 128
theorem limbBound_le_kBase : limbBound ≤ kBase := by decide
theorem two_limbBound_lt_kBase : 2 * limbBound < kBase := by decide
theorem kConvBudget_lt_kBase :
    2 * limbBound + 11 * (117 * (limbBound * limbBound)) < kBase := by decide

theorem shift288_eq_mul_kBase (n : Nat) : (n <<< 288) = n * kBase := by
  rw [Nat.shiftLeft_eq, kBase_eq_pow]

theorem mul_lt_mul_strict {a b A B : Nat} (ha : a < A) (hb : b < B) : a * b < A * B := by
  have h1 : (a + 1) * (b + 1) ≤ A * B := Nat.mul_le_mul ha hb
  have h2 : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
  omega

theorem kLimb_zero : ∀ c : Nat, kLimb 0 c = 0
  | 0 => by simp [kLimb]
  | c + 1 => by simp [kLimb, kLimb_zero c]

theorem kLimb_mul_kBase (p : Nat) :
    kLimb (p * kBase) 0 = 0 ∧ ∀ c : Nat, kLimb (p * kBase) (c + 1) = kLimb p c := by
  refine ⟨by simp [kLimb], fun c => ?_⟩
  simp [kLimb, Nat.mul_div_cancel p kBase_pos]

theorem kLimb_packPoly : ∀ (xs : Poly),
    checkBoundedPoly xs = true →
    (∀ c : Nat, kLimb (packPoly xs) c = coeff xs c) ∧
    (∀ c : Nat, kLimb (packPoly xs) c < limbBound) ∧
    packPoly xs < kBase ^ xs.length
  | [], _ => by
      have hp0 : packPoly [] = 0 := rfl
      refine ⟨fun c => ?_, fun c => ?_, ?_⟩
      · rw [hp0, kLimb_zero]; cases c <;> rfl
      · rw [hp0, kLimb_zero]; exact limbBound_pos
      · rw [hp0]; exact Nat.zero_lt_one
  | x :: xs, hb => by
      simp only [checkBoundedPoly, Bool.and_eq_true, Nat.ble_eq] at hb
      rcases kLimb_packPoly xs hb.2 with ⟨hEq, hLt, hPow⟩
      have hx_kBase : x < kBase := Nat.lt_of_lt_of_le hb.1 limbBound_le_kBase
      have hmod : (x + (packPoly xs) * kBase) % kBase = x := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx_kBase]
      have hdiv : (x + (packPoly xs) * kBase) / kBase = packPoly xs := by
        rw [Nat.add_mul_div_right _ _ kBase_pos, Nat.div_eq_of_lt hx_kBase, Nat.zero_add]
      have hpack : packPoly (x :: xs) = x + (packPoly xs) * kBase := by
        rw [← shift288_eq_mul_kBase]; rfl
      refine ⟨?_, ?_, ?_⟩
      · intro c; rw [hpack]
        cases c with
        | zero => simp only [kLimb, coeff, hmod]
        | succ c' => simp only [kLimb, coeff, hdiv, hEq c']
      · intro c; rw [hpack]
        cases c with
        | zero => simp only [kLimb, hmod]; exact hb.1
        | succ c' => simp only [kLimb, hdiv]; exact hLt c'
      · rw [hpack, List.length_cons, Nat.pow_succ]
        have h1 : (packPoly xs + 1) * kBase ≤ (kBase ^ xs.length) * kBase :=
          Nat.mul_le_mul_right kBase hPow
        rw [Nat.add_mul, Nat.one_mul] at h1
        exact Nat.lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left hx_kBase _) h1

theorem kLimb_add : ∀ (c x y : Nat),
    (∀ j : Nat, kLimb x j + kLimb y j < kBase) →
    kLimb (x + y) c = kLimb x c + kLimb y c
  | 0, x, y, h => by
      have h0 : x % kBase + y % kBase < kBase := h 0
      have hdecomp : x + y = (x % kBase + y % kBase) + (x / kBase + y / kBase) * kBase := by
        have hx := Nat.div_add_mod x kBase
        have hy := Nat.div_add_mod y kBase
        have hmul : (x / kBase + y / kBase) * kBase = kBase * (x / kBase) + kBase * (y / kBase) := by
          rw [Nat.add_mul, Nat.mul_comm (x / kBase) kBase, Nat.mul_comm (y / kBase) kBase]
        omega
      simp only [kLimb]
      rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
  | c + 1, x, y, h => by
      have h0 : x % kBase + y % kBase < kBase := h 0
      have hdecomp : x + y = (x % kBase + y % kBase) + (x / kBase + y / kBase) * kBase := by
        have hx := Nat.div_add_mod x kBase
        have hy := Nat.div_add_mod y kBase
        have hmul : (x / kBase + y / kBase) * kBase = kBase * (x / kBase) + kBase * (y / kBase) := by
          rw [Nat.add_mul, Nat.mul_comm (x / kBase) kBase, Nat.mul_comm (y / kBase) kBase]
        omega
      simp only [kLimb]
      have hdiv : (x + y) / kBase = x / kBase + y / kBase := by
        rw [hdecomp, Nat.add_mul_div_right _ _ kBase_pos, Nat.div_eq_of_lt h0, Nat.zero_add]
      rw [hdiv]
      exact kLimb_add c (x / kBase) (y / kBase) (fun j => h (j + 1))

theorem kLimb_scale (v : Nat) : ∀ (c y : Nat),
    (∀ j : Nat, v * kLimb y j < kBase) →
    kLimb (v * y) c = v * kLimb y c
  | 0, y, h => by
      have h0 : v * (y % kBase) < kBase := h 0
      have hdecomp : v * y = v * (y % kBase) + (v * (y / kBase)) * kBase := by
        conv => lhs; rw [← Nat.div_add_mod y kBase]
        rw [Nat.mul_add, ← Nat.mul_assoc v kBase, Nat.mul_comm v kBase,
            Nat.mul_assoc kBase v, Nat.mul_comm kBase (v * (y / kBase)), Nat.add_comm]
      simp only [kLimb]
      rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
  | c + 1, y, h => by
      have h0 : v * (y % kBase) < kBase := h 0
      have hdecomp : v * y = v * (y % kBase) + (v * (y / kBase)) * kBase := by
        conv => lhs; rw [← Nat.div_add_mod y kBase]
        rw [Nat.mul_add, ← Nat.mul_assoc v kBase, Nat.mul_comm v kBase,
            Nat.mul_assoc kBase v, Nat.mul_comm kBase (v * (y / kBase)), Nat.add_comm]
      simp only [kLimb]
      have hdiv : (v * y) / kBase = v * (y / kBase) := by
        rw [hdecomp, Nat.add_mul_div_right _ _ kBase_pos, Nat.div_eq_of_lt h0, Nat.zero_add]
      rw [hdiv]
      exact kLimb_scale v c (y / kBase) (fun j => h (j + 1))

def sumOverCForward (f g : Nat → Nat) : Nat → Nat
  | 0 => f 0 * g 0
  | c + 1 => f 0 * g (c + 1) + sumOverCForward (fun i => f (i + 1)) g c

theorem sumOverCForward_zero_left (g : Nat → Nat) : ∀ c : Nat, sumOverCForward (fun _ => 0) g c = 0
  | 0 => by simp [sumOverCForward]
  | c + 1 => by simp [sumOverCForward, sumOverCForward_zero_left g c]

/-- **Kronecker Polynomial Convolution Soundness (`B = 2^288`):**
    Integer multiplication `x * y` computes the exact polynomial Cauchy product across all base-`2^288` limbs. -/
theorem kLimb_mul_conv : ∀ (D x y M1 M2 : Nat),
    x < kBase ^ D →
    (∀ c, kLimb x c < M1) →
    (∀ c, kLimb y c < M2) →
    D * (M1 * M2) ≤ kBase →
    (∀ c, kLimb (x * y) c = sumOverCForward (kLimb x) (kLimb y) c) ∧
    (∀ c, kLimb (x * y) c ≤ D * (M1 * M2))
  | 0, x, y, M1, M2, hx, _, _, _ => by
      have hx0 : x = 0 := by simp at hx; exact hx
      subst hx0
      refine ⟨fun c => ?_, fun c => ?_⟩
      · have hcongr : ∀ c, sumOverCForward (kLimb 0) (kLimb y) c = 0 := by
          have hfn : kLimb 0 = (fun _ => 0) := by funext j; exact kLimb_zero j
          rw [hfn]; exact sumOverCForward_zero_left (kLimb y)
        rw [Nat.zero_mul, kLimb_zero, hcongr c]
      · rw [Nat.zero_mul, kLimb_zero]; omega
  | D' + 1, x, y, M1, M2, hx, hxM, hyM, hCap => by
      let rx := x % kBase
      let qx := x / kBase
      have hqx_pow : qx < kBase ^ D' := by
        dsimp only [qx]
        rw [Nat.pow_succ, Nat.mul_comm (kBase ^ D') kBase] at hx
        exact (Nat.div_lt_iff_lt_mul kBase_pos).mpr (by rw [Nat.mul_comm]; exact hx)
      have hqx_M : ∀ c, kLimb qx c < M1 := fun c => hxM (c + 1)
      have hrx_M : rx < M1 := hxM 0
      have hD'_cap : D' * (M1 * M2) ≤ kBase := by
        rw [Nat.add_mul, Nat.one_mul] at hCap; omega
      rcases kLimb_mul_conv D' qx y M1 M2 hqx_pow hqx_M hyM hD'_cap with ⟨ihEq, ihBound⟩
      have hscale_lt : ∀ j, rx * kLimb y j < M1 * M2 :=
        fun j => mul_lt_mul_strict hrx_M (hyM j)
      have h1M : M1 * M2 ≤ kBase := by rw [Nat.add_mul, Nat.one_mul] at hCap; omega
      have hscale_eq : ∀ c, kLimb (rx * y) c = rx * kLimb y c :=
        fun c => kLimb_scale rx c y (fun j => Nat.lt_of_lt_of_le (hscale_lt j) h1M)
      have hshift_bound : ∀ c, kLimb ((qx * y) * kBase) c ≤ D' * (M1 * M2) := by
        intro c; cases c with
        | zero => rw [(kLimb_mul_kBase (qx * y)).1]; omega
        | succ c' => rw [(kLimb_mul_kBase (qx * y)).2 c']; exact ihBound c'
      have hsum_lt_cap : ∀ j, kLimb (rx * y) j + kLimb ((qx * y) * kBase) j < (D' + 1) * (M1 * M2) := by
        intro j
        rw [hscale_eq j, Nat.add_mul, Nat.one_mul]
        have h1 := hscale_lt j
        have h2 := hshift_bound j
        omega
      have hx_decomp : x * y = rx * y + (qx * y) * kBase := by
        have hxd : x = rx + qx * kBase := by
          dsimp only [rx, qx]
          have h := Nat.div_add_mod x kBase
          rw [Nat.mul_comm kBase (x / kBase)] at h
          omega
        conv => lhs; rw [hxd]
        rw [Nat.add_mul, Nat.mul_right_comm qx kBase y]
      refine ⟨fun c => ?_, fun c => ?_⟩
      · rw [hx_decomp, kLimb_add c _ _ (fun j => Nat.lt_of_lt_of_le (hsum_lt_cap j) hCap), hscale_eq c]
        cases c with
        | zero => rw [(kLimb_mul_kBase (qx * y)).1, Nat.add_zero]; rfl
        | succ c' => rw [(kLimb_mul_kBase (qx * y)).2 c', ihEq c']; rfl
      · rw [hx_decomp, kLimb_add c _ _ (fun j => Nat.lt_of_lt_of_le (hsum_lt_cap j) hCap)]
        exact Nat.le_of_lt (hsum_lt_cap c)

theorem checkPackedLePoly_sound : ∀ (cap x : Nat) (ys : Poly),
    checkPackedLePoly cap x ys = true →
    ∀ c : Nat, c < cap → kLimb x c ≤ coeff ys c
  | 0, _, _, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | cap + 1, x, [], h, c, hc => by
      simp only [checkPackedLePoly, Bool.and_eq_true, Nat.ble_eq] at h
      cases c with
      | zero => simp only [kLimb, coeff]; omega
      | succ c' =>
          simp only [kLimb, coeff]
          exact checkPackedLePoly_sound cap (x / kBase) [] h.2 c' (by omega)
  | cap + 1, x, _ :: ys', h, c, hc => by
      simp only [checkPackedLePoly, Bool.and_eq_true, Nat.ble_eq] at h
      cases c with
      | zero => simp only [kLimb, coeff]; exact h.1
      | succ c' =>
          simp only [kLimb, coeff]
          exact checkPackedLePoly_sound cap (x / kBase) ys' h.2 c' (by omega)

theorem sumOverC_eq_forward : ∀ (k : Nat) (f g : Nat → Nat) (c : Nat),
    k ≤ c →
    sumOverC f g k c =
      match k with
      | 0 => f 0 * g c
      | k' + 1 => f 0 * g c + sumOverC (fun i => f (i + 1)) g k' (c - 1)
  | 0, _, _, _, _ => rfl
  | k' + 1, f, g, c, hk => by
      cases k' with
      | zero => simp only [sumOverC, Nat.zero_add]; omega
      | succ k'' =>
          have ih := sumOverC_eq_forward (k'' + 1) f g c (by omega)
          simp only [sumOverC] at ih ⊢
          have hsub : c - (k'' + 2) = (c - 1) - (k'' + 1) := by omega
          rw [hsub]; omega

theorem sumOverC_diag_eq_forward : ∀ (c : Nat) (f g : Nat → Nat),
    sumOverC f g c c = sumOverCForward f g c
  | 0, _, _ => rfl
  | c' + 1, f, g => by
      rw [sumOverC_eq_forward (c' + 1) f g (c' + 1) (Nat.le_refl _)]
      simp only [Nat.add_sub_cancel, sumOverCForward]
      rw [sumOverC_diag_eq_forward c' (fun i => f (i + 1)) g]

theorem sumOverC_mono (f f' g g' : Nat → Nat) :
    ∀ (k c : Nat),
      (∀ i, i ≤ k → f i ≤ f' i) →
      (∀ j, j ≤ c → g j ≤ g' j) →
      sumOverC f g k c ≤ sumOverC f' g' k c
  | 0, c, hf, hg => Nat.mul_le_mul (hf 0 (Nat.le_refl 0)) (hg c (Nat.le_refl c))
  | k' + 1, c, hf, hg => by
      simp only [sumOverC]
      exact Nat.add_le_add
        (Nat.mul_le_mul (hf (k' + 1) (Nat.le_refl _)) (hg (c - (k' + 1)) (by omega)))
        (sumOverC_mono f f' g g' k' c (fun i hi => hf i (by omega)) hg)

theorem checkBoundedRows_at : ∀ (tbl : PolyTbl) (idx : Nat),
    checkBoundedRows tbl = true → idx < tbl.length →
    (tblRowAt tbl idx).length ≤ 117 ∧ checkBoundedPoly (tblRowAt tbl idx) = true
  | [], _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, 0, hb, _ => by
      simp only [checkBoundedRows, Bool.and_eq_true, Nat.ble_eq, tblRowAt] at hb ⊢
      exact ⟨hb.1.1, hb.1.2⟩
  | _ :: rs, idx + 1, hb, hlt => by
      simp only [checkBoundedRows, Bool.and_eq_true] at hb
      exact checkBoundedRows_at rs idx hb.2 (by simp at hlt; omega)

def natGetAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => natGetAt xs i

theorem packTbl_length : ∀ tbl : PolyTbl, (packTbl tbl).length = tbl.length
  | [] => rfl
  | _ :: rs => congrArg (· + 1) (packTbl_length rs)

theorem natGetAt_packTbl : ∀ (tbl : PolyTbl) (idx : Nat),
    idx < tbl.length → natGetAt (packTbl tbl) idx = packPoly (tblRowAt tbl idx)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: rs, i + 1, h => natGetAt_packTbl rs i (by simp at h; omega)

theorem natGetAt_append_left : ∀ (xs ys : List Nat) (j : Nat),
    j < xs.length → natGetAt (xs ++ ys) j = natGetAt xs j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, j + 1, h => natGetAt_append_left xs ys j (by simp at h; omega)

theorem natGetAt_take : ∀ (xs : List Nat) (k j : Nat),
    j < k → natGetAt (xs.take k) j = natGetAt xs j
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | [], _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: xs, k + 1, j + 1, h => natGetAt_take xs k j (by omega)

theorem natGetAt_reverse : ∀ (xs : List Nat) (j : Nat),
    j < xs.length → natGetAt xs.reverse j = natGetAt xs (xs.length - 1 - j)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, j, h => by
      simp only [List.reverse_cons]
      by_cases hj : j < xs.length
      · rw [natGetAt_append_left xs.reverse [x] j (by simp [hj]), natGetAt_reverse xs j hj]
        simp only [List.length_cons]
        have hg : xs.length + 1 - 1 - j = (xs.length - 1 - j) + 1 := by omega
        rw [hg]; rfl
      · have hj_eq : j = xs.length := by simp at h; omega
        subst hj_eq
        let rec hexact (ys : List Nat) (v : Nat) : natGetAt (ys ++ [v]) ys.length = v :=
          match ys with
          | [] => rfl
          | _ :: ys' => hexact ys' v
        rw [List.length_reverse.symm, hexact xs.reverse x]
        simp [natGetAt]

theorem pow_kBase_mono {a b : Nat} (hab : a ≤ b) : kBase ^ a ≤ kBase ^ b := by
  have h1 : kBase ^ b = kBase ^ a * kBase ^ (b - a) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hab]
  rw [h1]
  exact Nat.le_mul_of_pos_right _ (pow_pos_of_pos kBase_pos (b - a))

theorem kSumConv_bound_and_dom :
    ∀ (k : Nat) (aList bList : List Nat) (A B : PolyTbl) (dL dR : Nat → Nat → Nat) (m : Nat),
      checkBoundedTbl A = true → checkBoundedTbl B = true →
      PolyDom dL A → PolyDom dR B →
      1 ≤ m → m ≤ 12 → k < m →
      aList.length = k → k ≤ bList.length →
      (∀ j, j < k → natGetAt aList j = packPoly (tblRowAt A (k - 1 - j))) →
      (∀ j, j < k → natGetAt bList j = packPoly (tblRowAt B ((m - 1 - k) + j))) →
      (∀ c, kLimb (kSumConv aList bList) c ≤ k * (117 * (limbBound * limbBound))) ∧
      (∀ c, c ≤ cmaxOf m → sumOverM dL dR m c k ≤ kLimb (kSumConv aList bList) c)
  | 0, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      refine ⟨fun c => by simp only [kSumConv, kLimb_zero, Nat.zero_mul, Nat.le_refl], fun c _ => by simp [sumOverM]⟩
  | 0, _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, haLen, _, _, _ => by simp at haLen
  | k' + 1, [], _, _, _, _, _, _, _, _, _, _, _, _, _, haLen, _, _, _ => by simp at haLen
  | k' + 1, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, hbLen, _, _ => by simp at hbLen
  | k' + 1, aHead :: aTail, bHead :: bTail, A, B, dL, dR, m,
      hbA, hbB, hDomA, hDomB, hm1, hm12, hkm, haLen, hbLen, haEq, hbEq => by
      simp only [checkBoundedTbl, Bool.and_eq_true, Nat.beq_eq] at hbA hbB
      have ha0 : aHead = packPoly (tblRowAt A k') := by
        have h := haEq 0 (by omega); simp [natGetAt] at h; exact h
      have hb0 : bHead = packPoly (tblRowAt B (m - 1 - (k' + 1))) := by
        have h := hbEq 0 (by omega); simp [natGetAt] at h; exact h
      have hRowA := checkBoundedRows_at A k' hbA.2 (by omega)
      have hRowB := checkBoundedRows_at B (m - 1 - (k' + 1)) hbB.2 (by omega)
      rcases kLimb_packPoly _ hRowA.2 with ⟨hEqA, hLtA, hPowA⟩
      rcases kLimb_packPoly _ hRowB.2 with ⟨hEqB, hLtB, _⟩
      have hPow117 : aHead < kBase ^ 117 := by
        rw [ha0]; exact Nat.lt_of_lt_of_le hPowA (pow_kBase_mono hRowA.1)
      have hCap117 : 117 * (limbBound * limbBound) ≤ kBase := by
        have hc := kConvBudget_lt_kBase; omega
      have hMul := kLimb_mul_conv 117 aHead bHead limbBound limbBound
        hPow117 (by rw [ha0]; exact hLtA) (by rw [hb0]; exact hLtB) hCap117
      rcases kSumConv_bound_and_dom k' aTail bTail A B dL dR m
        (by simp [checkBoundedTbl, hbA]) (by simp [checkBoundedTbl, hbB])
        hDomA hDomB hm1 hm12 (by omega)
        (by simp at haLen; omega) (by simp at hbLen; omega)
        (fun j hj => by
          have h := haEq (j + 1) (by omega); simp only [natGetAt] at h
          have hidx : k' + 1 - 1 - (j + 1) = k' - 1 - j := by omega
          rw [hidx] at h; exact h)
        (fun j hj => by
          have h := hbEq (j + 1) (by omega); simp only [natGetAt] at h
          have hidx : (m - 1 - (k' + 1)) + (j + 1) = (m - 1 - k') + j := by omega
          rw [hidx] at h; exact h) with ⟨ihBound, ihDom⟩
      have hAddLt : ∀ j, kLimb (aHead * bHead) j + kLimb (kSumConv aTail bTail) j < kBase := by
        intro j
        have h1 := hMul.2 j
        have h2 := ihBound j
        have hsum : 117 * (limbBound * limbBound) + k' * (117 * (limbBound * limbBound)) =
            (k' + 1) * (117 * (limbBound * limbBound)) := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hk11 : (k' + 1) * (117 * (limbBound * limbBound)) ≤ 11 * (117 * (limbBound * limbBound)) :=
          Nat.mul_le_mul_right _ (by omega)
        have hbud := kConvBudget_lt_kBase
        omega
      refine ⟨fun c => ?_, fun c hc => ?_⟩
      · simp only [kSumConv, Nat.add_eq, Nat.mul_eq]
        rw [kLimb_add c _ _ hAddLt]
        have h1 := hMul.2 c
        have h2 := ihBound c
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [sumOverM, kSumConv, Nat.add_eq, Nat.mul_eq]
        rw [kLimb_add c _ _ hAddLt]
        apply Nat.add_le_add _ (ihDom c hc)
        rw [hMul.1 c]
        have hfnA : kLimb aHead = coeff (tblRowAt A k') := by funext j; rw [ha0, hEqA j]
        have hfnB : kLimb bHead = coeff (tblRowAt B (m - 1 - (k' + 1))) := by funext j; rw [hb0, hEqB j]
        rw [hfnA, hfnB, ← sumOverC_diag_eq_forward]
        apply sumOverC_mono
        · intro cL hcL
          have hcm : cL ≤ cmaxOf (k' + 1) := by unfold cmaxOf at hc ⊢; omega
          have hd := hDomA (k' + 1) cL (by omega) (by omega) hcm
          simp only [Nat.add_sub_cancel] at hd; exact hd
        · intro cR hcR
          have hcm : cR ≤ cmaxOf (m - (k' + 1)) := by unfold cmaxOf at hc ⊢; omega
          have hd := hDomB (m - (k' + 1)) cR (by omega) (by omega) hcm
          have hidx : m - (k' + 1) - 1 = m - 1 - (k' + 1) := by omega
          rw [hidx] at hd; exact hd

theorem kCheckCombLeSimpleAux_extract :
    ∀ (idx m0 : Nat) (bFull aRest bRest aRevPref : List Nat) (uRest : PolyTbl),
      kCheckCombLeSimpleAux bFull aRest m0 bRest aRevPref uRest = true →
      idx < aRest.length → idx < bRest.length →
      idx < uRest.length ∧
      let m := m0 + idx
      let cap := cmaxOf m + 1
      let am := natGetAt aRest idx
      let bm := natGetAt bRest idx
      let revPref := (aRest.take idx).reverse ++ aRevPref
      let lin := Nat.add (am <<< 288) (bm <<< 288)
      let quad := kSumConv revPref bFull
      checkPackedLePoly cap (Nat.add lin quad) (tblRowAt uRest idx) = true
  | 0, _, _, _ :: _, _ :: _, _, _ :: _, hchk, _, _ => by
      simp only [kCheckCombLeSimpleAux, Bool.and_eq_true, natGetAt, tblRowAt,
                 Nat.add_zero, List.take, List.reverse_nil, List.nil_append] at hchk ⊢
      exact ⟨Nat.zero_lt_succ _, hchk.1⟩
  | 0, _, _, _ :: _, _ :: _, _, [], hchk, _, _ => by simp [kCheckCombLeSimpleAux] at hchk
  | idx + 1, m0, bFull, am :: as_, bm :: bs, aRevPref, _ :: us, hchk, h1, h2 => by
      simp only [kCheckCombLeSimpleAux, Bool.and_eq_true] at hchk
      rcases kCheckCombLeSimpleAux_extract idx (m0 + 1) bFull as_ bs (am :: aRevPref) us hchk.2
        (by simp at h1; omega) (by simp at h2; omega) with ⟨hLen, hExt⟩
      refine ⟨by simp; omega, ?_⟩
      simp only [natGetAt, tblRowAt, List.take, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hm : (m0 + 1) + idx = m0 + (idx + 1) := by omega
      rw [hm] at hExt
      exact hExt
  | _ + 1, _, _, _ :: _, _ :: _, _, [], hchk, _, _ => by simp [kCheckCombLeSimpleAux] at hchk

def singleStep (dL dR : Nat → Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => 0
  | c' + 1 => dL m c' + dR m c'

theorem kCheckCombLeSimple_sound (dL dR : Nat → Nat → Nat) (A B U : PolyTbl)
    (hbA : checkBoundedTbl A = true) (hbB : checkBoundedTbl B = true)
    (hDomA : PolyDom dL A) (hDomB : PolyDom dR B)
    (hChk : kCheckCombLeSimple A B U = true) :
    ∀ m c : Nat, 1 ≤ m → m ≤ 12 → c ≤ cmaxOf m →
      singleStep dL dR m c + sumOverM dL dR m c (m - 1) ≤
        coeff (tblRowAt U (m - 1)) c := by
  intro m c hm1 hm12 hc
  have hLenA : A.length = 12 := by simp [checkBoundedTbl, Bool.and_eq_true, Nat.beq_eq] at hbA; exact hbA.1
  have hLenB : B.length = 12 := by simp [checkBoundedTbl, Bool.and_eq_true, Nat.beq_eq] at hbB; exact hbB.1
  unfold kCheckCombLeSimple at hChk
  have hpLenA : (packTbl A).length = 12 := by rw [packTbl_length, hLenA]
  have hpLenB : (packTbl B).length = 12 := by rw [packTbl_length, hLenB]
  rcases kCheckCombLeSimpleAux_extract (m - 1) 1 (packTbl B) (packTbl A) (packTbl B) [] U hChk
    (by omega) (by omega) with ⟨_, hExt⟩
  dsimp only at hExt
  have hm_eq : 1 + (m - 1) = m := by omega
  rw [hm_eq, List.append_nil] at hExt
  have hLe := checkPackedLePoly_sound (cmaxOf m + 1) _ (tblRowAt U (m - 1)) hExt c (by omega)
  have hRowsA : checkBoundedRows A = true := by simp [checkBoundedTbl, Bool.and_eq_true] at hbA; exact hbA.2
  have hRowsB : checkBoundedRows B = true := by simp [checkBoundedTbl, Bool.and_eq_true] at hbB; exact hbB.2
  have hRowAm := checkBoundedRows_at A (m - 1) hRowsA (by omega)
  have hRowBm := checkBoundedRows_at B (m - 1) hRowsB (by omega)
  rcases kLimb_packPoly _ hRowAm.2 with ⟨hEqAm, hLtAm, _⟩
  rcases kLimb_packPoly _ hRowBm.2 with ⟨hEqBm, hLtBm, _⟩
  let am := natGetAt (packTbl A) (m - 1)
  let bm := natGetAt (packTbl B) (m - 1)
  have ham_eq : am = packPoly (tblRowAt A (m - 1)) := natGetAt_packTbl A (m - 1) (by omega)
  have hbm_eq : bm = packPoly (tblRowAt B (m - 1)) := natGetAt_packTbl B (m - 1) (by omega)
  have hShiftA_lt : ∀ j, kLimb (am <<< 288) j < limbBound := by
    intro j; rw [shift288_eq_mul_kBase, ham_eq]
    cases j with
    | zero => rw [(kLimb_mul_kBase _).1]; exact limbBound_pos
    | succ j' => rw [(kLimb_mul_kBase _).2 j']; exact hLtAm j'
  have hShiftB_lt : ∀ j, kLimb (bm <<< 288) j < limbBound := by
    intro j; rw [shift288_eq_mul_kBase, hbm_eq]
    cases j with
    | zero => rw [(kLimb_mul_kBase _).1]; exact limbBound_pos
    | succ j' => rw [(kLimb_mul_kBase _).2 j']; exact hLtBm j'
  have hLin_add_lt : ∀ j, kLimb (am <<< 288) j + kLimb (bm <<< 288) j < kBase := by
    intro j; have := hShiftA_lt j; have := hShiftB_lt j; have := two_limbBound_lt_kBase; omega
  have htake_len : ((packTbl A).take (m - 1)).length = m - 1 := by rw [List.length_take]; omega
  rcases kSumConv_bound_and_dom (m - 1) (((packTbl A).take (m - 1)).reverse) (packTbl B) A B dL dR m
    hbA hbB hDomA hDomB hm1 hm12 (by omega)
    (by rw [List.length_reverse, htake_len]) (by omega)
    (fun j hj => by
      rw [natGetAt_reverse ((packTbl A).take (m - 1)) j (by omega), htake_len,
          natGetAt_take (packTbl A) (m - 1) (m - 1 - 1 - j) (by omega),
          natGetAt_packTbl A (m - 1 - 1 - j) (by omega)])
    (fun j hj => by
      have hz : (m - 1 - (m - 1)) + j = j := by omega
      rw [hz, natGetAt_packTbl B j (by omega)]) with ⟨hQuadBound, hQuadDom⟩
  let lin := (am <<< 288) + (bm <<< 288)
  let quad := kSumConv (((packTbl A).take (m - 1)).reverse) (packTbl B)
  have hTot_lt : ∀ j, kLimb lin j + kLimb quad j < kBase := by
    intro j
    dsimp only [lin, quad]
    rw [kLimb_add j _ _ hLin_add_lt]
    have h1 := hShiftA_lt j
    have h2 := hShiftB_lt j
    have h3 := hQuadBound j
    have h4 : (m - 1) * (117 * (limbBound * limbBound)) ≤ 11 * (117 * (limbBound * limbBound)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hbud := kConvBudget_lt_kBase
    omega
  simp only [Nat.add_eq] at hLe
  have hLe' : kLimb lin c + kLimb quad c ≤ coeff (tblRowAt U (m - 1)) c := by
    rw [← kLimb_add c lin quad hTot_lt]
    exact hLe
  have hLinDom : singleStep dL dR m c ≤ kLimb lin c := by
    cases c with
    | zero => exact Nat.zero_le _
    | succ c' =>
        simp only [singleStep]
        dsimp only [lin]
        rw [kLimb_add (c' + 1) _ _ hLin_add_lt, shift288_eq_mul_kBase, shift288_eq_mul_kBase, ham_eq, hbm_eq,
            (kLimb_mul_kBase _).2 c', (kLimb_mul_kBase _).2 c', hEqAm c', hEqBm c']
        exact Nat.add_le_add (hDomA m c' hm1 hm12 (by omega)) (hDomB m c' hm1 hm12 (by omega))
  exact Nat.le_trans (Nat.add_le_add hLinDom (hQuadDom c hc)) hLe'

theorem kCheckComb_tree_sound (l r : BinTree) (A B U : PolyTbl)
    (hbA : checkBoundedTbl A = true) (hbB : checkBoundedTbl B = true)
    (hDomA : PolyDom (treeDP l) A) (hDomB : PolyDom (treeDP r) B)
    (hChk : kCheckCombLeSimple A B U = true) :
    PolyDom (treeDP (.node l r)) U := by
  intro m c hm1 hm12 hc
  have h := kCheckCombLeSimple_sound (treeDP l) (treeDP r) A B U hbA hbB hDomA hDomB hChk m c hm1 hm12 hc
  cases c with
  | zero => simpa [treeDP, singleStep] using h
  | succ c' => simpa [treeDP, singleStep] using h

theorem checkPolyLe_sound : ∀ (xs ys : Poly),
    checkPolyLe xs ys = true → ∀ c : Nat, coeff xs c ≤ coeff ys c
  | [], _, _, _ => by simp [coeff]
  | _ :: _, [], h, 0 => by simp only [checkPolyLe, Bool.and_eq_true, Nat.ble_eq] at h; simp [coeff]; omega
  | _ :: xs, [], h, c + 1 => by simp only [checkPolyLe, Bool.and_eq_true] at h; exact checkPolyLe_sound xs [] h.2 c
  | _ :: _, _ :: _, h, 0 => by simp only [checkPolyLe, Bool.and_eq_true, Nat.ble_eq] at h; exact h.1
  | _ :: xs, _ :: ys, h, c + 1 => by simp only [checkPolyLe, Bool.and_eq_true] at h; exact checkPolyLe_sound xs ys h.2 c

theorem checkTblLe_sound : ∀ (A B : PolyTbl),
    checkTblLe A B = true → ∀ idx c : Nat, idx < A.length → coeff (tblRowAt A idx) c ≤ coeff (tblRowAt B idx) c
  | [], _, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _, _ => by simp [checkTblLe] at h
  | r1 :: _, r2 :: _, h, 0, c, _ => by
      simp only [checkTblLe, Bool.and_eq_true] at h
      exact checkPolyLe_sound r1 r2 h.1 c
  | _ :: rs1, _ :: rs2, h, idx + 1, c, hlt => by
      simp only [checkTblLe, Bool.and_eq_true] at h
      exact checkTblLe_sound rs1 rs2 h.2 idx c (by simp at hlt; omega)

theorem checkBoundedList_getTblAt : ∀ (xs : List PolyTbl) (h : Nat),
    checkBoundedList xs = true → h < xs.length → checkBoundedTbl (getTblAt xs h) = true
  | [], _, _, hh => absurd hh (Nat.not_lt_zero _)
  | _ :: _, 0, hb, _ => by simp only [checkBoundedList, Bool.and_eq_true] at hb; exact hb.1
  | _ :: rest, h + 1, hb, hh => by
      simp only [checkBoundedList, Bool.and_eq_true] at hb
      exact checkBoundedList_getTblAt rest h hb.2 (by simp at hh; omega)

theorem certP_bounded (h : Nat) (hh : h ≤ 30) : checkBoundedTbl (getTblAt certPAll h) = true := by
  have hlen : certPAll.length = 31 := rfl
  exact checkBoundedList_getTblAt certPAll h verify_v0_bounded.1 (by omega)

theorem certU_bounded (h : Nat) (hh : h < 30) : checkBoundedTbl (getTblAt certUAll h) = true := by
  have hlen : certUAll.length = 30 := rfl
  exact checkBoundedList_getTblAt certUAll h verify_v0_bounded.2.1 (by omega)

theorem certU_len_12 (h : Nat) (hh : h < 30) : (getTblAt certUAll h).length = 12 := by
  have hb := certU_bounded h hh
  simp only [checkBoundedTbl, Bool.and_eq_true, Nat.beq_eq] at hb
  exact hb.1

theorem certP_step_le (h : Nat) (hh : h < 30) :
    kCheckCombLeSimple (getTblAt certPAll h) (getTblAt certPAll h) (getTblAt certPAll (h + 1)) = true := by
  have c0 := verify_v0_octaves_0_10.1
  have c1 := verify_chunk1_octaves_10_15.1
  have c2 := verify_chunk2_octaves_15_19_and_D19.1
  have c3 := verify_chunk3_octaves_19_23.1
  have c4 := verify_chunk4_octaves_23_27.1
  have c5 := verify_chunk5_octaves_27_30_and_D29.1
  simp only [checkPSteps, Bool.and_eq_true] at c0 c1 c2 c3 c4 c5
  match h with
  | 0 => exact c0.1 | 1 => exact c0.2.1 | 2 => exact c0.2.2.1 | 3 => exact c0.2.2.2.1
  | 4 => exact c0.2.2.2.2.1 | 5 => exact c0.2.2.2.2.2.1 | 6 => exact c0.2.2.2.2.2.2.1
  | 7 => exact c0.2.2.2.2.2.2.2.1 | 8 => exact c0.2.2.2.2.2.2.2.2.1 | 9 => exact c0.2.2.2.2.2.2.2.2.2.1
  | 10 => exact c1.1 | 11 => exact c1.2.1 | 12 => exact c1.2.2.1 | 13 => exact c1.2.2.2.1 | 14 => exact c1.2.2.2.2.1
  | 15 => exact c2.1 | 16 => exact c2.2.1 | 17 => exact c2.2.2.1 | 18 => exact c2.2.2.2.1
  | 19 => exact c3.1 | 20 => exact c3.2.1 | 21 => exact c3.2.2.1 | 22 => exact c3.2.2.2.1
  | 23 => exact c4.1 | 24 => exact c4.2.1 | 25 => exact c4.2.2.1 | 26 => exact c4.2.2.2.1
  | 27 => exact c5.1 | 28 => exact c5.2.1 | 29 => exact c5.2.2.1
  | _ + 30 => omega

theorem certU_step_le (h : Nat) (hh : h < 29) :
    kCheckCombLeSimple (getTblAt certUAll h) (getTblAt certPAll h) (getTblAt certUAll (h + 1)) = true ∧
    kCheckCombLeSimple (getTblAt certUAll h) (getTblAt certPAll (h + 1)) (getTblAt certUAll (h + 1)) = true := by
  have c0 := verify_v0_octaves_0_10.2
  have c1 := verify_chunk1_octaves_10_15.2
  have c2 := verify_chunk2_octaves_15_19_and_D19.2.1
  have c3 := verify_chunk3_octaves_19_23.2
  have c4 := verify_chunk4_octaves_23_27.2
  have c5 := verify_chunk5_octaves_27_30_and_D29.2.1
  simp only [checkUSteps, Bool.and_eq_true] at c0 c1 c2 c3 c4 c5
  match h with
  | 0 => exact c0.1 | 1 => exact c0.2.1 | 2 => exact c0.2.2.1 | 3 => exact c0.2.2.2.1
  | 4 => exact c0.2.2.2.2.1 | 5 => exact c0.2.2.2.2.2.1 | 6 => exact c0.2.2.2.2.2.2.1
  | 7 => exact c0.2.2.2.2.2.2.2.1 | 8 => exact c0.2.2.2.2.2.2.2.2.1 | 9 => exact c0.2.2.2.2.2.2.2.2.2.1
  | 10 => exact c1.1 | 11 => exact c1.2.1 | 12 => exact c1.2.2.1 | 13 => exact c1.2.2.2.1 | 14 => exact c1.2.2.2.2.1
  | 15 => exact c2.1 | 16 => exact c2.2.1 | 17 => exact c2.2.2.1 | 18 => exact c2.2.2.2.1
  | 19 => exact c3.1 | 20 => exact c3.2.1 | 21 => exact c3.2.2.1 | 22 => exact c3.2.2.2.1
  | 23 => exact c4.1 | 24 => exact c4.2.1 | 25 => exact c4.2.2.1 | 26 => exact c4.2.2.2.1
  | 27 => exact c5.1 | 28 => exact c5.2.1
  | _ + 29 => omega

theorem certP_sound : ∀ (h : Nat), h ≤ 30 → PolyDom (treeDP (perfectTree h)) (getTblAt certPAll h)
  | 0, _ => by
      intro m c hm1 hm12 _
      simp only [perfectTree, treeDP, certPAll, getTblAt, certP_0]
      cases hm_eq : (m == 1)
      · simp
      · have : m = 1 := Nat.beq_eq.mp hm_eq
        subst this
        cases c <;> simp [tblRowAt, coeff]
  | h' + 1, hh => by
      exact kCheckComb_tree_sound (perfectTree h') (perfectTree h')
        (getTblAt certPAll h') (getTblAt certPAll h') (getTblAt certPAll (h' + 1))
        (certP_bounded h' (by omega)) (certP_bounded h' (by omega))
        (certP_sound h' (by omega)) (certP_sound h' (by omega))
        (certP_step_le h' (by omega))

theorem certU_sound : ∀ (h : Nat), h < 30 →
    ∀ n : Nat, 2 ^ h ≤ n → n ≤ 2 ^ (h + 1) →
      PolyDom (treeDP (buildHeapOctave h n)) (getTblAt certUAll h)
  | 0, _, n, _, _ => by
      intro m c hm1 hm12 hc
      simp only [buildHeapOctave]
      have hlen0 : certP_0.length = 12 := rfl
      have hlen1 : certP_1.length = 12 := rfl
      by_cases hn1 : n ≤ 1
      · simp only [hn1, ↓reduceIte]
        have hd0 := certP_sound 0 (by omega) m c hm1 hm12 hc
        simp only [perfectTree, certPAll, getTblAt] at hd0
        exact Nat.le_trans hd0 (checkTblLe_sound certP_0 certU_0 verify_v0_bounded.2.2.1 (m - 1) c (by omega))
      · simp only [hn1, ↓reduceIte]
        have hd1 := certP_sound 1 (by omega) m c hm1 hm12 hc
        simp only [perfectTree, certPAll, getTblAt] at hd1
        exact Nat.le_trans hd1 (checkTblLe_sound certP_1 certU_0 verify_v0_bounded.2.2.2 (m - 1) c (by omega))
  | h' + 1, hh, n, hlo, hhi => by
      have hp1 : 2 ^ (h' + 1) = 2 * 2 ^ h' := by rw [Nat.pow_succ]; omega
      have hp2 : 2 ^ (h' + 2) = 4 * 2 ^ h' := by rw [Nat.pow_succ, hp1]; omega
      rcases certU_step_le h' (by omega) with ⟨hStepL, hStepR⟩
      simp only [buildHeapOctave]
      split
      · exact kCheckComb_tree_sound _ _ _ _ _
          (certU_bounded h' (by omega)) (certP_bounded h' (by omega))
          (certU_sound h' (by omega) (n - 2 ^ h') (by omega) (by omega))
          (certP_sound h' (by omega)) hStepL
      · intro m c hm1 hm12 hc
        rw [treeDP_node_comm (perfectTree (h' + 1)) (buildHeapOctave h' (n - 2 ^ (h' + 1))) m c hm1]
        exact kCheckComb_tree_sound _ _ _ _ _
          (certU_bounded h' (by omega)) (certP_bounded (h' + 1) (by omega))
          (certU_sound h' (by omega) (n - 2 ^ (h' + 1)) (by omega) (by omega))
          (certP_sound (h' + 1) (by omega)) hStepR m c hm1 hm12 hc

/-- **4-Way Dyadic Top-Octave Soundness (`h = h0 + 3 ∈ {19, 29}`):**
    Splits `[2^(h0+3), 2^(h0+4)]` into 4 exact dyadic sub-intervals of lengths `4·2^h0, 2·2^h0, 2^h0, 2^h0`. -/
theorem topOctave_4way_sound (h0 : Nat) (hh0 : h0 + 3 < 30) (chk : PolyTbl → Bool)
    (d_hm1_0 d_hm2_0 d_hm2_1 d_hm1_2 d_hm1_3 leaf0 leaf1 leaf2 leaf3 : PolyTbl)
    (hDyad : checkDyadic9
      (getTblAt certUAll h0) (getTblAt certUAll (h0 + 1)) (getTblAt certUAll (h0 + 2))
      (getTblAt certPAll h0) (getTblAt certPAll (h0 + 1)) (getTblAt certPAll (h0 + 2)) (getTblAt certPAll (h0 + 3))
      d_hm1_0 d_hm2_0 d_hm2_1 d_hm1_2 d_hm1_3 leaf0 leaf1 leaf2 leaf3 = true)
    (hC0 : chk leaf0 = true) (hC1 : chk leaf1 = true) (hC2 : chk leaf2 = true) (hC3 : chk leaf3 = true)
    (L : Nat) (hlo : 2 ^ (h0 + 3) ≤ L) (hhi : L ≤ 2 ^ (h0 + 4)) :
    ∃ tbl : PolyTbl, tbl.length = 12 ∧ PolyDom (treeDP (buildHeapOctave (h0 + 3) L)) tbl ∧ chk tbl = true := by
  simp only [checkDyadic9, checkBoundedList, Bool.and_eq_true] at hDyad
  rcases hDyad with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bd1, bd2, bd3, bd4, bd5, bl0, bl1, bl2, bl3, _⟩,
    s_hm1_0⟩, s_hm2_0⟩, s_hm2_1⟩, s_hm1_2⟩, s_hm1_3⟩, s_l0⟩, s_l1⟩, s_l2⟩, s_l3⟩
  have hp1 : 2 ^ (h0 + 1) = 2 * 2 ^ h0 := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (h0 + 2) = 4 * 2 ^ h0 := by rw [Nat.pow_succ, hp1]; omega
  have hp3 : 2 ^ (h0 + 3) = 8 * 2 ^ h0 := by rw [Nat.pow_succ, hp2]; omega
  have hp4 : 2 ^ (h0 + 4) = 16 * 2 ^ h0 := by rw [Nat.pow_succ, hp3]; omega
  have hlen_of_bd : ∀ t : PolyTbl, checkBoundedTbl t = true → t.length = 12 := by
    intro t ht; simp only [checkBoundedTbl, Bool.and_eq_true, Nat.beq_eq] at ht; exact ht.1
  by_cases h12 : L ≤ 2 ^ (h0 + 3) + 2 ^ (h0 + 2)
  · -- Sub-interval 0: `[8·2^h0, 12·2^h0]` -> `leaf0`
    refine ⟨leaf0, hlen_of_bd _ bl0, ?_, hC0⟩
    rw [show h0 + 3 = (h0 + 2) + 1 by omega]
    simp only [buildHeapOctave, h12, ↓reduceIte]
    exact kCheckComb_tree_sound _ _ _ _ _
      (certU_bounded (h0 + 2) (by omega)) (certP_bounded (h0 + 2) (by omega))
      (certU_sound (h0 + 2) (by omega) (L - 2 ^ (h0 + 2)) (by omega) (by omega))
      (certP_sound (h0 + 2) (by omega)) s_l0
  · -- `L > 12·2^h0`: first step at `h0 + 3` takes the `else` branch!
    by_cases h14 : L ≤ 2 ^ (h0 + 3) + 6 * 2 ^ h0
    · -- Sub-interval 1: `(12·2^h0, 14·2^h0]` -> `leaf1`
      refine ⟨leaf1, hlen_of_bd _ bl1, ?_, hC1⟩
      intro m c hm1 hm12 hc
      rw [show h0 + 3 = (h0 + 2) + 1 by omega]
      simp only [buildHeapOctave, h12, ↓reduceIte]
      rw [treeDP_node_comm (perfectTree (h0 + 3)) _ m c hm1]
      have hsub1 : L - 2 ^ (h0 + 3) ≤ 2 ^ (h0 + 2) + 2 ^ (h0 + 1) := by omega
      have hDom_sub1 : PolyDom (treeDP (buildHeapOctave (h0 + 2) (L - 2 ^ (h0 + 3)))) d_hm1_0 := by
        rw [show h0 + 2 = (h0 + 1) + 1 by omega]
        simp only [buildHeapOctave, hsub1, ↓reduceIte]
        exact kCheckComb_tree_sound _ _ _ _ _
          (certU_bounded (h0 + 1) (by omega)) (certP_bounded (h0 + 1) (by omega))
          (certU_sound (h0 + 1) (by omega) (L - 2 ^ (h0 + 3) - 2 ^ (h0 + 1)) (by omega) (by omega))
          (certP_sound (h0 + 1) (by omega)) s_hm1_0
      exact kCheckComb_tree_sound _ _ _ _ _ bd1 (certP_bounded (h0 + 3) (by omega))
        hDom_sub1 (certP_sound (h0 + 3) (by omega)) s_l1 m c hm1 hm12 hc
    · -- `L > 14·2^h0`: second step at `h0 + 2` ALSO takes the `else` branch!
      have hn1_gt : ¬ (L - 2 ^ (h0 + 3) ≤ 2 ^ (h0 + 2) + 2 ^ (h0 + 1)) := by omega
      by_cases h15 : L ≤ 2 ^ (h0 + 3) + 7 * 2 ^ h0
      · -- Sub-interval 2: `(14·2^h0, 15·2^h0]` -> `leaf2`
        refine ⟨leaf2, hlen_of_bd _ bl2, ?_, hC2⟩
        intro m c hm1 hm12 hc
        rw [show h0 + 3 = (h0 + 2) + 1 by omega]
        simp only [buildHeapOctave, h12, ↓reduceIte]
        rw [treeDP_node_comm (perfectTree (h0 + 3)) _ m c hm1]
        have hn2_le : L - 2 ^ (h0 + 3) - 2 ^ (h0 + 2) ≤ 2 ^ (h0 + 1) + 2 ^ h0 := by omega
        have hDom_sub2 : PolyDom (treeDP (buildHeapOctave (h0 + 1) (L - 2 ^ (h0 + 3) - 2 ^ (h0 + 2)))) d_hm2_0 := by
          simp only [buildHeapOctave, hn2_le, ↓reduceIte]
          exact kCheckComb_tree_sound _ _ _ _ _
            (certU_bounded h0 (by omega)) (certP_bounded h0 (by omega))
            (certU_sound h0 (by omega) (L - 2 ^ (h0 + 3) - 2 ^ (h0 + 2) - 2 ^ h0) (by omega) (by omega))
            (certP_sound h0 (by omega)) s_hm2_0
        have hDom_sub1 : PolyDom (treeDP (buildHeapOctave (h0 + 2) (L - 2 ^ (h0 + 3)))) d_hm1_2 := by
          intro m' c' hm1' hm12' hc'
          rw [show h0 + 2 = (h0 + 1) + 1 by omega]
          simp only [buildHeapOctave, hn1_gt, ↓reduceIte]
          rw [treeDP_node_comm (perfectTree (h0 + 2)) _ m' c' hm1']
          exact kCheckComb_tree_sound _ _ _ _ _ bd2 (certP_bounded (h0 + 2) (by omega))
            hDom_sub2 (certP_sound (h0 + 2) (by omega)) s_hm1_2 m' c' hm1' hm12' hc'
        exact kCheckComb_tree_sound _ _ _ _ _ bd4 (certP_bounded (h0 + 3) (by omega))
          hDom_sub1 (certP_sound (h0 + 3) (by omega)) s_l2 m c hm1 hm12 hc
      · -- Sub-interval 3: `(15·2^h0, 16·2^h0]` -> `leaf3`
        refine ⟨leaf3, hlen_of_bd _ bl3, ?_, hC3⟩
        intro m c hm1 hm12 hc
        rw [show h0 + 3 = (h0 + 2) + 1 by omega]
        simp only [buildHeapOctave, h12, ↓reduceIte]
        rw [treeDP_node_comm (perfectTree (h0 + 3)) _ m c hm1]
        have hn2_gt : ¬ (L - 2 ^ (h0 + 3) - 2 ^ (h0 + 2) ≤ 2 ^ (h0 + 1) + 2 ^ h0) := by omega
        have hDom_sub2 : PolyDom (treeDP (buildHeapOctave (h0 + 1) (L - 2 ^ (h0 + 3) - 2 ^ (h0 + 2)))) d_hm2_1 := by
          intro m' c' hm1' hm12' hc'
          simp only [buildHeapOctave, hn2_gt, ↓reduceIte]
          rw [treeDP_node_comm (perfectTree (h0 + 1)) _ m' c' hm1']
          exact kCheckComb_tree_sound _ _ _ _ _
            (certU_bounded h0 (by omega)) (certP_bounded (h0 + 1) (by omega))
            (certU_sound h0 (by omega) (L - 2 ^ (h0 + 3) - 2 ^ (h0 + 2) - 2 ^ (h0 + 1)) (by omega) (by omega))
            (certP_sound (h0 + 1) (by omega)) s_hm2_1 m' c' hm1' hm12' hc'
        have hDom_sub1 : PolyDom (treeDP (buildHeapOctave (h0 + 2) (L - 2 ^ (h0 + 3)))) d_hm1_3 := by
          intro m' c' hm1' hm12' hc'
          rw [show h0 + 2 = (h0 + 1) + 1 by omega]
          simp only [buildHeapOctave, hn1_gt, ↓reduceIte]
          rw [treeDP_node_comm (perfectTree (h0 + 2)) _ m' c' hm1']
          exact kCheckComb_tree_sound _ _ _ _ _ bd3 (certP_bounded (h0 + 2) (by omega))
            hDom_sub2 (certP_sound (h0 + 2) (by omega)) s_hm1_3 m' c' hm1' hm12' hc'
        exact kCheckComb_tree_sound _ _ _ _ _ bd5 (certP_bounded (h0 + 3) (by omega))
          hDom_sub1 (certP_sound (h0 + 3) (by omega)) s_l3 m c hm1 hm12 hc

/-! ## Section 4: Fixed-Point `2^80` Chernoff Tail (`13 ≤ τ ≤ 36`) at `z = 2/5` -/

def phi25Sum (d : Nat → Nat) (D : Nat) : Nat → Nat
  | 0 => d 0 * (5 ^ D)
  | c + 1 => phi25Sum d D c + d (c + 1) * (2 ^ (c + 1)) * (5 ^ (D - (c + 1)))

def phi25 (H : Nat) (t : BinTree) (m : Nat) : Nat :=
  phi25Sum (treeDP t m) (m * H) (m * H)

def FPDom (t : BinTree) (W : FPTbl) : Prop :=
  ∀ H m : Nat, treeHeight t ≤ H → 1 ≤ m → m ≤ 36 →
    pow2_80 * phi25 H t m ≤ (5 ^ (m * H)) * fpGetAt W (m - 1)

theorem phi25Sum_scale_5 (d : Nat → Nat) (D extra : Nat) :
    ∀ k : Nat, k ≤ D → (5 ^ extra) * phi25Sum d D k = phi25Sum d (D + extra) k
  | 0, _ => by
      simp only [phi25Sum]
      rw [Nat.mul_comm (5 ^ extra), Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm D extra]
  | k' + 1, hk => by
      simp only [phi25Sum, Nat.mul_add]
      rw [phi25Sum_scale_5 d D extra k' (by omega)]
      congr 1
      have hsub : D + extra - (k' + 1) = (D - (k' + 1)) + extra := by omega
      rw [hsub, Nat.pow_add 5 (D - (k' + 1)) extra]
      have hmul (a b c : Nat) : a * (b * c) = b * (c * a) := by
        rw [← Nat.mul_assoc a b c, Nat.mul_comm a b, Nat.mul_assoc b a c, Nat.mul_comm a c]
      exact hmul (5 ^ extra) (d (k' + 1) * 2 ^ (k' + 1)) (5 ^ (D - (k' + 1)))

theorem phi25Sum_extend_zero (d : Nat → Nat) (D : Nat)
    (hzero : ∀ c, D < c → d c = 0) :
    ∀ k : Nat, D ≤ k → phi25Sum d k k = (5 ^ (k - D)) * phi25Sum d D D
  | 0, hk => by
      have hD0 : D = 0 := by omega
      simp [hD0]
  | k' + 1, hk => by
      by_cases heq : k' + 1 = D
      · rw [heq]; simp
      · have hd_le : D ≤ k' := by omega
        simp only [phi25Sum]
        rw [hzero (k' + 1) (by omega), Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
        have hstep : phi25Sum d (k' + 1) k' = (5 ^ 1) * phi25Sum d k' k' :=
          (phi25Sum_scale_5 d k' 1 k' (Nat.le_refl k')).symm
        rw [hstep, phi25Sum_extend_zero d D hzero k' hd_le, ← Nat.mul_assoc, ← Nat.pow_add]
        have hexp : 1 + (k' - D) = k' + 1 - D := by omega
        rw [hexp]

theorem phi25Sum_shift1 (d : Nat → Nat) (D : Nat) :
    phi25Sum (fun c => match c with | 0 => 0 | c' + 1 => d c') (D + 1) (D + 1) =
      2 * phi25Sum d D D := by
  have hrec : ∀ k : Nat, k ≤ D →
      phi25Sum (fun c => match c with | 0 => 0 | c' + 1 => d c') (D + 1) (k + 1) =
      2 * phi25Sum d D k := by
    intro k hk; induction k with
    | zero =>
        simp only [phi25Sum, Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel]
        rw [Nat.pow_one, Nat.mul_assoc (d 0) 2 (5 ^ D), Nat.mul_left_comm (d 0) 2 (5 ^ D)]
    | succ k' ih =>
        change phi25Sum (fun c => match c with | 0 => 0 | c' + 1 => d c') (D + 1) (k' + 1) +
            d (k' + 1) * (2 ^ (k' + 2)) * (5 ^ (D + 1 - (k' + 2))) =
          2 * (phi25Sum d D k' + d (k' + 1) * (2 ^ (k' + 1)) * (5 ^ (D - (k' + 1))))
        rw [ih (by omega), Nat.mul_add]
        congr 1
        have hsub : D + 1 - (k' + 2) = D - (k' + 1) := by omega
        rw [hsub, Nat.pow_succ 2 (k' + 1)]
        have ha : d (k' + 1) * (2 ^ (k' + 1) * 2) = 2 * (d (k' + 1) * 2 ^ (k' + 1)) := by
          rw [Nat.mul_comm (2 ^ (k' + 1)) 2, ← Nat.mul_assoc, Nat.mul_comm (d (k' + 1)) 2, Nat.mul_assoc]
        rw [ha, Nat.mul_assoc]
  exact hrec D (Nat.le_refl D)

theorem phi25Sum_add (d1 d2 : Nat → Nat) (D : Nat) :
    ∀ k : Nat, phi25Sum (fun c => d1 c + d2 c) D k = phi25Sum d1 D k + phi25Sum d2 D k
  | 0 => by simp [phi25Sum, Nat.add_mul]
  | k' + 1 => by
      simp only [phi25Sum, phi25Sum_add d1 d2 D k']
      have hd : (d1 (k' + 1) + d2 (k' + 1)) * 2 ^ (k' + 1) * 5 ^ (D - (k' + 1)) =
          d1 (k' + 1) * 2 ^ (k' + 1) * 5 ^ (D - (k' + 1)) +
          d2 (k' + 1) * 2 ^ (k' + 1) * 5 ^ (D - (k' + 1)) := by
        rw [Nat.add_mul, Nat.add_mul]
      rw [hd]; omega

theorem phi25Sum_cauchy_prod :
    ∀ (D1 : Nat) (f g : Nat → Nat) (D2 : Nat),
      (∀ c, D1 < c → f c = 0) →
      (∀ c, D2 < c → g c = 0) →
      phi25Sum (fun c => sumOverC f g c c) (D1 + D2) (D1 + D2) =
        phi25Sum f D1 D1 * phi25Sum g D2 D2
  | 0, f, g, D2, hf0, _ => by
      simp only [Nat.zero_add, phi25Sum, Nat.pow_zero, Nat.mul_one]
      have hcongr : ∀ k : Nat, k ≤ D2 →
          phi25Sum (fun c => sumOverC f g c c) D2 k = f 0 * phi25Sum g D2 k := by
        intro k hk; induction k with
        | zero => simp [phi25Sum, sumOverC, Nat.mul_assoc]
        | succ k' ih =>
            simp only [phi25Sum]
            rw [ih (by omega), Nat.mul_add]
            congr 1
            have hsc : ∀ j : Nat, sumOverC f g j (k' + 1) = f 0 * g (k' + 1) := by
              intro j; induction j with
              | zero => rfl
              | succ j' ihj =>
                  simp only [sumOverC, hf0 (j' + 1) (by omega), Nat.zero_mul, Nat.zero_add, ihj]
            rw [hsc (k' + 1), Nat.mul_assoc (f 0), Nat.mul_assoc (f 0)]
      exact hcongr D2 (Nat.le_refl D2)
  | D1' + 1, f, g, D2, hf0, hg0 => by
      let fInit : Nat → Nat := fun c => if c ≤ D1' then f c else 0
      let fLast : Nat → Nat := fun c => if c = D1' + 1 then f (D1' + 1) else 0
      have hf_split : ∀ c, f c = fInit c + fLast c := by
        intro c; dsimp only [fInit, fLast]
        by_cases h1 : c ≤ D1'
        · have h2 : c ≠ D1' + 1 := by omega
          simp [h1, h2]
        · by_cases h2 : c = D1' + 1
          · subst h2; simp [h1]
          · simp [h1, h2, hf0 c (by omega)]
      have hsc_split : ∀ c, sumOverC f g c c = sumOverC fInit g c c + sumOverC fLast g c c := by
        intro c
        have haux : ∀ k, sumOverC f g k c = sumOverC fInit g k c + sumOverC fLast g k c := by
          intro k; induction k with
          | zero => simp [sumOverC, hf_split 0, Nat.add_mul]
          | succ k' ih => simp only [sumOverC, hf_split (k' + 1), Nat.add_mul, ih]; omega
        exact haux c
      have hphi_congr : ∀ (u v : Nat → Nat) (D k : Nat), (∀ c, u c = v c) → phi25Sum u D k = phi25Sum v D k := by
        intro u v D k huv; induction k with
        | zero => simp [phi25Sum, huv 0]
        | succ k' ih => simp [phi25Sum, huv (k' + 1), ih]
      rw [hphi_congr _ _ _ _ hsc_split, phi25Sum_add]
      have hInit_zero : ∀ c, D1' + D2 < c → sumOverC fInit g c c = 0 := by
        intro c hc
        have haux : ∀ k, k ≤ c → sumOverC fInit g k c = 0 := by
          intro k hk; induction k with
          | zero =>
              simp only [sumOverC, fInit, Nat.zero_le, ↓reduceIte]
              rw [hg0 c (by omega), Nat.mul_zero]
          | succ k' ih =>
              simp only [sumOverC, ih (by omega), Nat.add_zero, fInit]
              by_cases hle : k' + 1 ≤ D1'
              · simp only [hle, ↓reduceIte]; rw [hg0 (c - (k' + 1)) (by omega), Nat.mul_zero]
              · simp [hle]
        exact haux c (Nat.le_refl c)
      have hext1 : phi25Sum (fun c => sumOverC fInit g c c) (D1' + 1 + D2) (D1' + 1 + D2) =
          5 * phi25Sum (fun c => sumOverC fInit g c c) (D1' + D2) (D1' + D2) := by
        have h := phi25Sum_extend_zero (fun c => sumOverC fInit g c c) (D1' + D2) hInit_zero
          (D1' + 1 + D2) (by omega)
        have hexp : D1' + 1 + D2 - (D1' + D2) = 1 := by omega
        rw [hexp, Nat.pow_one] at h; exact h
      rw [hext1, phi25Sum_cauchy_prod D1' fInit g D2
          (fun c hc => by
            dsimp only [fInit]
            have hnc : ¬(c ≤ D1') := by omega
            simp [hnc]) hg0]
      have hfInit_eq : phi25Sum f (D1' + 1) D1' = 5 * phi25Sum fInit D1' D1' := by
        have hsc5 : 5 * phi25Sum fInit D1' D1' = phi25Sum fInit (D1' + 1) D1' := by
          simpa using phi25Sum_scale_5 fInit D1' 1 D1' (Nat.le_refl D1')
        rw [hsc5]
        have haux : ∀ k, k ≤ D1' → phi25Sum f (D1' + 1) k = phi25Sum fInit (D1' + 1) k := by
          intro k hk; induction k with
          | zero => simp [phi25Sum, fInit]
          | succ k' ih => simp only [phi25Sum, ih (by omega), fInit, hk, ↓reduceIte]
        exact haux D1' (Nat.le_refl D1')
      have hLast_eval : phi25Sum (fun c => sumOverC fLast g c c) (D1' + 1 + D2) (D1' + 1 + D2) =
          (f (D1' + 1) * 2 ^ (D1' + 1)) * phi25Sum g D2 D2 := by
        have hsc_last : ∀ c, sumOverC fLast g c c =
            if D1' + 1 ≤ c then f (D1' + 1) * g (c - (D1' + 1)) else 0 := by
          intro c
          by_cases hge : D1' + 1 ≤ c
          · simp only [hge, ↓reduceIte]
            have haux : ∀ k, D1' + 1 ≤ k → k ≤ c → sumOverC fLast g k c = f (D1' + 1) * g (c - (D1' + 1)) := by
              intro k hk1 hk2; induction k with
              | zero => omega
              | succ k' ih =>
                  by_cases heq : k' + 1 = D1' + 1
                  · rw [heq]; simp only [sumOverC, fLast, ↓reduceIte]
                    have hz : ∀ j, j ≤ D1' → sumOverC fLast g j c = 0 := by
                      intro j hj; induction j with
                      | zero => simp [sumOverC, fLast]
                      | succ j' ihj =>
                          have hne' : j' ≠ D1' := by omega
                          simp [sumOverC, fLast, hne', ihj (by omega)]
                    rw [hz D1' (Nat.le_refl D1'), Nat.add_zero]
                  · simp only [sumOverC, fLast, heq, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
                    exact ih (by omega) (by omega)
            exact haux c hge (Nat.le_refl c)
          · simp only [hge, ↓reduceIte]
            have haux : ∀ k, k ≤ c → sumOverC fLast g k c = 0 := by
              intro k hk; induction k with
              | zero => simp [sumOverC, fLast]
              | succ k' ih =>
                  have hne' : k' ≠ D1' := by omega
                  simp [sumOverC, fLast, hne', ih (by omega)]
            exact haux c (Nat.le_refl c)
        rw [hphi_congr _ _ _ _ hsc_last]
        have ht_rec : ∀ t : Nat, t ≤ D2 →
            phi25Sum (fun c => if D1' + 1 ≤ c then f (D1' + 1) * g (c - (D1' + 1)) else 0)
              (D1' + 1 + D2) (D1' + 1 + t) =
            (f (D1' + 1) * 2 ^ (D1' + 1)) * phi25Sum g D2 t := by
          intro t ht; induction t with
          | zero =>
              have hzero_pref : ∀ r : Nat, r ≤ D1' →
                  phi25Sum (fun c => if D1' + 1 ≤ c then f (D1' + 1) * g (c - (D1' + 1)) else 0)
                    (D1' + 1 + D2) r = 0 := by
                intro r hr; induction r with
                | zero => simp [phi25Sum]
                | succ r' ihr =>
                    have hlt : ¬(D1' + 1 ≤ r' + 1) := by omega
                    simp [phi25Sum, hlt, ihr (by omega)]
              rw [Nat.add_zero]
              simp only [phi25Sum, hzero_pref D1' (Nat.le_refl D1'), Nat.zero_add,
                         Nat.le_refl, ↓reduceIte, Nat.sub_self]
              have hsub : D1' + 1 + D2 - (D1' + 1) = D2 := by omega
              rw [hsub]
              have hcomm : f (D1' + 1) * g 0 * 2 ^ (D1' + 1) = f (D1' + 1) * 2 ^ (D1' + 1) * g 0 := by
                rw [Nat.mul_assoc, Nat.mul_comm (g 0), ← Nat.mul_assoc]
              rw [hcomm, Nat.mul_assoc]
          | succ t' iht =>
              have hidx : D1' + 1 + (t' + 1) = (D1' + 1 + t') + 1 := by omega
              rw [hidx]
              simp only [phi25Sum]
              rw [iht (by omega)]
              have hge : D1' + 1 ≤ (D1' + 1 + t') + 1 := by omega
              have hsub1 : (D1' + 1 + t') + 1 - (D1' + 1) = t' + 1 := by omega
              have hsub2 : D1' + 1 + D2 - ((D1' + 1 + t') + 1) = D2 - (t' + 1) := by omega
              simp only [hge, ↓reduceIte, hsub1, hsub2, Nat.mul_add]
              congr 1
              have hexp_eq : (D1' + 1 + t') + 1 = (D1' + 1) + (t' + 1) := by omega
              rw [hexp_eq, Nat.pow_add 2 (D1' + 1) (t' + 1)]
              have hmul_rearr (a b p q r : Nat) : a * b * (p * q) * r = (a * p) * (b * q * r) := by
                have h1 : a * b * (p * q) = (a * p) * (b * q) := by
                  rw [Nat.mul_assoc a b (p * q), ← Nat.mul_assoc b p q,
                      Nat.mul_comm b p, Nat.mul_assoc p b q, ← Nat.mul_assoc a p (b * q)]
                rw [h1, Nat.mul_assoc]
              exact hmul_rearr _ _ _ _ _
        exact ht_rec D2 (Nat.le_refl D2)
      rw [hLast_eval, ← Nat.mul_assoc 5, ← hfInit_eq, ← Nat.add_mul]
      simp only [phi25Sum, Nat.sub_self, Nat.pow_zero, Nat.mul_one]

def sumPhiPairs (H : Nat) (l r : BinTree) (m : Nat) : Nat → Nat
  | 0 => 0
  | k' + 1 => phi25 H l (k' + 1) * phi25 H r (m - (k' + 1)) + sumPhiPairs H l r m k'

theorem phi25_node_recurrence (H : Nat) (l r : BinTree) (m : Nat)
    (hl : treeHeight l ≤ H) (hr : treeHeight r ≤ H) (hm : 1 ≤ m) :
    phi25 (H + 1) (.node l r) m =
      2 * (5 ^ (m - 1)) * (phi25 H l m + phi25 H r m) +
      (5 ^ m) * sumPhiPairs H l r m (m - 1) := by
  unfold phi25
  have hD : m * (H + 1) = m * H + m := Nat.mul_add_one m H
  let singleL : Nat → Nat := fun c => match c with | 0 => 0 | c' + 1 => treeDP l m c'
  let singleR : Nat → Nat := fun c => match c with | 0 => 0 | c' + 1 => treeDP r m c'
  let mid : Nat → Nat := fun c => sumOverM (treeDP l) (treeDP r) m c (m - 1)
  have hcongr : ∀ (u v : Nat → Nat) (D k : Nat), (∀ c, u c = v c) → phi25Sum u D k = phi25Sum v D k := by
    intro u v D k huv; induction k with
    | zero => simp [phi25Sum, huv 0]
    | succ k' ih => simp [phi25Sum, huv (k' + 1), ih]
  have hdp_eq : ∀ c, treeDP (.node l r) m c = (singleL c + singleR c) + mid c := by
    intro c; cases c <;> simp [treeDP, singleL, singleR, mid]
  rw [hcongr _ _ _ _ hdp_eq, phi25Sum_add, phi25Sum_add]
  have hsingle_eval : ∀ (sub : BinTree), treeHeight sub ≤ H →
      phi25Sum (fun c => match c with | 0 => 0 | c' + 1 => treeDP sub m c') (m * (H + 1)) (m * (H + 1)) =
      2 * (5 ^ (m - 1)) * phi25Sum (treeDP sub m) (m * H) (m * H) := by
    intro sub hsub
    have hz : ∀ c, m * H + 1 < c → (match c with | 0 => 0 | c' + 1 => treeDP sub m c') = 0 := by
      intro c hc; cases c with
      | zero => omega
      | succ c' =>
          exact treeDP_eq_zero_of_gt_height sub m c' hm (by
            have := Nat.mul_le_mul_left m hsub; omega)
    rw [phi25Sum_extend_zero _ (m * H + 1) hz (m * (H + 1)) (by rw [hD]; omega),
        phi25Sum_shift1 (treeDP sub m) (m * H)]
    have hexp : m * (H + 1) - (m * H + 1) = m - 1 := by rw [hD]; omega
    rw [hexp, ← Nat.mul_assoc, Nat.mul_comm (5 ^ (m - 1)) 2]
  have hmid_eval : ∀ k : Nat, k < m →
      phi25Sum (fun c => sumOverM (treeDP l) (treeDP r) m c k) (m * (H + 1)) (m * (H + 1)) =
      (5 ^ m) * sumPhiPairs H l r m k := by
    intro k hk; induction k with
    | zero =>
        simp only [sumOverM, sumPhiPairs, Nat.mul_zero]
        have hz : ∀ j, phi25Sum (fun _ => 0) (m * (H + 1)) j = 0 := by
          intro j; induction j with
          | zero => simp [phi25Sum]
          | succ _ ih => simp [phi25Sum, ih]
        exact hz _
    | succ k' ih =>
        simp only [sumOverM, phi25Sum_add, sumPhiPairs]
        rw [ih (by omega), Nat.mul_add (5 ^ m)]
        congr 1
        have hD_pair : (k' + 1) * H + (m - (k' + 1)) * H = m * H := by
          rw [← Nat.add_mul]
          have : (k' + 1) + (m - (k' + 1)) = m := by omega
          rw [this]
        have hz_pair : ∀ c, m * H < c →
            sumOverC (treeDP l (k' + 1)) (treeDP r (m - (k' + 1))) c c = 0 := by
          intro c hc
          have haux : ∀ j, j ≤ c → sumOverC (treeDP l (k' + 1)) (treeDP r (m - (k' + 1))) j c = 0 := by
            intro j hj; induction j with
            | zero =>
                simp only [sumOverC]
                have hzR := treeDP_eq_zero_of_gt_height r (m - (k' + 1)) c (by omega) (by
                  have h1 := Nat.mul_le_mul_left (m - (k' + 1)) hr
                  have h2 : (m - (k' + 1)) * H ≤ m * H := Nat.mul_le_mul_right H (by omega)
                  omega)
                rw [hzR, Nat.mul_zero]
            | succ j' ihj =>
                simp only [sumOverC, ihj (by omega), Nat.add_zero]
                by_cases hjL : (k' + 1) * H < j' + 1
                · rw [treeDP_eq_zero_of_gt_height l (k' + 1) (j' + 1) (by omega) (by
                    have := Nat.mul_le_mul_left (k' + 1) hl; omega), Nat.zero_mul]
                · rw [treeDP_eq_zero_of_gt_height r (m - (k' + 1)) (c - (j' + 1)) (by omega) (by
                    have := Nat.mul_le_mul_left (m - (k' + 1)) hr; omega), Nat.mul_zero]
          exact haux c (Nat.le_refl c)
        rw [phi25Sum_extend_zero _ (m * H) hz_pair (m * (H + 1)) (by rw [hD]; omega)]
        have hexp : m * (H + 1) - m * H = m := by rw [hD]; omega
        rw [hexp, ← hD_pair, phi25Sum_cauchy_prod ((k' + 1) * H) (treeDP l (k' + 1)) (treeDP r (m - (k' + 1))) ((m - (k' + 1)) * H)
            (fun c hc => treeDP_eq_zero_of_gt_height l (k' + 1) c (by omega) (by have := Nat.mul_le_mul_left (k' + 1) hl; omega))
            (fun c hc => treeDP_eq_zero_of_gt_height r (m - (k' + 1)) c (by omega) (by have := Nat.mul_le_mul_left (m - (k' + 1)) hr; omega))]
        rfl
  rw [hsingle_eval l hl, hsingle_eval r hr, hmid_eval (m - 1) (by omega), ← Nat.mul_add]

theorem fpGetAt_append_left : ∀ (xs ys : List Nat) (j : Nat),
    j < xs.length → fpGetAt (xs ++ ys) j = fpGetAt xs j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, j + 1, h => fpGetAt_append_left xs ys j (by simp at h; omega)

theorem fpGetAt_take : ∀ (xs : List Nat) (k j : Nat),
    j < k → fpGetAt (xs.take k) j = fpGetAt xs j
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | [], _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: xs, k + 1, j + 1, h => fpGetAt_take xs k j (by omega)

theorem fpGetAt_reverse : ∀ (xs : List Nat) (j : Nat),
    j < xs.length → fpGetAt xs.reverse j = fpGetAt xs (xs.length - 1 - j)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, j, h => by
      simp only [List.reverse_cons]
      by_cases hj : j < xs.length
      · rw [fpGetAt_append_left xs.reverse [x] j (by simp [hj]), fpGetAt_reverse xs j hj]
        simp only [List.length_cons]
        have hg : xs.length + 1 - 1 - j = (xs.length - 1 - j) + 1 := by omega
        rw [hg]; rfl
      · have hj_eq : j = xs.length := by simp at h; omega
        subst hj_eq
        let rec hexact (ys : List Nat) (v : Nat) : fpGetAt (ys ++ [v]) ys.length = v :=
          match ys with
          | [] => rfl
          | _ :: ys' => hexact ys' v
        rw [List.length_reverse.symm, hexact xs.reverse x]
        simp [fpGetAt]

theorem fpCombAux_length : ∀ (bFull aRest bRest aRevPref : List Nat),
    aRest.length = bRest.length → (fpCombAux bFull aRest bRest aRevPref).length = aRest.length
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h
  | bFull, am :: as_, _ :: bs, aRevPref, h => by
      simp only [fpCombAux, List.length_cons] at h ⊢
      exact congrArg (· + 1) (fpCombAux_length bFull as_ bs (am :: aRevPref) (by omega))

theorem fpGetAt_fpCombAux : ∀ (idx : Nat) (bFull aRest bRest aRevPref : List Nat),
    idx < aRest.length → idx < bRest.length →
    fpGetAt (fpCombAux bFull aRest bRest aRevPref) idx =
      let am := fpGetAt aRest idx
      let bm := fpGetAt bRest idx
      let revPref := (aRest.take idx).reverse ++ aRevPref
      let lin := (2 * (am + bm) + 4) / 5
      let sp := fpDot revPref bFull
      let quad := (sp + pow2_80 - 1) / pow2_80
      lin + quad
  | 0, _, _ :: _, _ :: _, _, _, _ => by simp [fpCombAux, fpGetAt]
  | idx + 1, bFull, am :: as_, _ :: bs, aRevPref, h1, h2 => by
      simp only [fpCombAux, fpGetAt] at h1 h2 ⊢
      rw [fpGetAt_fpCombAux idx bFull as_ bs (am :: aRevPref) (by simp at h1; omega) (by simp at h2; omega)]
      simp only [List.take, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem fpGetAt_fpMaxTbl : ∀ (A B : FPTbl) (idx : Nat),
    A.length = B.length →
    fpGetAt A idx ≤ fpGetAt (fpMaxTbl A B) idx ∧ fpGetAt B idx ≤ fpGetAt (fpMaxTbl A B) idx
  | [], [], _, _ => by simp [fpMaxTbl, fpGetAt]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: _, b :: _, 0, _ => by
      simp only [fpMaxTbl, fpGetAt]
      by_cases h : a ≤ b
      · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
        simp [hb, h]
      · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun z => h (Nat.ble_eq.mp z))
        simp [hb]; omega
  | _ :: as_, _ :: bs, idx + 1, h =>
      fpGetAt_fpMaxTbl as_ bs idx (by simp at h; omega)

theorem sumPhiPairs_le_fpDot :
    ∀ (k : Nat) (aList bList : List Nat) (A B : FPTbl) (H : Nat) (l r : BinTree) (m : Nat),
      FPDom l A → FPDom r B →
      treeHeight l ≤ H → treeHeight r ≤ H →
      1 ≤ m → m ≤ 36 → k < m →
      aList.length = k → k ≤ bList.length →
      (∀ j, j < k → fpGetAt aList j = fpGetAt A (k - 1 - j)) →
      (∀ j, j < k → fpGetAt bList j = fpGetAt B ((m - 1 - k) + j)) →
      pow2_80 * pow2_80 * sumPhiPairs H l r m k ≤ (5 ^ (m * H)) * fpDot aList bList
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [sumPhiPairs]
  | k' + 1, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, haLen, _, _, _ => by simp at haLen
  | k' + 1, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbLen, _, _ => by simp at hbLen
  | k' + 1, aHead :: aTail, bHead :: bTail, A, B, H, l, r, m,
      hA, hB, hl, hr, hm1, hm36, hkm, haLen, hbLen, haEq, hbEq => by
      simp only [sumPhiPairs, fpDot, Nat.mul_add]
      have ha0 : aHead = fpGetAt A k' := by
        have h := haEq 0 (by omega); simp [fpGetAt] at h; exact h
      have hb0 : bHead = fpGetAt B (m - 1 - (k' + 1)) := by
        have h := hbEq 0 (by omega); simp [fpGetAt] at h; exact h
      have hhead : pow2_80 * pow2_80 * (phi25 H l (k' + 1) * phi25 H r (m - (k' + 1))) ≤
          (5 ^ (m * H)) * (aHead * bHead) := by
        have hdL := hA H (k' + 1) hl (by omega) (by omega)
        have hdR := hB H (m - (k' + 1)) hr (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hdL
        have hidx : m - (k' + 1) - 1 = m - 1 - (k' + 1) := by omega
        rw [hidx] at hdR
        rw [ha0, hb0]
        have hprod := Nat.mul_le_mul hdL hdR
        have hlhs : pow2_80 * pow2_80 * (phi25 H l (k' + 1) * phi25 H r (m - (k' + 1))) =
            (pow2_80 * phi25 H l (k' + 1)) * (pow2_80 * phi25 H r (m - (k' + 1))) := by
          have hrearr (p x y : Nat) : p * p * (x * y) = (p * x) * (p * y) := by
            symm
            rw [Nat.mul_assoc p x (p * y), ← Nat.mul_assoc x p y,
                Nat.mul_comm x p, Nat.mul_assoc p x y, ← Nat.mul_assoc p p (x * y)]
          exact hrearr pow2_80 _ _
        have hrhs : (5 ^ ((k' + 1) * H) * fpGetAt A k') * (5 ^ ((m - (k' + 1)) * H) * fpGetAt B (m - 1 - (k' + 1))) =
            (5 ^ (m * H)) * (fpGetAt A k' * fpGetAt B (m - 1 - (k' + 1))) := by
          have hexp : (k' + 1) * H + (m - (k' + 1)) * H = m * H := by
            rw [← Nat.add_mul]
            have : (k' + 1) + (m - (k' + 1)) = m := by omega
            rw [this]
          have hrearr (p a q b : Nat) : (p * a) * (q * b) = (p * q) * (a * b) := by
            rw [Nat.mul_assoc p a (q * b), ← Nat.mul_assoc a q b,
                Nat.mul_comm a q, Nat.mul_assoc q a b, ← Nat.mul_assoc p q (a * b)]
          rw [hrearr, ← Nat.pow_add, hexp]
        rw [hlhs, ← hrhs]
        exact hprod
      have htail := sumPhiPairs_le_fpDot k' aTail bTail A B H l r m
        hA hB hl hr hm1 hm36 (by omega)
        (by simp at haLen; omega) (by simp at hbLen; omega)
        (fun j hj => by
          have h := haEq (j + 1) (by omega); simp only [fpGetAt] at h
          have hidx : k' + 1 - 1 - (j + 1) = k' - 1 - j := by omega
          rw [hidx] at h; exact h)
        (fun j hj => by
          have h := hbEq (j + 1) (by omega); simp only [fpGetAt] at h
          have hidx : (m - 1 - (k' + 1)) + (j + 1) = (m - 1 - k') + j := by omega
          rw [hidx] at h; exact h)
      exact Nat.add_le_add hhead htail

theorem pow2_80_pos : 0 < pow2_80 := by
  unfold pow2_80; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos 80

theorem fpComb_sound (l r : BinTree) (A B : FPTbl)
    (hLenA : A.length = 36) (hLenB : B.length = 36)
    (hA : FPDom l A) (hB : FPDom r B) :
    FPDom (.node l r) (fpComb A B) := by
  intro H m hHeight hm1 hm36
  simp only [treeHeight] at hHeight
  have hmaxL := Nat.le_max_left (treeHeight l) (treeHeight r)
  have hmaxR := Nat.le_max_right (treeHeight l) (treeHeight r)
  let H0 := H - 1
  have hH_eq : H = H0 + 1 := by omega
  have hl : treeHeight l ≤ H0 := by omega
  have hr : treeHeight r ≤ H0 := by omega
  rw [hH_eq, phi25_node_recurrence H0 l r m hl hr hm1]
  unfold fpComb
  rw [fpGetAt_fpCombAux (m - 1) B A B [] (by omega) (by omega)]
  dsimp only
  rw [List.append_nil, Nat.mul_add pow2_80, Nat.mul_add (5 ^ (m * (H0 + 1)))]
  apply Nat.add_le_add
  · have hdL := hA H0 m hl hm1 hm36
    have hdR := hB H0 m hr hm1 hm36
    have hsum := Nat.add_le_add hdL hdR
    rw [← Nat.mul_add, ← Nat.mul_add] at hsum
    have h1 : pow2_80 * (2 * 5 ^ (m - 1) * (phi25 H0 l m + phi25 H0 r m)) =
        (2 * 5 ^ (m - 1)) * (pow2_80 * (phi25 H0 l m + phi25 H0 r m)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm pow2_80, Nat.mul_assoc]
    rw [h1]
    have h2 := Nat.mul_le_mul_left (2 * 5 ^ (m - 1)) hsum
    let am := fpGetAt A (m - 1)
    let bm := fpGetAt B (m - 1)
    have hdiv5 : 2 * (am + bm) ≤ 5 * ((2 * (am + bm) + 4) / 5) := by omega
    have h5exp : 5 ^ (m - 1) * 5 ^ (m * H0) * 5 = 5 ^ (m * (H0 + 1)) := by
      rw [← Nat.pow_add, ← Nat.pow_succ]
      congr 1; rw [Nat.mul_add_one]; omega
    have h3 : (2 * 5 ^ (m - 1)) * (5 ^ (m * H0) * (am + bm)) =
        (5 ^ (m - 1) * 5 ^ (m * H0)) * (2 * (am + bm)) := by
      have hr1 (p q s : Nat) : (2 * p) * (q * s) = (p * q) * (2 * s) := by
        rw [Nat.mul_assoc 2 p (q * s), Nat.mul_left_comm 2 p (q * s),
            Nat.mul_left_comm 2 q s, ← Nat.mul_assoc p q (2 * s)]
      exact hr1 _ _ _
    have h4 : (5 ^ (m - 1) * 5 ^ (m * H0)) * (2 * (am + bm)) ≤
        (5 ^ (m - 1) * 5 ^ (m * H0)) * (5 * ((2 * (am + bm) + 4) / 5)) :=
      Nat.mul_le_mul_left _ hdiv5
    rw [← Nat.mul_assoc (5 ^ (m - 1) * 5 ^ (m * H0)) 5, h5exp] at h4
    rw [h3] at h2
    exact Nat.le_trans h2 h4
  · have hmul_quad : pow2_80 * (pow2_80 * (5 ^ m * sumPhiPairs H0 l r m (m - 1))) ≤
        pow2_80 * (5 ^ (m * (H0 + 1)) * ((fpDot (A.take (m - 1)).reverse B + pow2_80 - 1) / pow2_80)) := by
      have htake_len : (A.take (m - 1)).length = m - 1 := by rw [List.length_take]; omega
      have hdot := sumPhiPairs_le_fpDot (m - 1) ((A.take (m - 1)).reverse) B A B H0 l r m
        hA hB hl hr hm1 hm36 (by omega)
        (by rw [List.length_reverse, htake_len]) (by omega)
        (fun j hj => by
          rw [fpGetAt_reverse (A.take (m - 1)) j (by omega), htake_len,
              fpGetAt_take A (m - 1) (m - 1 - 1 - j) (by omega)])
        (fun j _ => by
          have hz : m - 1 - (m - 1) + j = j := by omega
          rw [hz])
      let sp := fpDot (A.take (m - 1)).reverse B
      have hdiv80 : sp ≤ pow2_80 * ((sp + pow2_80 - 1) / pow2_80) := by
        have hmod := Nat.div_add_mod (sp + pow2_80 - 1) pow2_80
        have hlt := Nat.mod_lt (sp + pow2_80 - 1) pow2_80_pos
        omega
      have hlhs : pow2_80 * (pow2_80 * (5 ^ m * sumPhiPairs H0 l r m (m - 1))) =
          5 ^ m * (pow2_80 * pow2_80 * sumPhiPairs H0 l r m (m - 1)) := by
        have hr (p a s : Nat) : p * (p * (a * s)) = a * (p * p * s) := by
          rw [← Nat.mul_assoc p p (a * s), ← Nat.mul_assoc (p * p) a s,
              Nat.mul_comm (p * p) a, Nat.mul_assoc a (p * p) s]
        exact hr pow2_80 (5 ^ m) _
      rw [hlhs]
      have hstep1 := Nat.mul_le_mul_left (5 ^ m) hdot
      have hexp : 5 ^ m * (5 ^ (m * H0) * sp) = 5 ^ (m * (H0 + 1)) * sp := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_add_one, Nat.add_comm]
      rw [hexp] at hstep1
      have hstep2 := Nat.mul_le_mul_left (5 ^ (m * (H0 + 1))) hdiv80
      have hrhs : 5 ^ (m * (H0 + 1)) * (pow2_80 * ((sp + pow2_80 - 1) / pow2_80)) =
          pow2_80 * (5 ^ (m * (H0 + 1)) * ((sp + pow2_80 - 1) / pow2_80)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (5 ^ (m * (H0 + 1))) pow2_80, Nat.mul_assoc]
      rw [hrhs] at hstep2
      exact Nat.le_trans hstep1 hstep2
    exact Nat.le_of_mul_le_mul_left hmul_quad pow2_80_pos

theorem fpDom_node_comm {l r : BinTree} {W : FPTbl} (h : FPDom (.node l r) W) :
    FPDom (.node r l) W := by
  intro H m hHeight hm1 hm36
  have hHeight' : treeHeight (.node l r) ≤ H := by
    simp only [treeHeight] at hHeight ⊢
    omega
  have heq : phi25 H (.node r l) m = phi25 H (.node l r) m := by
    unfold phi25
    have haux : ∀ k, phi25Sum (treeDP (.node r l) m) (m * H) k = phi25Sum (treeDP (.node l r) m) (m * H) k := by
      intro k; induction k with
      | zero => simp [phi25Sum, treeDP_node_comm r l m 0 hm1]
      | succ k' ih => simp [phi25Sum, ih, treeDP_node_comm r l m (k' + 1) hm1]
    exact haux _
  rw [heq]
  exact h H m hHeight' hm1 hm36

theorem fpDom_max_left {t : BinTree} {A B : FPTbl}
    (hLen : A.length = B.length) (hA : FPDom t A) : FPDom t (fpMaxTbl A B) := by
  intro H m hH hm1 hm36
  exact Nat.le_trans (hA H m hH hm1 hm36)
    (Nat.mul_le_mul_left _ (fpGetAt_fpMaxTbl A B (m - 1) hLen).1)

theorem fpDom_max_right {t : BinTree} {A B : FPTbl}
    (hLen : A.length = B.length) (hB : FPDom t B) : FPDom t (fpMaxTbl A B) := by
  intro H m hH hm1 hm36
  exact Nat.le_trans (hB H m hH hm1 hm36)
    (Nat.mul_le_mul_left _ (fpGetAt_fpMaxTbl A B (m - 1) hLen).2)

theorem checkFPLengths36_getFPAt : ∀ (xs : List FPTbl) (h : Nat),
    checkFPLengths36 xs = true → h < xs.length → (getFPAt xs h).length = 36
  | [], _, _, hh => absurd hh (Nat.not_lt_zero _)
  | _ :: _, 0, hb, _ => by simp only [checkFPLengths36, Bool.and_eq_true, Nat.beq_eq] at hb; exact hb.1
  | _ :: rest, h + 1, hb, hh => by
      simp only [checkFPLengths36, Bool.and_eq_true] at hb
      exact checkFPLengths36_getFPAt rest h hb.2 (by simp at hh; omega)

theorem fpDotS_eq : ∀ (xs ys : List Nat), fpDotS xs ys = fpDot xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [fpDotS, fpDot, Nat.add_eq, Nat.mul_eq, fpDotS_eq xs ys]

theorem fpCombAuxS_eq : ∀ (bFull aRest bRest aRevPref : List Nat),
    fpCombAuxS bFull aRest bRest aRevPref = fpCombAux bFull aRest bRest aRevPref
  | _, [], [], _ => rfl
  | _, [], _ :: _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | bFull, am :: as_, bm :: bs, aRevPref => by
      dsimp only [fpCombAuxS, fpCombAux]
      rw [fpDotS_eq, fpCombAuxS_eq bFull as_ bs (am :: aRevPref)]
      rfl

theorem fpCombS_eq (A B : FPTbl) : fpCombS A B = fpComb A B := fpCombAuxS_eq B A B []

theorem fpMaxTblS_eq : ∀ (A B : FPTbl), fpMaxTblS A B = fpMaxTbl A B
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as_, b :: bs => by simp only [fpMaxTblS, fpMaxTbl, fpMaxTblS_eq as_ bs]

theorem natListEqS_eq : ∀ (xs ys : List Nat), natListEqS xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [natListEqS] at h
  | _ :: _, [], h => by simp [natListEqS] at h
  | x :: xs, y :: ys, h => by
      simp only [natListEqS, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, natListEqS_eq xs ys h.2]

theorem getFPAt_len_P (h : Nat) (hh : h ≤ 30) : (getFPAt certFPAll h).length = 36 := by
  have hlen : certFPAll.length = 31 := rfl
  exact checkFPLengths36_getFPAt certFPAll h verify_v0_fp_tables.2.2.2.1 (by omega)

theorem getFPAt_len_U (h : Nat) (hh : h < 30) : (getFPAt certFUAll h).length = 36 := by
  have hlen : certFUAll.length = 30 := rfl
  exact checkFPLengths36_getFPAt certFUAll h verify_v0_fp_tables.2.2.2.2 (by omega)

theorem checkFPRangeS_at : ∀ (xs : List FPTbl) (h : Nat),
    checkFPRangeS xs = true → h + 1 < xs.length →
    fpComb (getFPAt xs h) (getFPAt xs h) = getFPAt xs (h + 1)
  | [], _, _, hh => absurd hh (Nat.not_lt_zero _)
  | [_], _, _, hh => by simp at hh
  | f0 :: f1 :: _, 0, hc, _ => by
      simp only [checkFPRangeS, Bool.and_eq_true, getFPAt] at hc ⊢
      rw [← fpCombS_eq]; exact natListEqS_eq _ _ hc.1
  | _ :: f1 :: fs, h + 1, hc, hh => by
      simp only [checkFPRangeS, Bool.and_eq_true] at hc
      exact checkFPRangeS_at (f1 :: fs) h hc.2 (by simp at hh ⊢; omega)

theorem checkFURangeS_at : ∀ (ps us : List FPTbl) (h : Nat),
    checkFURangeS ps us = true → h + 1 < ps.length → h + 1 < us.length →
    fpMaxTbl (fpComb (getFPAt us h) (getFPAt ps h)) (fpComb (getFPAt us h) (getFPAt ps (h + 1))) =
      getFPAt us (h + 1)
  | p0 :: p1 :: _, u0 :: u1 :: _, 0, hc, _, _ => by
      simp only [checkFURangeS, Bool.and_eq_true, getFPAt] at hc ⊢
      rw [← fpCombS_eq, ← fpCombS_eq, ← fpMaxTblS_eq]
      exact natListEqS_eq _ _ hc.1
  | _ :: p1 :: ps, _ :: u1 :: us, h + 1, hc, hp, hu => by
      simp only [checkFURangeS, Bool.and_eq_true] at hc
      exact checkFURangeS_at (p1 :: ps) (u1 :: us) h hc.2 (by simp at hp ⊢; omega) (by simp at hu ⊢; omega)
  | [], _, _, _, hp, _ => by simp at hp
  | [_], _, _, _, hp, _ => by simp at hp
  | _ :: _ :: _, [], _, _, _, hu => by simp at hu
  | _ :: _ :: _, [_], _, _, _, hu => by simp at hu

theorem certFP_sound : ∀ (h : Nat), h ≤ 30 → FPDom (perfectTree h) (getFPAt certFPAll h)
  | 0, _ => by
      intro H m _ hm1 hm36
      simp only [perfectTree, certFPAll, getFPAt, certFP_0]
      by_cases hm_eq : m = 1
      · subst hm_eq
        have hphi : phi25 H .leaf 1 = 5 ^ H := by
          unfold phi25; simp only [Nat.one_mul]
          have h11 : (1 == 1) = true := rfl
          have h00 : (1 == 1 && 0 == 0) = true := rfl
          have hext := phi25Sum_extend_zero (treeDP .leaf 1) 0 (fun c hc => by
            have hc_ne : (c == 0) = false := Bool.eq_false_iff.mpr (fun z => by have := Nat.beq_eq.mp z; omega)
            simp only [treeDP, h11, hc_ne, Bool.true_and, Bool.false_eq_true, ↓reduceIte]) H (Nat.zero_le H)
          simp only [Nat.sub_zero, phi25Sum, treeDP, h00, ↓reduceIte, Nat.pow_zero, Nat.mul_one] at hext
          exact hext
        rw [hphi, Nat.one_mul]; simp [fpGetAt, pow2_80, Nat.mul_comm]
      · have hphi0 : phi25 H .leaf m = 0 := by
          unfold phi25
          have hm_ne : (m == 1) = false := Bool.eq_false_iff.mpr (fun z => hm_eq (Nat.beq_eq.mp z))
          have hrec : ∀ k, phi25Sum (treeDP .leaf m) (m * H) k = 0 := by
            intro k; induction k with
            | zero => simp [phi25Sum, treeDP, hm_ne]
            | succ k' ih =>
                simp only [phi25Sum, ih, Nat.zero_add]
                simp [treeDP, hm_ne]
          exact hrec _
        rw [hphi0, Nat.mul_zero]; exact Nat.zero_le _
  | h' + 1, hh => by
      have hlen : certFPAll.length = 31 := rfl
      rw [← checkFPRangeS_at certFPAll h' verify_v0_fp_tables.1 (by omega)]
      exact fpComb_sound (perfectTree h') (perfectTree h')
        (getFPAt certFPAll h') (getFPAt certFPAll h')
        (getFPAt_len_P h' (by omega)) (getFPAt_len_P h' (by omega))
        (certFP_sound h' (by omega)) (certFP_sound h' (by omega))

theorem certFU_sound : ∀ (h : Nat), h < 30 →
    ∀ n : Nat, 2 ^ h ≤ n → n ≤ 2 ^ (h + 1) →
      FPDom (buildHeapOctave h n) (getFPAt certFUAll h)
  | 0, _, n, _, _ => by
      have hu0 : fpMaxTbl certFP_0 certFP_1 = certFU_0 := by
        rw [← fpMaxTblS_eq]
        exact natListEqS_eq _ _ verify_v0_fp_tables.2.1
      change FPDom (buildHeapOctave 0 n) certFU_0
      rw [← hu0]
      simp only [buildHeapOctave]
      split
      · exact fpDom_max_left rfl (certFP_sound 0 (by omega))
      · exact fpDom_max_right rfl (certFP_sound 1 (by omega))
  | h' + 1, hh, n, hlo, hhi => by
      have hlenP : certFPAll.length = 31 := rfl
      have hlenU : certFUAll.length = 30 := rfl
      rw [← checkFURangeS_at certFPAll certFUAll h' verify_v0_fp_tables.2.2.1 (by omega) (by omega)]
      have hp1 : 2 ^ (h' + 1) = 2 * 2 ^ h' := by rw [Nat.pow_succ]; omega
      have hp2 : 2 ^ (h' + 2) = 4 * 2 ^ h' := by rw [Nat.pow_succ, hp1]; omega
      have hlen1 : (fpComb (getFPAt certFUAll h') (getFPAt certFPAll h')).length = 36 := by
        unfold fpComb
        rw [fpCombAux_length _ _ _ _ (by rw [getFPAt_len_U h' (by omega), getFPAt_len_P h' (by omega)]),
            getFPAt_len_U h' (by omega)]
      have hlen2 : (fpComb (getFPAt certFUAll h') (getFPAt certFPAll (h' + 1))).length = 36 := by
        unfold fpComb
        rw [fpCombAux_length _ _ _ _ (by rw [getFPAt_len_U h' (by omega), getFPAt_len_P (h' + 1) (by omega)]),
            getFPAt_len_U h' (by omega)]
      simp only [buildHeapOctave]
      split
      · apply fpDom_max_left (by rw [hlen1, hlen2])
        exact fpComb_sound _ _ _ _
          (getFPAt_len_U h' (by omega)) (getFPAt_len_P h' (by omega))
          (certFU_sound h' (by omega) (n - 2 ^ h') (by omega) (by omega))
          (certFP_sound h' (by omega))
      · apply fpDom_node_comm
        apply fpDom_max_right (by rw [hlen1, hlen2])
        exact fpComb_sound _ _ _ _
          (getFPAt_len_U h' (by omega)) (getFPAt_len_P (h' + 1) (by omega))
          (certFU_sound h' (by omega) (n - 2 ^ (h' + 1)) (by omega) (by omega))
          (certFP_sound (h' + 1) (by omega))

theorem fpDom_prefixSum_bound {t : BinTree} {W : FPTbl} (hDom : FPDom t W)
    (m T : Nat) (hm1 : 1 ≤ m) (hm36 : m ≤ 36) :
    pow2_80 * (2 ^ T) * dpPrefixSum (treeDP t) m T ≤ (5 ^ T) * fpGetAt W (m - 1) := by
  let H := max (treeHeight t) T
  have htH : treeHeight t ≤ H := Nat.le_max_left _ _
  have hTH : T ≤ m * H := by
    have h1 : T ≤ H := Nat.le_max_right _ _
    have h2 : 1 * H ≤ m * H := Nat.mul_le_mul_right H hm1
    omega
  have hchern : (2 ^ T) * (5 ^ (m * H - T)) * dpPrefixSum (treeDP t) m T ≤ phi25 H t m := by
    unfold phi25
    have hpref : ∀ k : Nat, k ≤ T →
        (2 ^ T) * (5 ^ (m * H - T)) * dpPrefixSum (treeDP t) m k ≤
        phi25Sum (treeDP t m) (m * H) k := by
      intro k hk; induction k with
      | zero =>
          simp only [dpPrefixSum, phi25Sum]
          have hpow : 2 ^ T ≤ 5 ^ T := pow_le_pow_of_le_left (by omega) T
          have h1 : 2 ^ T * 5 ^ (m * H - T) ≤ 5 ^ T * 5 ^ (m * H - T) := Nat.mul_le_mul_right _ hpow
          have hexp : 5 ^ T * 5 ^ (m * H - T) = 5 ^ (m * H) := by rw [← Nat.pow_add, Nat.add_sub_of_le hTH]
          rw [hexp] at h1
          rw [Nat.mul_comm (treeDP t m 0)]
          exact Nat.mul_le_mul_right _ h1
      | succ k' ih =>
          simp only [dpPrefixSum, phi25Sum, Nat.mul_add]
          apply Nat.add_le_add (ih (by omega))
          have hpow : 2 ^ (T - (k' + 1)) ≤ 5 ^ (T - (k' + 1)) := pow_le_pow_of_le_left (by omega) (T - (k' + 1))
          have h2split : 2 ^ T = 2 ^ (k' + 1) * 2 ^ (T - (k' + 1)) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
          have h5join : 5 ^ (T - (k' + 1)) * 5 ^ (m * H - T) = 5 ^ (m * H - (k' + 1)) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hterm : 2 ^ T * 5 ^ (m * H - T) ≤ 2 ^ (k' + 1) * 5 ^ (m * H - (k' + 1)) := by
            rw [h2split, Nat.mul_assoc, ← h5join]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
          have hgoal_rhs : treeDP t m (k' + 1) * 2 ^ (k' + 1) * 5 ^ (m * H - (k' + 1)) =
              (2 ^ (k' + 1) * 5 ^ (m * H - (k' + 1))) * treeDP t m (k' + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm (treeDP t m (k' + 1))]
          rw [hgoal_rhs]
          exact Nat.mul_le_mul_right _ hterm
    have hmono : ∀ r : Nat, T ≤ r → phi25Sum (treeDP t m) (m * H) T ≤ phi25Sum (treeDP t m) (m * H) r := by
      intro r hr; induction r with
      | zero =>
          have hT0 : T = 0 := by omega
          simp [hT0]
      | succ r' ihr =>
          by_cases heq : r' + 1 = T
          · simp [heq]
          · simp only [phi25Sum]; exact Nat.le_trans (ihr (by omega)) (Nat.le_add_right _ _)
    exact Nat.le_trans (hpref T (Nat.le_refl T)) (hmono (m * H) hTH)
  have h5_pos : 0 < 5 ^ (m * H - T) := pow_pos_of_pos (by omega) (m * H - T)
  have hmul_goal : 5 ^ (m * H - T) * (pow2_80 * 2 ^ T * dpPrefixSum (treeDP t) m T) ≤
      5 ^ (m * H - T) * (5 ^ T * fpGetAt W (m - 1)) := by
    have hmul1 := Nat.mul_le_mul_left pow2_80 hchern
    have hlhs : 5 ^ (m * H - T) * (pow2_80 * 2 ^ T * dpPrefixSum (treeDP t) m T) =
        pow2_80 * (2 ^ T * 5 ^ (m * H - T) * dpPrefixSum (treeDP t) m T) := by
      have hr1 (a b c d : Nat) : a * (b * c * d) = b * (c * a * d) := by
        rw [Nat.mul_assoc b c d, ← Nat.mul_assoc a b (c * d), Nat.mul_comm a b,
            Nat.mul_assoc b a (c * d), ← Nat.mul_assoc a c d, Nat.mul_comm a c, Nat.mul_assoc c a d]
      exact hr1 _ _ _ _
    have hrhs : 5 ^ (m * H - T) * (5 ^ T * fpGetAt W (m - 1)) =
        5 ^ (m * H) * fpGetAt W (m - 1) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hTH]
    rw [hlhs, hrhs]
    exact Nat.le_trans hmul1 (hDom H m htH hm1 hm36)
  exact Nat.le_of_mul_le_mul_left hmul_goal h5_pos

/-! ## Section 5: Universal Signature Floors (`Theorem P5-5A.1` for `L ≤ 2^20` and `L ≤ 2^30`) -/

theorem shiftLeft_one_eq_pow2 (k : Nat) : (1 <<< k) = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-- Signature byte formulas for `TCitH` (`49 B/rep` overhead) and `Merged-VOLEitH` (`64 B/rep` overhead). -/
def sigBytesTCitH (w tau tOpen : Nat) : Nat := 52 + tau * (w + 49) + 16 * tOpen
def sigBytesMerged (w tau tOpen : Nat) : Nat := 52 + tau * (w + 64) + 16 * tOpen

/-- Cumulative Steiner cover count `M_{L, τ}(T_open) = ∑_{c = 0}^{T_open} M(L, τ, c)` on `canonicalHeap L`. -/
def steinerCumCount (L tau tOpen : Nat) : Nat :=
  dpPrefixSum (treeDP (canonicalHeap L)) tau tOpen

/-- Required Steiner cover threshold `r_bad · 2^103` (`2^τ · 2^103` for `TCitH`, `2 · 2^103` for `Merged`). -/
def steinerThreshold (isTcith : Bool) (tau : Nat) : Nat :=
  (if isTcith then 2 ^ tau else 2) * (2 ^ 103)

/-- **KZ20 Stage-2 Soundness + Bounded Grinding (`W_grind ≤ 2^25`) Cancellation Lemma:** -/
theorem kz20_and_grinding_imply_steinerThreshold
    (cCard wGrind rBad accCount wGrindBudget mCum : Nat)
    (hKZ20 : rBad * (2 ^ 128) ≤ cCard * (2 ^ wGrind))
    (hInj : accCount ≤ mCum)
    (hWork : cCard * (2 ^ wGrind) ≤ wGrindBudget * accCount)
    (hCap : wGrindBudget ≤ 2 ^ 25) :
    rBad * (2 ^ 103) ≤ mCum := by
  have h1 : rBad * (2 ^ 128) ≤ (2 ^ 25) * mCum := by
    calc rBad * (2 ^ 128)
      _ ≤ cCard * (2 ^ wGrind) := hKZ20
      _ ≤ wGrindBudget * accCount := hWork
      _ ≤ (2 ^ 25) * mCum := Nat.mul_le_mul hCap hInj
  have h25 : 2 ^ 128 = (2 ^ 25) * (2 ^ 103) := by decide
  rw [h25, ← Nat.mul_assoc, Nat.mul_comm rBad (2 ^ 25), Nat.mul_assoc] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 2 ^ 25)

theorem checkPolySpecTblAux_extract (ovh floorB : Nat) (isTcith : Bool) :
    ∀ (m0 : Nat) (rows tblFull : PolyTbl),
      1 ≤ m0 →
      checkPolySpecTblAux m0 ovh floorB isTcith rows = true →
      (∀ i, i < rows.length → tblRowAt rows i = tblRowAt tblFull (m0 - 1 + i)) →
      ∀ m : Nat, m0 ≤ m → m < m0 + rows.length →
        checkPolySpecRow m ovh floorB isTcith (tblRowAt tblFull (m - 1)) = true
  | _, [], _, _, _, _, _, hm0, hlt => by simp at hlt; omega
  | m0, _ :: rs, tblFull, hm0_pos, hchk, hEq, m, hm0, hlt => by
      simp only [checkPolySpecTblAux, Bool.and_eq_true] at hchk
      by_cases heq : m = m0
      · subst heq
        have hr0 := hEq 0 (by simp)
        simp only [tblRowAt, Nat.add_zero] at hr0
        rw [← hr0]; exact hchk.1
      · exact checkPolySpecTblAux_extract ovh floorB isTcith (m0 + 1) rs tblFull (by omega) hchk.2
          (fun i hi => by
            have h := hEq (i + 1) (by simp; omega)
            simp only [tblRowAt] at h
            have hidx : m0 - 1 + (i + 1) = (m0 + 1) - 1 + i := by omega
            rw [← hidx]; exact h)
          m (by omega) (by simp at hlt; omega)

theorem polyDom_and_check_imply_low_tau (ovh floorB : Nat) (isTcith : Bool)
    (hovh : 49 ≤ ovh) (hbudget : floorB - 1 - 52 ≤ 1914 + (ovh - 49))
    (t : BinTree) (tbl : PolyTbl) (hLen : tbl.length = 12)
    (hDom : PolyDom (treeDP t) tbl)
    (hChk : checkPolySpecTblAux 1 ovh floorB isTcith tbl = true) :
    ∀ tau tOpen : Nat, 1 ≤ tau → tau ≤ 12 →
      steinerThreshold isTcith tau ≤ dpPrefixSum (treeDP t) tau tOpen →
      floorB ≤ 52 + tau * ovh + 16 * tOpen := by
  intro tau tOpen htau1 htau12 hThresh
  have hrow := checkPolySpecTblAux_extract ovh floorB isTcith 1 tbl tbl (by omega) hChk
    (fun _ _ => by simp) tau htau1 (by omega)
  unfold checkPolySpecRow at hrow
  by_cases hbase : floorB ≤ 52 + tau * ovh
  · omega
  · have hbf : Nat.ble floorB (52 + tau * ovh) = false :=
      Bool.eq_false_iff.mpr (fun z => hbase (Nat.ble_eq.mp z))
    rw [hbf] at hrow; simp only [Bool.false_eq_true, ↓reduceIte] at hrow
    let tmax := (floorB - 1 - 52 - tau * ovh) / 16
    by_cases ht_le : tOpen ≤ tmax
    · have htmax_cap : tmax ≤ cmaxOf tau := by
        dsimp only [tmax]; unfold cmaxOf
        have h1 : floorB - 1 - 52 - tau * ovh ≤ 1914 - 49 * tau := by
          have hmul : (ovh - 49) * 1 ≤ (ovh - 49) * tau := Nat.mul_le_mul_left _ htau1
          rw [Nat.mul_one] at hmul
          have hexp_mul : tau * ovh = 49 * tau + (ovh - 49) * tau := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hovh, Nat.mul_comm]
          omega
        exact Nat.div_le_div_right h1
      have hmono_dp : ∀ a b : Nat, a ≤ b → dpPrefixSum (treeDP t) tau a ≤ dpPrefixSum (treeDP t) tau b := by
        intro a b hab; induction b with
        | zero =>
            have ha0 : a = 0 := by omega
            simp [ha0]
        | succ b' ih =>
            by_cases heq : a = b' + 1
            · simp [heq]
            · simp only [dpPrefixSum]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
      have h1 := hmono_dp tOpen tmax ht_le
      have h2 := dpPrefixSum_le_polyPrefixSum hDom tau htau1 htau12 tmax htmax_cap
      have hlt_req : polyPrefixSum tmax (tblRowAt tbl (tau - 1)) <
          (if isTcith then 1 <<< tau else 2) * (1 <<< 103) := by
        have hble := Nat.ble_eq.mp hrow
        change polyPrefixSum tmax (tblRowAt tbl (tau - 1)) + 1 ≤ _ at hble
        omega
      have hreq_eq : (if isTcith then 1 <<< tau else 2) * (1 <<< 103) = steinerThreshold isTcith tau := by
        unfold steinerThreshold
        rw [shiftLeft_one_eq_pow2 103]
        cases isTcith <;> simp [shiftLeft_one_eq_pow2]
      rw [hreq_eq] at hlt_req
      omega
    · dsimp only [tmax] at ht_le; omega

theorem polyPrefixSum_nil : ∀ t : Nat, polyPrefixSum t [] = 0
  | 0 => rfl
  | t + 1 => by simp [polyPrefixSum, coeff, polyPrefixSum_nil t]

theorem polyPrefixSum_cons : ∀ (t x : Nat) (xs : Poly),
    polyPrefixSum (t + 1) (x :: xs) = x + polyPrefixSum t xs
  | 0, _, _ => rfl
  | t + 1, x, xs => by
      change polyPrefixSum (t + 1) (x :: xs) + coeff xs (t + 1) =
        x + (polyPrefixSum t xs + coeff xs (t + 1))
      rw [polyPrefixSum_cons t x xs, Nat.add_assoc]

theorem polyPrefixSumS_eq : ∀ (t : Nat) (xs : Poly), polyPrefixSumS t xs = polyPrefixSum t xs
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | t + 1, [] => by simp only [polyPrefixSumS, polyPrefixSum_nil]
  | t + 1, x :: xs => by
      simp only [polyPrefixSumS, Nat.add_eq, polyPrefixSum_cons, polyPrefixSumS_eq t xs]

theorem checkPolySpecRowS_eq (m ovh floorB : Nat) (isTcith : Bool) (row : Poly) :
    checkPolySpecRowS m ovh floorB isTcith row = checkPolySpecRow m ovh floorB isTcith row := by
  unfold checkPolySpecRowS checkPolySpecRow
  change (if Nat.ble floorB (52 + m * ovh) then true
    else Nat.ble (polyPrefixSumS ((floorB - 1 - 52 - m * ovh) / 16) row + 1)
      ((if isTcith then 1 <<< m else 2) * (1 <<< 103))) =
    (if Nat.ble floorB (52 + m * ovh) then true
    else Nat.ble (polyPrefixSum ((floorB - 1 - 52 - m * ovh) / 16) row + 1)
      ((if isTcith then 1 <<< m else 2) * (1 <<< 103)))
  rw [polyPrefixSumS_eq]

theorem checkPolySpecTblAuxS_eq (ovh floorB : Nat) (isTcith : Bool) :
    ∀ (rows : PolyTbl) (m : Nat),
      checkPolySpecTblAuxS ovh floorB isTcith rows m = checkPolySpecTblAux m ovh floorB isTcith rows
  | [], _ => rfl
  | r :: rs, m => by
      simp only [checkPolySpecTblAuxS, checkPolySpecTblAux, Nat.add_eq,
                 checkPolySpecRowS_eq, checkPolySpecTblAuxS_eq ovh floorB isTcith rs (m + 1)]

theorem checkAllPoly20S_eq (tbl : PolyTbl) : checkAllPoly20S tbl = checkAllPoly20 tbl := by
  simp only [checkAllPoly20S, checkAllPoly20, checkPolySpecTblAuxS_eq]

theorem checkAllPoly30S_eq (tbl : PolyTbl) : checkAllPoly30S tbl = checkAllPoly30 tbl := by
  simp only [checkAllPoly30S, checkAllPoly30, checkPolySpecTblAuxS_eq]

theorem mulPow5_eq : ∀ (t acc : Nat), mulPow5 t acc = acc * (5 ^ t)
  | 0, acc => by simp [mulPow5]
  | t + 1, acc => by
      simp only [mulPow5, Nat.mul_eq]
      rw [mulPow5_eq t (acc * 5), Nat.mul_assoc, Nat.mul_comm 5 (5 ^ t), ← Nat.pow_succ]

theorem fpGetAt_dropN : ∀ (k : Nat) (ws : List Nat) (i : Nat),
    fpGetAt (dropN k ws) i = fpGetAt ws (k + i)
  | 0, ws, i => by simp [dropN]
  | _ + 1, [], _ => by simp [dropN, fpGetAt]
  | k + 1, _ :: ws', i => by
      simp only [dropN]
      rw [fpGetAt_dropN k ws' i]
      have hidx : k + 1 + i = (k + i) + 1 := by omega
      rw [hidx]; rfl

theorem fastFPWalk_extract (ovh floorB : Nat) (isTcith : Bool) :
    ∀ (cnt : Nat) (ws : List Nat) (m0 i : Nat),
      fastFPWalk ovh floorB isTcith cnt ws m0 = true →
      i < cnt →
      fastFPWalkStep (m0 + i) ovh floorB (fpGetAt ws i) isTcith = true
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, [], _, _, hchk, _ => by simp [fastFPWalk] at hchk
  | _ + 1, _ :: _, m0, 0, hchk, _ => by
      simp only [fastFPWalk, Bool.and_eq_true, fpGetAt, Nat.add_zero] at hchk ⊢
      exact hchk.1
  | cnt' + 1, _ :: ws', m0, i' + 1, hchk, hi => by
      simp only [fastFPWalk, Bool.and_eq_true, Nat.add_eq, fpGetAt] at hchk ⊢
      have hrec := fastFPWalk_extract ovh floorB isTcith cnt' ws' (m0 + 1) i' hchk.2 (by omega)
      have hidx : (m0 + 1) + i' = m0 + (i' + 1) := by omega
      rw [← hidx]; exact hrec

theorem fpDom_and_fastFPWalk_imply_mid_tau (ovh floorB : Nat) (isTcith : Bool)
    (t : BinTree) (W : FPTbl) (hDom : FPDom t W)
    (hChk : fastFPWalk ovh floorB isTcith 24 (drop12 W) 13 = true) :
    ∀ tau tOpen : Nat, 13 ≤ tau → tau ≤ 36 →
      steinerThreshold isTcith tau ≤ dpPrefixSum (treeDP t) tau tOpen →
      floorB ≤ 52 + tau * ovh + 16 * tOpen := by
  intro tau tOpen htau13 htau36 hThresh
  have hm := fastFPWalk_extract ovh floorB isTcith 24 (drop12 W) 13 (tau - 13) hChk (by omega)
  have htau_eq : 13 + (tau - 13) = tau := by omega
  have hw_eq : fpGetAt (drop12 W) (tau - 13) = fpGetAt W (tau - 1) := by
    unfold drop12
    rw [fpGetAt_dropN 12 W (tau - 13)]
    congr 1; omega
  rw [htau_eq, hw_eq] at hm
  unfold fastFPWalkStep at hm
  by_cases hbase : floorB ≤ 52 + tau * ovh
  · omega
  · have hbf : Nat.ble floorB (52 + tau * ovh) = false :=
      Bool.eq_false_iff.mpr (fun z => hbase (Nat.ble_eq.mp z))
    change (if Nat.ble floorB (52 + tau * ovh) then true else _) = true at hm
    rw [hbf] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    let tmax := (floorB - 1 - 52 - tau * ovh) / 16
    by_cases ht_le : tOpen ≤ tmax
    · have hmono_dp : ∀ a b : Nat, a ≤ b → dpPrefixSum (treeDP t) tau a ≤ dpPrefixSum (treeDP t) tau b := by
        intro a b hab; induction b with
        | zero =>
            have ha0 : a = 0 := by omega
            simp [ha0]
        | succ b' ih =>
            by_cases heq : a = b' + 1
            · simp [heq]
            · simp only [dpPrefixSum]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
      have h1 := hmono_dp tOpen tmax ht_le
      have hfp := fpDom_prefixSum_bound hDom tau tmax (by omega) htau36
      have hlt_rhs := Nat.ble_eq.mp hm
      change mulPow5 tmax (fpGetAt W (tau - 1)) + 1 ≤
        ((if isTcith then 1 <<< tau else 2) * (1 <<< 103)) * pow2_80 * (1 <<< tmax) at hlt_rhs
      rw [mulPow5_eq tmax (fpGetAt W (tau - 1)), Nat.mul_comm (fpGetAt W (tau - 1)) (5 ^ tmax)] at hlt_rhs
      have hreq_eq : (if isTcith then 1 <<< tau else 2) * (1 <<< 103) = steinerThreshold isTcith tau := by
        unfold steinerThreshold
        rw [shiftLeft_one_eq_pow2 103]
        cases isTcith <;> simp [shiftLeft_one_eq_pow2]
      rw [hreq_eq, shiftLeft_one_eq_pow2 tmax] at hlt_rhs
      have hchain : pow2_80 * (2 ^ tmax) * steinerThreshold isTcith tau ≤ (5 ^ tmax) * fpGetAt W (tau - 1) := by
        calc pow2_80 * (2 ^ tmax) * steinerThreshold isTcith tau
          _ ≤ pow2_80 * (2 ^ tmax) * dpPrefixSum (treeDP t) tau tOpen := Nat.mul_le_mul_left _ hThresh
          _ ≤ pow2_80 * (2 ^ tmax) * dpPrefixSum (treeDP t) tau tmax := Nat.mul_le_mul_left _ h1
          _ ≤ (5 ^ tmax) * fpGetAt W (tau - 1) := hfp
      have hcomm_rhs : steinerThreshold isTcith tau * pow2_80 * 2 ^ tmax =
          pow2_80 * (2 ^ tmax) * steinerThreshold isTcith tau := by
        rw [Nat.mul_comm (steinerThreshold isTcith tau) pow2_80, Nat.mul_assoc,
            Nat.mul_comm (steinerThreshold isTcith tau) (2 ^ tmax), ← Nat.mul_assoc]
      rw [hcomm_rhs] at hlt_rhs
      omega
    · dsimp only [tmax] at ht_le; omega

/-- Master bundle proving all 6 floor specs simultaneously for **every** `1 ≤ L ≤ 2^20` and `τ ≥ 1`. -/
theorem master_floors_L20 (L tau tOpen : Nat) (hL1 : 1 ≤ L) (hL20 : L ≤ 2 ^ 20) (htau : 1 ≤ tau) :
    (steinerThreshold true tau ≤ steinerCumCount L tau tOpen →
      1820 ≤ 52 + tau * 49 + 16 * tOpen ∧
      1948 ≤ 52 + tau * 65 + 16 * tOpen ∧
      1988 ≤ 52 + tau * 70 + 16 * tOpen) ∧
    (steinerThreshold false tau ≤ steinerCumCount L tau tOpen →
      1828 ≤ 52 + tau * 64 + 16 * tOpen ∧
      1956 ≤ 52 + tau * 80 + 16 * tOpen ∧
      1991 ≤ 52 + tau * 85 + 16 * tOpen) := by
  by_cases htau37 : 37 ≤ tau
  · constructor <;> intro _ <;> refine ⟨by omega, by omega, by omega⟩
  · rcases exists_octave_below_cap 20 L hL1 hL20 with ⟨h0, _⟩ | ⟨h, hh20, hlo, hhi⟩
    · omega
    · unfold steinerCumCount
      rw [canonicalHeap_eq_buildHeapOctave h L hlo hhi]
      by_cases htau12 : tau ≤ 12
      · have hex_tbl : ∃ tbl : PolyTbl, tbl.length = 12 ∧
            PolyDom (treeDP (buildHeapOctave h L)) tbl ∧ checkAllPoly20S tbl = true := by
          by_cases hh19 : h < 19
          · exact ⟨getTblAt certUAll h, certU_len_12 h (by omega),
                   certU_sound h (by omega) L hlo hhi,
                   polyFloor20_at h hh19⟩
          · have hh_eq : h = 19 := by omega
            subst hh_eq
            rcases v0e_poly_floors with ⟨_, d19_0, d19_1, d19_2, d19_3, _⟩
            exact topOctave_4way_sound 16 (by omega) checkAllPoly20S
              certD19_hm1_0_s2 certD19_hm2_0_s3 certD19_hm2_1_s3 certD19_hm1_2_s3 certD19_hm1_3_s3
              certD19_leaf0 certD19_leaf1 certD19_leaf2 certD19_leaf3
              verify_chunk2_octaves_15_19_and_D19.2.2
              d19_0 d19_1 d19_2 d19_3 L hlo hhi
        rcases hex_tbl with ⟨tbl, hLen, hDom, hAll⟩
        rw [checkAllPoly20S_eq] at hAll
        simp only [checkAllPoly20, Bool.and_eq_true] at hAll
        rcases hAll with ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩
        constructor
        · intro hT
          exact ⟨polyDom_and_check_imply_low_tau 49 1820 true (by omega) (by omega) _ tbl hLen hDom c1 tau tOpen htau htau12 hT,
                 polyDom_and_check_imply_low_tau 65 1948 true (by omega) (by omega) _ tbl hLen hDom c3 tau tOpen htau htau12 hT,
                 polyDom_and_check_imply_low_tau 70 1988 true (by omega) (by omega) _ tbl hLen hDom c5 tau tOpen htau htau12 hT⟩
        · intro hM
          exact ⟨polyDom_and_check_imply_low_tau 64 1828 false (by omega) (by omega) _ tbl hLen hDom c2 tau tOpen htau htau12 hM,
                 polyDom_and_check_imply_low_tau 80 1956 false (by omega) (by omega) _ tbl hLen hDom c4 tau tOpen htau htau12 hM,
                 polyDom_and_check_imply_low_tau 85 1991 false (by omega) (by omega) _ tbl hLen hDom c6 tau tOpen htau htau12 hM⟩
      · have hDomFP := certFU_sound h (by omega) L hlo hhi
        have hAllFP := fpFloor20_at h hh20
        simp only [fastAllFP20W, Bool.and_eq_true] at hAllFP
        rcases hAllFP with ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩
        constructor
        · intro hT
          exact ⟨fpDom_and_fastFPWalk_imply_mid_tau 49 1820 true _ _ hDomFP f1 tau tOpen (by omega) (by omega) hT,
                 fpDom_and_fastFPWalk_imply_mid_tau 65 1948 true _ _ hDomFP f3 tau tOpen (by omega) (by omega) hT,
                 fpDom_and_fastFPWalk_imply_mid_tau 70 1988 true _ _ hDomFP f5 tau tOpen (by omega) (by omega) hT⟩
        · intro hM
          exact ⟨fpDom_and_fastFPWalk_imply_mid_tau 64 1828 false _ _ hDomFP f2 tau tOpen (by omega) (by omega) hM,
                 fpDom_and_fastFPWalk_imply_mid_tau 80 1956 false _ _ hDomFP f4 tau tOpen (by omega) (by omega) hM,
                 fpDom_and_fastFPWalk_imply_mid_tau 85 1991 false _ _ hDomFP f6 tau tOpen (by omega) (by omega) hM⟩

/-- Master bundle proving all 6 floor specs simultaneously for **every** `1 ≤ L ≤ 2^30` and `τ ≥ 1`. -/
theorem master_floors_L30 (L tau tOpen : Nat) (hL1 : 1 ≤ L) (hL30 : L ≤ 2 ^ 30) (htau : 1 ≤ tau) :
    (steinerThreshold true tau ≤ steinerCumCount L tau tOpen →
      1786 ≤ 52 + tau * 49 + 16 * tOpen ∧
      1881 ≤ 52 + tau * 65 + 16 * tOpen ∧
      1906 ≤ 52 + tau * 70 + 16 * tOpen) ∧
    (steinerThreshold false tau ≤ steinerCumCount L tau tOpen →
      1796 ≤ 52 + tau * 64 + 16 * tOpen ∧
      1892 ≤ 52 + tau * 80 + 16 * tOpen ∧
      1917 ≤ 52 + tau * 85 + 16 * tOpen) := by
  by_cases htau37 : 37 ≤ tau
  · constructor <;> intro _ <;> refine ⟨by omega, by omega, by omega⟩
  · rcases exists_octave_below_cap 30 L hL1 hL30 with ⟨h0, _⟩ | ⟨h, hh30, hlo, hhi⟩
    · omega
    · unfold steinerCumCount
      rw [canonicalHeap_eq_buildHeapOctave h L hlo hhi]
      by_cases htau12 : tau ≤ 12
      · have hex_tbl : ∃ tbl : PolyTbl, tbl.length = 12 ∧
            PolyDom (treeDP (buildHeapOctave h L)) tbl ∧ checkAllPoly30S tbl = true := by
          by_cases hh29 : h < 29
          · exact ⟨getTblAt certUAll h, certU_len_12 h (by omega),
                   certU_sound h (by omega) L hlo hhi,
                   polyFloor30_at h hh29⟩
          · have hh_eq : h = 29 := by omega
            subst hh_eq
            rcases v0e_poly_floors with ⟨_, _, _, _, _, _, d29_0, d29_1, d29_2, d29_3⟩
            exact topOctave_4way_sound 26 (by omega) checkAllPoly30S
              certD29_hm1_0_s2 certD29_hm2_0_s3 certD29_hm2_1_s3 certD29_hm1_2_s3 certD29_hm1_3_s3
              certD29_leaf0 certD29_leaf1 certD29_leaf2 certD29_leaf3
              verify_chunk5_octaves_27_30_and_D29.2.2
              d29_0 d29_1 d29_2 d29_3 L hlo hhi
        rcases hex_tbl with ⟨tbl, hLen, hDom, hAll⟩
        rw [checkAllPoly30S_eq] at hAll
        simp only [checkAllPoly30, Bool.and_eq_true] at hAll
        rcases hAll with ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩
        constructor
        · intro hT
          exact ⟨polyDom_and_check_imply_low_tau 49 1786 true (by omega) (by omega) _ tbl hLen hDom c1 tau tOpen htau htau12 hT,
                 polyDom_and_check_imply_low_tau 65 1881 true (by omega) (by omega) _ tbl hLen hDom c3 tau tOpen htau htau12 hT,
                 polyDom_and_check_imply_low_tau 70 1906 true (by omega) (by omega) _ tbl hLen hDom c5 tau tOpen htau htau12 hT⟩
        · intro hM
          exact ⟨polyDom_and_check_imply_low_tau 64 1796 false (by omega) (by omega) _ tbl hLen hDom c2 tau tOpen htau htau12 hM,
                 polyDom_and_check_imply_low_tau 80 1892 false (by omega) (by omega) _ tbl hLen hDom c4 tau tOpen htau htau12 hM,
                 polyDom_and_check_imply_low_tau 85 1917 false (by omega) (by omega) _ tbl hLen hDom c6 tau tOpen htau htau12 hM⟩
      · have hDomFP := certFU_sound h hh30 L hlo hhi
        have hAllFP := fpFloor30_at h hh30
        simp only [fastAllFP30W, Bool.and_eq_true] at hAllFP
        rcases hAllFP with ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩
        constructor
        · intro hT
          exact ⟨fpDom_and_fastFPWalk_imply_mid_tau 49 1786 true _ _ hDomFP f1 tau tOpen (by omega) (by omega) hT,
                 fpDom_and_fastFPWalk_imply_mid_tau 65 1881 true _ _ hDomFP f3 tau tOpen (by omega) (by omega) hT,
                 fpDom_and_fastFPWalk_imply_mid_tau 70 1906 true _ _ hDomFP f5 tau tOpen (by omega) (by omega) hT⟩
        · intro hM
          exact ⟨fpDom_and_fastFPWalk_imply_mid_tau 64 1796 false _ _ hDomFP f2 tau tOpen (by omega) (by omega) hM,
                 fpDom_and_fastFPWalk_imply_mid_tau 80 1892 false _ _ hDomFP f4 tau tOpen (by omega) (by omega) hM,
                 fpDom_and_fastFPWalk_imply_mid_tau 85 1917 false _ _ hDomFP f6 tau tOpen (by omega) (by omega) hM⟩

/-! ### Explicit Headline Theorems of `Theorem P5-5A.1` (`L ≤ 2^20` and `L ≤ 2^30`, `TCitH` & `Merged`) -/

/-- **Theorem P5-5A.1 (Part I — Universal Signature Lower Bounds for `1 ≤ L ≤ 2^20`):**
    Across **every** heap size `1 ≤ L ≤ 2^20`, **every** repetition count `τ ≥ 1`, and **every**
    fixed-length cover `T_open` meeting the 128-bit KZ20 + `W_grind ≤ 2^25` Steiner threshold:
    - `w = 0` (any `w ≥ 0`): `sigBytesTCitH ≥ 1,820 B` and `sigBytesMerged ≥ 1,828 B`;
    - `w ≥ 16`: `sigBytesTCitH ≥ 1,948 B` and `sigBytesMerged ≥ 1,956 B`;
    - `w ≥ 21` (in particular `w = 21` `𝔽₂`-MQ): `sigBytesTCitH ≥ 1,988 B` and `sigBytesMerged ≥ 1,991 B`. -/
theorem theorem_p5_5a1_universal_floor_L20
    (L w tau tOpen : Nat) (hL1 : 1 ≤ L) (hL20 : L ≤ 2 ^ 20) (htau : 1 ≤ tau) :
    (steinerThreshold true tau ≤ steinerCumCount L tau tOpen →
      1820 ≤ sigBytesTCitH w tau tOpen ∧
      (16 ≤ w → 1948 ≤ sigBytesTCitH w tau tOpen) ∧
      (21 ≤ w → 1988 ≤ sigBytesTCitH w tau tOpen)) ∧
    (steinerThreshold false tau ≤ steinerCumCount L tau tOpen →
      1828 ≤ sigBytesMerged w tau tOpen ∧
      (16 ≤ w → 1956 ≤ sigBytesMerged w tau tOpen) ∧
      (21 ≤ w → 1991 ≤ sigBytesMerged w tau tOpen)) := by
  have hm := master_floors_L20 L tau tOpen hL1 hL20 htau
  unfold sigBytesTCitH sigBytesMerged
  constructor
  · intro hT
    rcases hm.1 hT with ⟨b0, b16, b21⟩
    refine ⟨?_, fun hw16 => ?_, fun hw21 => ?_⟩
    · have : tau * 49 ≤ tau * (w + 49) := Nat.mul_le_mul_left tau (by omega); omega
    · have : tau * 65 ≤ tau * (w + 49) := Nat.mul_le_mul_left tau (by omega); omega
    · have : tau * 70 ≤ tau * (w + 49) := Nat.mul_le_mul_left tau (by omega); omega
  · intro hM
    rcases hm.2 hM with ⟨b0, b16, b21⟩
    refine ⟨?_, fun hw16 => ?_, fun hw21 => ?_⟩
    · have : tau * 64 ≤ tau * (w + 64) := Nat.mul_le_mul_left tau (by omega); omega
    · have : tau * 80 ≤ tau * (w + 64) := Nat.mul_le_mul_left tau (by omega); omega
    · have : tau * 85 ≤ tau * (w + 64) := Nat.mul_le_mul_left tau (by omega); omega

/-- **Theorem P5-5A.1 (Part II — Universal Signature Lower Bounds for `1 ≤ L ≤ 2^30`):**
    Across **every** heap size `1 ≤ L ≤ 2^30` (`1,073,741,824` leaves), **every** `τ ≥ 1`, and **every**
    fixed-length cover `T_open` meeting the 128-bit KZ20 + `W_grind ≤ 2^25` Steiner threshold:
    - `w = 0` (any `w ≥ 0`): `sigBytesTCitH ≥ 1,786 B` and `sigBytesMerged ≥ 1,796 B`;
    - `w ≥ 16`: `sigBytesTCitH ≥ 1,881 B > 1,843 B (1.8 KiB) > 1,800 B` and `sigBytesMerged ≥ 1,892 B`;
    - `w ≥ 21` (in particular `w = 21` `𝔽₂`-MQ): `sigBytesTCitH ≥ 1,906 B` and `sigBytesMerged ≥ 1,917 B`. -/
theorem theorem_p5_5a1_universal_floor_L30
    (L w tau tOpen : Nat) (hL1 : 1 ≤ L) (hL30 : L ≤ 2 ^ 30) (htau : 1 ≤ tau) :
    (steinerThreshold true tau ≤ steinerCumCount L tau tOpen →
      1786 ≤ sigBytesTCitH w tau tOpen ∧
      (16 ≤ w → 1881 ≤ sigBytesTCitH w tau tOpen ∧ 1843 < 1881 ∧ 1800 < 1843) ∧
      (21 ≤ w → 1906 ≤ sigBytesTCitH w tau tOpen)) ∧
    (steinerThreshold false tau ≤ steinerCumCount L tau tOpen →
      1796 ≤ sigBytesMerged w tau tOpen ∧
      (16 ≤ w → 1892 ≤ sigBytesMerged w tau tOpen) ∧
      (21 ≤ w → 1917 ≤ sigBytesMerged w tau tOpen)) := by
  have hm := master_floors_L30 L tau tOpen hL1 hL30 htau
  unfold sigBytesTCitH sigBytesMerged
  constructor
  · intro hT
    rcases hm.1 hT with ⟨b0, b16, b21⟩
    refine ⟨?_, fun hw16 => ⟨?_, by omega, by omega⟩, fun hw21 => ?_⟩
    · have : tau * 49 ≤ tau * (w + 49) := Nat.mul_le_mul_left tau (by omega); omega
    · have : tau * 65 ≤ tau * (w + 49) := Nat.mul_le_mul_left tau (by omega); omega
    · have : tau * 70 ≤ tau * (w + 49) := Nat.mul_le_mul_left tau (by omega); omega
  · intro hM
    rcases hm.2 hM with ⟨b0, b16, b21⟩
    refine ⟨?_, fun hw16 => ?_, fun hw21 => ?_⟩
    · have : tau * 64 ≤ tau * (w + 64) := Nat.mul_le_mul_left tau (by omega); omega
    · have : tau * 80 ≤ tau * (w + 64) := Nat.mul_le_mul_left tau (by omega); omega
    · have : tau * 85 ≤ tau * (w + 64) := Nat.mul_le_mul_left tau (by omega); omega

/-- **Corollary (`Theorem P5-5A.5` Upgraded `67 B/rep` Merged-VOLEitH Lower Bounds):**
    Because `67 ≥ 64`, any Merged-VOLEitH signature with `67 B/rep` overhead (`18 B` `u_chk` +
    `17 B` `𝔽_{2^136}` `A_1` + `32 B` `com`) inherits all `64 B/rep` universal lower bounds (`+ 3 τ` bytes). -/
theorem corollary_p5_5a5_merged67_floor_L20
    (L w tau tOpen : Nat) (hL1 : 1 ≤ L) (hL20 : L ≤ 2 ^ 20) (htau : 1 ≤ tau)
    (hM : steinerThreshold false tau ≤ steinerCumCount L tau tOpen) :
    1828 ≤ 52 + tau * (w + 67) + 16 * tOpen ∧
    (16 ≤ w → 1956 ≤ 52 + tau * (w + 67) + 16 * tOpen) ∧
    (21 ≤ w → 1991 ≤ 52 + tau * (w + 67) + 16 * tOpen) := by
  have hb := (theorem_p5_5a1_universal_floor_L20 L w tau tOpen hL1 hL20 htau).2 hM
  unfold sigBytesMerged at hb
  have hmono : tau * (w + 64) ≤ tau * (w + 67) := Nat.mul_le_mul_left tau (by omega)
  exact ⟨by have := hb.1; omega, fun hw16 => by have := hb.2.1 hw16; omega, fun hw21 => by have := hb.2.2 hw21; omega⟩

end InkPoolProofs.TheoremP5_5A1
