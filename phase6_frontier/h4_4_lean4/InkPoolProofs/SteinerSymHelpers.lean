import InkPoolProofs.SteinerInterleaved

/-!
  SteinerSymHelpers.lean
  Symmetric trie lookup wrappers (`kronStepSym`, `zhStepSym`), binary divide-and-conquer
  range checkers (`checkRangeBin`), and dual `KronLower` cyclic-orbit lower-bound engine
  for Wave 2 pure-`decide` uniform interleaved TCitH optimality (`L <= 2^20`).
-/

namespace InkPoolProofs.SteinerSymHelpers

open InkPoolProofs
open InkPoolProofs.SteinerKDefs
open InkPoolProofs.TheoremP5_5A1
open InkPoolProofs.SteinerInterleaved

/-! ## Binary-split range checking & well-formedness -/

theorem checkRange_of_forall (f : Nat → Bool) :
    ∀ (n : Nat), (∀ S, S < n → f S = true) → checkRange f n = true
  | 0, _ => rfl
  | n + 1, h => by
      simp only [checkRange, Bool.and_eq_true]
      exact ⟨h n (Nat.lt_succ_self n), checkRange_of_forall f n (fun S hS => h S (Nat.lt_trans hS (Nat.lt_succ_self n)))⟩

theorem checkList_of_forall (f : Nat → Bool) :
    ∀ (xs : List Nat), (∀ x ∈ xs, f x = true) → checkList f xs = true
  | [], _ => rfl
  | x :: xs, h => by
      simp only [checkList, Bool.and_eq_true]
      exact ⟨h x (by simp), checkList_of_forall f xs (fun y hy => h y (by simp [hy]))⟩

def checkTrieWF : Nat → Trie → Bool
  | _, .nil => true
  | 0, .val _ => true
  | d + 1, .node l r => checkTrieWF d l && checkTrieWF d r
  | _, _ => false

theorem trieWF_of_check : ∀ (d : Nat) (t : Trie), checkTrieWF d t = true → TrieWF d t
  | _, .nil, _ => trieWF_nil _
  | 0, .val _, _ => trivial
  | d + 1, .node l r, h => by
      simp only [checkTrieWF, Bool.and_eq_true] at h
      exact ⟨trieWF_of_check d l h.1, trieWF_of_check d r h.2⟩
  | 0, .node _ _, h => by simp [checkTrieWF] at h
  | d + 1, .val _, h => by simp [checkTrieWF] at h

def checkRangeBin (f : Nat → Bool) : Nat → Nat → Bool
  | 0, off => f off
  | d + 1, off => checkRangeBin f d off && checkRangeBin f d (off + (1 <<< d))

theorem checkRangeBin_sound (f : Nat → Bool) :
    ∀ (d off : Nat), checkRangeBin f d off = true → ∀ S, S < 2 ^ d → f (off + S) = true
  | 0, off, h, S, hS => by
      have h0 : S = 0 := by omega
      subst h0; simpa [checkRangeBin] using h
  | d + 1, off, h, S, hS => by
      simp only [checkRangeBin, Bool.and_eq_true] at h
      by_cases hlt : S < 2 ^ d
      · exact checkRangeBin_sound f d off h.1 S hlt
      · have hge : 2 ^ d ≤ S := by omega
        have hS' : S - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hS; omega
        have hc := checkRangeBin_sound f d (off + (1 <<< d)) h.2 (S - 2 ^ d) hS'
        have heq : off + (1 <<< d) + (S - 2 ^ d) = off + S := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
        rwa [heq] at hc

theorem checkRotInv_of_bin (tau : Nat) (tbl : Trie)
    (h : checkRangeBin (fun S => trieGet tau tbl (rotR1 tau S) == trieGet tau tbl S) tau 0 = true) :
    checkRotInv tau tbl = true := by
  unfold checkRotInv
  apply checkRange_of_forall
  intro S hS
  have hS' : S < 2 ^ tau := by simpa [Nat.shiftLeft_eq] using hS
  simpa using checkRangeBin_sound _ tau 0 h S hS'

theorem checkOrbCovers_of_bin (tau : Nat) (orbReps : List Nat)
    (h1 : checkList (fun r => decide (1 ≤ r ∧ r < 1 <<< tau)) orbReps = true)
    (h2 : checkRangeBin (fun S => (S == 0) || anyUpTo tau (fun k => trieGet tau (trieSetList tau orbReps) (rotL tau k S) == 1)) tau 0 = true) :
    checkOrbCovers tau orbReps = true := by
  unfold checkOrbCovers
  simp only [Bool.and_eq_true]
  refine ⟨h1, checkRange_of_forall _ (1 <<< tau) (fun S hS => ?_)⟩
  have hS' : S < 2 ^ tau := by simpa [Nat.shiftLeft_eq] using hS
  simpa using checkRangeBin_sound _ tau 0 h2 S hS'

/-! ## Fast indexed-orbit wrappers for Kronecker & ZH -/

theorem trieGet_zero_trieMapIdx {tau vd : Nat} {v idx : Trie}
    (hV0 : trieGet vd v 0 = 0) (hI : TrieWF tau idx) (hI0 : trieGet tau idx 0 = 0) :
    trieGet tau (trieMapIdx vd v idx) 0 = 0 := by
  rw [trieGet_trieMapIdx vd v hV0 tau idx hI 0, hI0, hV0]

theorem checkRotInv_trieMapIdx {tau vd : Nat} {v idx : Trie}
    (hV0 : trieGet vd v 0 = 0) (hI : TrieWF tau idx) (hRot : checkRotInv tau idx = true) :
    checkRotInv tau (trieMapIdx vd v idx) = true := by
  unfold checkRotInv
  apply checkRange_of_forall
  intro S hS
  have hS' : S < 2 ^ tau := by simpa [Nat.shiftLeft_eq] using hS
  rw [trieGet_trieMapIdx vd v hV0 tau idx hI (rotR1 tau S),
      trieGet_trieMapIdx vd v hV0 tau idx hI S,
      rotInv_of_checkRotInv hRot S hS']
  simp

def kronStepSym (tau vd : Nat) (vL vR idx : Trie) (S : Nat) : Nat :=
  let fL := fun x => trieGet vd vL (trieGet tau idx x)
  let fR := fun y => trieGet vd vR (trieGet tau idx y)
  ((fL S) <<< 288) + ((fR S) <<< 288) + sumDisjointOp Nat.mul fL fR tau S

theorem kronStepSym_eq {tau vd : Nat} {vL vR idx : Trie}
    (hL0 : trieGet vd vL 0 = 0) (hR0 : trieGet vd vR 0 = 0) (hI : TrieWF tau idx) (S : Nat) :
    kronStepSym tau vd vL vR idx S =
      kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) S := by
  unfold kronStepSym kronStepFn
  dsimp only
  rw [trieGet_trieMapIdx vd vL hL0 tau idx hI S,
      trieGet_trieMapIdx vd vR hR0 tau idx hI S,
      sumSplits_eq_sumDisjointOp Nat.mul Nat.zero_mul Nat.mul_zero tau
        (trieMapIdx vd vL idx) (trieMapIdx vd vR idx)
        (trieWF_trieMapIdx vd vL tau idx hI) (trieWF_trieMapIdx vd vR tau idx hI) S]
  congr 1
  exact (sumDisjointOp_congr Nat.mul tau S
    (fun x _ => trieGet_trieMapIdx vd vL hL0 tau idx hI x)
    (fun y _ => trieGet_trieMapIdx vd vR hR0 tau idx hI y)).symm

theorem kronComb_sym_fast_sound {tau vd ccap M ba bb : Nat} {l r : RepBinTree}
    {vL vR vOut idx : Trie} (orbReps : List Nat)
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronUpper tau ccap (trieMapIdx vd vL idx) l)
    (hKR : KronUpper tau ccap (trieMapIdx vd vR idx) r)
    (hbL : TrieLimbBounded tau M ba (trieMapIdx vd vL idx))
    (hbR : TrieLimbBounded tau M bb (trieMapIdx vd vR idx))
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hI : TrieWF tau idx) (hI0 : trieGet tau idx 0 = 0) (hRot : checkRotInv tau idx = true)
    (hL0 : trieGet vd vL 0 = 0) (hR0 : trieGet vd vR 0 = 0) (hOut0 : trieGet vd vOut 0 = 0)
    (hCov : checkOrbCovers tau orbReps = true)
    (hStep : checkList (fun S => checkPackedLeAux (ccap + 1)
      (kronStepSym tau vd vL vR idx S)
      (trieGet vd vOut (trieGet tau idx S))) orbReps = true) :
    KronUpper tau ccap (trieMapIdx vd vOut idx) (.node l r) := by
  apply kronComb_sym_sound orbReps hba hbb hKL hKR hbL hbR hCap
    (trieWF_trieMapIdx vd vOut tau idx hI)
    (trieGet_zero_trieMapIdx hOut0 hI hI0)
    (checkRotInv_trieMapIdx hL0 hI hRot)
    (checkRotInv_trieMapIdx hR0 hI hRot)
    (checkRotInv_trieMapIdx hOut0 hI hRot)
    hCov
  apply checkList_of_forall
  intro S hS
  have hc := checkList_sound _ orbReps hStep S hS
  rw [← kronStepSym_eq hL0 hR0 hI S, trieGet_trieMapIdx vd vOut hOut0 tau idx hI S]
  exact hc

theorem kronComb_into_sym_sound {tau vd ccap M ba bb : Nat} {l r : RepBinTree}
    {tL tR vOut idx : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronUpper tau ccap tL l) (hKR : KronUpper tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hI : TrieWF tau idx) (hI0 : trieGet tau idx 0 = 0) (hOut0 : trieGet vd vOut 0 = 0)
    (hStep : checkRangeBin (fun S => (S == 0) || checkPackedLeAux (ccap + 1)
      (kronStepFn tau tL tR S) (trieGet vd vOut (trieGet tau idx S))) tau 0 = true) :
    KronUpper tau ccap (trieMapIdx vd vOut idx) (.node l r) := by
  apply kronComb_sound hba hbb hKL hKR hbL hbR hCap
    (trieWF_trieMapIdx vd vOut tau idx hI) (trieGet_zero_trieMapIdx hOut0 hI hI0)
  intro S c hS1 hSlt hc
  have h1 := checkRangeBin_sound _ tau 0 hStep S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp only [Nat.zero_add, hSf, Bool.false_or] at h1
  rw [trieGet_trieMapIdx vd vOut hOut0 tau idx hI S]
  exact checkPackedLeAux_sound (ccap + 1) _ _ h1 c (by omega)

theorem kronUpper_root_sym_refute {tau vd K tOpen ccap M ba bb : Nat}
    {l r : RepBinTree} {vL vR idx : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (heq : canonicalRepHeap tau K = .node l r)
    (hKL : KronUpper tau ccap (trieMapIdx vd vL idx) l)
    (hKR : KronUpper tau ccap (trieMapIdx vd vR idx) r)
    (hbL : TrieLimbBounded tau M ba (trieMapIdx vd vL idx))
    (hbR : TrieLimbBounded tau M bb (trieMapIdx vd vR idx))
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hc : tOpen ≤ ccap)
    (hI : TrieWF tau idx) (hL0 : trieGet vd vL 0 = 0) (hR0 : trieGet vd vR 0 = 0)
    (href : packedPrefixSum (kronStepSym tau vd vL vR idx ((1 <<< tau) - 1)) tOpen * 2 ^ 25 <
            2 ^ (tau * K + wGrind tau K)) :
    ¬ interleavedAdmissible tau K tOpen := by
  apply kronUpper_root_refute hba hbb heq hKL hKR hbL hbR hCap hc
  rwa [← kronStepSym_eq hL0 hR0 hI ((1 <<< tau) - 1)]

/-! ## Dual `KronLower` engine for symmetric positive witnesses -/

def KronLower (tau ccap : Nat) (tbl : Trie) (t : RepBinTree) : Prop :=
  TrieWF tau tbl ∧ trieGet tau tbl 0 = 0 ∧
  (∀ S c, 1 ≤ S → S < 2 ^ tau → c ≤ ccap → kLimb (trieGet tau tbl S) c ≤ repTreeDP tau t S c)

theorem kronExact_implies_lower {tau ccap : Nat} {tbl : Trie} {t : RepBinTree}
    (h : KronExact tau ccap tbl t) : KronLower tau ccap tbl t :=
  ⟨h.1, h.2.1, fun S c hS1 hSlt hc => Nat.le_of_eq (h.2.2 S c hS1 hSlt hc).symm⟩

theorem kronLower_comb_sound {tau ccap M ba bb : Nat} {l r : RepBinTree} {tL tR tbl : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronLower tau ccap tL l) (hKR : KronLower tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hwf : TrieWF tau tbl) (hz : trieGet tau tbl 0 = 0)
    (hstep : ∀ S c, 1 ≤ S → S < 2 ^ tau → c ≤ ccap →
      kLimb (trieGet tau tbl S) c ≤ kLimb (kronStepFn tau tL tR S) c) :
    KronLower tau ccap tbl (.node l r) := by
  refine ⟨hwf, hz, fun S c hS1 hSlt hc => ?_⟩
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  have hK := kLimb_kronStepFn hba hbb hKL.1 hKR.1 hbL hbR hCap S
  have hDomL : ∀ c' ≤ ccap, ∀ x, x < 2 ^ tau → kLimb (trieGet tau tL x) c' ≤ repTreeDP tau l x c' := by
    intro c' hc' x hx
    by_cases hx0 : x = 0
    · subst hx0; rw [hKL.2.1, trieGet_kLimb_zero]; exact Nat.zero_le _
    · exact hKL.2.2 x c' (by omega) hx hc'
  have hDomR : ∀ c' ≤ ccap, ∀ y, y < 2 ^ tau → kLimb (trieGet tau tR y) c' ≤ repTreeDP tau r y c' := by
    intro c' hc' y hy
    by_cases hy0 : y = 0
    · subst hy0; rw [hKR.2.1, trieGet_kLimb_zero]; exact Nat.zero_le _
    · exact hKR.2.2 y c' (by omega) hy hc'
  have hGe : kLimb (kronStepFn tau tL tR S) c ≤ repTreeDP tau (.node l r) S c := by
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
  exact Nat.le_trans (hstep S c hS1 hSlt hc) hGe

theorem kronLower_comb_sym_fast_sound {tau vd ccap M ba bb : Nat} {l r : RepBinTree}
    {vL vR vOut idx : Trie} (orbReps : List Nat)
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronLower tau ccap (trieMapIdx vd vL idx) l)
    (hKR : KronLower tau ccap (trieMapIdx vd vR idx) r)
    (hbL : TrieLimbBounded tau M ba (trieMapIdx vd vL idx))
    (hbR : TrieLimbBounded tau M bb (trieMapIdx vd vR idx))
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hI : TrieWF tau idx) (hI0 : trieGet tau idx 0 = 0) (hRot : checkRotInv tau idx = true)
    (hL0 : trieGet vd vL 0 = 0) (hR0 : trieGet vd vR 0 = 0) (hOut0 : trieGet vd vOut 0 = 0)
    (hCov : checkOrbCovers tau orbReps = true)
    (hStep : checkList (fun S => checkPackedLeAux (ccap + 1)
      (trieGet vd vOut (trieGet tau idx S))
      (kronStepSym tau vd vL vR idx S)) orbReps = true) :
    KronLower tau ccap (trieMapIdx vd vOut idx) (.node l r) := by
  have hwfO := trieWF_trieMapIdx vd vOut tau idx hI
  have hzO := trieGet_zero_trieMapIdx hOut0 hI hI0
  have hRotL := checkRotInv_trieMapIdx hL0 hI hRot
  have hRotR := checkRotInv_trieMapIdx hR0 hI hRot
  have hRotO := checkRotInv_trieMapIdx hOut0 hI hRot
  apply kronLower_comb_sound hba hbb hKL hKR hbL hbR hCap hwfO hzO
  intro S c hS1 hSlt hc
  have hf : ∀ x, x < 2 ^ tau →
      kLimb (trieGet tau (trieMapIdx vd vOut idx) (rotR1 tau x)) c =
      kLimb (trieGet tau (trieMapIdx vd vOut idx) x) c := by
    intro x hx; rw [rotInv_of_checkRotInv hRotO x hx]
  have hg : ∀ x, x < 2 ^ tau →
      kLimb (kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) (rotR1 tau x)) c =
      kLimb (kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) x) c := by
    intro x hx
    rw [kronStepFn_rotR1 hKL.1 hKR.1 (rotInv_of_checkRotInv hRotL) (rotInv_of_checkRotInv hRotR) x hx]
  apply rotInv_le_of_orbReps
    (fun x => kLimb (trieGet tau (trieMapIdx vd vOut idx) x) c)
    (fun x => kLimb (kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) x) c)
    orbReps hCov hf hg _ S hS1 hSlt
  intro s hs
  have hChk := checkList_sound _ orbReps hStep s hs
  rw [trieGet_trieMapIdx vd vOut hOut0 tau idx hI s, ← kronStepSym_eq hL0 hR0 hI s]
  exact checkPackedLeAux_sound (ccap + 1) _ _ hChk c (by omega)

theorem kronLower_shiftTree1 {tau ccap : Nat} {tbl : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hK : KronLower tau ccap tbl t)
    (hInv : checkRotInv tau tbl = true) :
    KronLower tau ccap tbl (shiftTree1 tau t) := by
  refine ⟨hK.1, hK.2.1, fun S c hS1 hSlt hc => ?_⟩
  rw [repTreeDP_shiftTree1 tau t ht S c hSlt, ← rotInv_of_checkRotInv hInv S hSlt]
  exact hK.2.2 (rotR1 tau S) c (rotR1_ne_zero hS1 hSlt) (rotR1_lt tau S) hc

theorem kronLower_of_rotInv {tau ccap : Nat} (htau : 1 ≤ tau) {tbl : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hK : KronLower tau ccap tbl t)
    (hInv : checkRotInv tau tbl = true) :
    ∀ sh : Nat, KronLower tau ccap tbl (shiftTree tau sh t)
  | 0 => hK
  | sh + 1 =>
      kronLower_shiftTree1 (allLabelsBelow_shiftTree htau t ht sh)
        (kronLower_of_rotInv htau ht hK hInv sh) hInv

theorem kronLower_sym_admissible {tau vd K tOpen ccap M ba bb : Nat}
    {l r : RepBinTree} {vL vR idx : Trie}
    (htau : 1 ≤ tau) (hK1 : 1 ≤ K) (hcap : tau * 2 ^ K ≤ 2 ^ 20) (hwg : wGrind tau K ≤ 25)
    (hba : 0 < ba) (hbb : 0 < bb)
    (heq : canonicalRepHeap tau K = .node l r)
    (hKL : KronLower tau ccap (trieMapIdx vd vL idx) l)
    (hKR : KronLower tau ccap (trieMapIdx vd vR idx) r)
    (hbL : TrieLimbBounded tau M ba (trieMapIdx vd vL idx))
    (hbR : TrieLimbBounded tau M bb (trieMapIdx vd vR idx))
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hc : tOpen ≤ ccap)
    (hI : TrieWF tau idx) (hL0 : trieGet vd vL 0 = 0) (hR0 : trieGet vd vR 0 = 0)
    (hwit : 2 ^ (tau * K + wGrind tau K) ≤
            packedPrefixSum (kronStepSym tau vd vL vR idx ((1 <<< tau) - 1)) tOpen * 2 ^ 25) :
    interleavedAdmissible tau K tOpen := by
  refine ⟨htau, hK1, hcap, hwg, ?_⟩
  have hS1 : 1 ≤ (1 <<< tau) - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h2 : 2 ≤ 2 ^ tau := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) htau
    omega
  have hSlt : (1 <<< tau) - 1 < 2 ^ tau := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have hKt := kLimb_kronStepFn hba hbb hKL.1 hKR.1 hbL hbR hCap
  have hDomL : ∀ c' ≤ ccap, ∀ x, x < 2 ^ tau →
      kLimb (trieGet tau (trieMapIdx vd vL idx) x) c' ≤ repTreeDP tau l x c' := by
    intro c' hc' x hx
    by_cases hx0 : x = 0
    · subst hx0; rw [hKL.2.1, trieGet_kLimb_zero]; exact Nat.zero_le _
    · exact hKL.2.2 x c' (by omega) hx hc'
  have hDomR : ∀ c' ≤ ccap, ∀ y, y < 2 ^ tau →
      kLimb (trieGet tau (trieMapIdx vd vR idx) y) c' ≤ repTreeDP tau r y c' := by
    intro c' hc' y hy
    by_cases hy0 : y = 0
    · subst hy0; rw [hKR.2.1, trieGet_kLimb_zero]; exact Nat.zero_le _
    · exact hKR.2.2 y c' (by omega) hy hc'
  have hSf : (((1 <<< tau) - 1) == 0) = false :=
    Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  have hcnt : packedPrefixSum (kronStepSym tau vd vL vR idx ((1 <<< tau) - 1)) tOpen ≤
      interleavedCumCount tau K tOpen := by
    unfold interleavedCumCount
    rw [kronStepSym_eq hL0 hR0 hI ((1 <<< tau) - 1), heq, packedPrefixSum_eq_sumOverCNat]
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
        · exact Nat.add_le_add (hDomL c' (by omega) _ hSlt) (hDomR c' (by omega) _ hSlt)
        · apply sumOverCNat_mono (c' + 1); intro cL hcL
          exact sumDisjointOp_mono Nat.mul Nat.mul _ _ _ _ (fun _ _ _ _ ha hb => Nat.mul_le_mul ha hb)
            tau ((1 <<< tau) - 1) (hDomL cL (by omega)) (hDomR (c' + 1 - cL) (by omega))
  exact Nat.le_trans hwit (Nat.mul_le_mul_right _ hcnt)

theorem kronLower_into_sym_sound {tau vd ccap M ba bb : Nat} {l r : RepBinTree}
    {tL tR vOut idx : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronLower tau ccap tL l) (hKR : KronLower tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hI : TrieWF tau idx) (hI0 : trieGet tau idx 0 = 0) (hOut0 : trieGet vd vOut 0 = 0)
    (hStep : checkRangeBin (fun S => (S == 0) || checkPackedLeAux (ccap + 1)
      (trieGet vd vOut (trieGet tau idx S)) (kronStepFn tau tL tR S)) tau 0 = true) :
    KronLower tau ccap (trieMapIdx vd vOut idx) (.node l r) := by
  apply kronLower_comb_sound hba hbb hKL hKR hbL hbR hCap
    (trieWF_trieMapIdx vd vOut tau idx hI) (trieGet_zero_trieMapIdx hOut0 hI hI0)
  intro S c hS1 hSlt hc
  have h1 := checkRangeBin_sound _ tau 0 hStep S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp only [Nat.zero_add, hSf, Bool.false_or] at h1
  rw [trieGet_trieMapIdx vd vOut hOut0 tau idx hI S]
  exact checkPackedLeAux_sound (ccap + 1) _ _ h1 c (by omega)

/-! ## Fast canonical heap unfolding & modulo-period shift helpers -/

theorem repBuildHeapOctave_succ (tau h n start : Nat) :
    repBuildHeapOctave tau (h + 1) n start =
      if n ≤ 2 ^ (h + 1) + 2 ^ h then
        .node (repBuildHeapOctave tau h (n - 2 ^ h) start) (repPerfect tau h (start + (n - 2 ^ h)))
      else
        .node (repPerfect tau (h + 1) start)
          (repBuildHeapOctave tau h (n - 2 ^ (h + 1)) (start + 2 ^ (h + 1))) := rfl

theorem shiftTree_node (tau : Nat) (l r : RepBinTree) :
    ∀ sh, shiftTree tau sh (.node l r) = .node (shiftTree tau sh l) (shiftTree tau sh r)
  | 0 => rfl
  | sh + 1 => by simp only [shiftTree, shiftTree1, shiftTree_node tau l r sh]

theorem shiftTree_leaf (tau r : Nat) (hr : r < tau) :
    ∀ sh, shiftTree tau sh (.leaf r) = .leaf ((r + sh) % tau)
  | 0 => by simp [shiftTree, Nat.mod_eq_of_lt hr]
  | sh + 1 => by
      simp only [shiftTree, shiftTree1, shiftTree_leaf tau r hr sh]
      congr 1
      rw [Nat.mod_add_mod, Nat.add_assoc]

theorem shiftTree_eq_shift_mod {tau : Nat} (htau : 1 ≤ tau) :
    ∀ (t : RepBinTree), AllLabelsBelow tau t → ∀ sh, shiftTree tau sh t = shiftTree tau (sh % tau) t
  | .leaf r, hr, sh => by
      rw [shiftTree_leaf tau r hr sh, shiftTree_leaf tau r hr (sh % tau)]
      congr 1
      rw [Nat.add_mod r (sh % tau), Nat.mod_eq_of_lt (Nat.mod_lt sh (by omega)), ← Nat.add_mod r sh]
  | .node l r, ⟨hl, hr⟩, sh => by
      rw [shiftTree_node, shiftTree_node,
          shiftTree_eq_shift_mod htau l hl sh, shiftTree_eq_shift_mod htau r hr sh]

theorem repPerfect_eq_shift_mod (tau : Nat) (htau : 1 ≤ tau) (h start : Nat) :
    repPerfect tau h start = shiftTree tau (start % tau) (repPerfect tau h 0) := by
  rw [repPerfect_eq_shift tau htau h start]
  exact shiftTree_eq_shift_mod htau (repPerfect tau h 0) (allLabelsBelow_repPerfect htau h 0) start

/-! ## Zero-reallocation literal-rotation & fast `checkRangeBin` wrappers -/

theorem trieGet_of_not_lt : ∀ (d : Nat) (t : Trie) (x : Nat),
    TrieWF d t → ¬ (x < 2 ^ d) → trieGet d t x = 0
  | 0, .nil, _, _, _ => rfl
  | 0, .val _, x, _, hx => by
      have hne : x ≠ 0 := fun h => hx (by subst h; decide)
      have hbf : (x == 0) = false := Bool.eq_false_iff.mpr (fun e => hne (Nat.beq_eq.mp e))
      simp [trieGet, hbf]
  | 0, .node _ _, _, hw, _ => False.elim hw
  | _ + 1, .nil, _, _, _ => rfl
  | _ + 1, .val _, _, hw, _ => False.elim hw
  | d + 1, .node l r, x, ⟨hl, hr⟩, hx => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      simp only [trieGet]
      split
      · exact trieGet_of_not_lt d l (x / 2) hl (by omega)
      · exact trieGet_of_not_lt d r (x / 2) hr (by omega)

theorem checkOrbCovers_bin_with_set (tau : Nat) (orbReps : List Nat) (orbSet : Trie)
    (hEq : trieSetList tau orbReps = orbSet)
    (h1 : checkList (fun r => decide (1 ≤ r ∧ r < 1 <<< tau)) orbReps = true)
    (h2 : checkRangeBin (fun S => (S == 0) || anyUpTo tau (fun k => trieGet tau orbSet (rotL tau k S) == 1)) tau 0 = true) :
    checkOrbCovers tau orbReps = true := by
  apply checkOrbCovers_of_bin tau orbReps h1
  rwa [hEq]

theorem zhUpper_trieRotL {tau : Nat} (htau : 1 ≤ tau) {tbl : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hZ : ZHUpper tau tbl t) :
    ∀ sh : Nat, ZHUpper tau (trieRotL tau sh tbl) (shiftTree tau sh t)
  | 0 => zhUpper_le_trie hZ (trieWF_trieRotL tau 0 tbl) (fun S _ hSlt => by
      rw [trieRotL, trieGet_trieOfFn tau _ S hSlt]; simp [rotR, Nat.mod_eq_of_lt hSlt])
  | sh + 1 => zhUpper_shiftTree1 (allLabelsBelow_shiftTree htau t ht sh)
      (zhUpper_trieRotL htau ht hZ sh) (trieWF_trieRotL tau (sh + 1) tbl) (fun S _ hSlt => by
        rw [trieRotL, trieGet_trieOfFn tau _ (rotR1 tau S) (rotR1_lt tau S),
            trieRotL, trieGet_trieOfFn tau _ S hSlt, rotR_succ_inner]
        exact Nat.le_refl _)

theorem zhUpper_of_rotCheck {tau sh : Nat} (htau : 1 ≤ tau) {tbl tblRot : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hZ : ZHUpper tau tbl t) (hwf : TrieWF tau tblRot)
    (hrot : checkRangeBin (fun S => (S == 0) || decide (trieGet tau tbl (rotR tau sh S) ≤ trieGet tau tblRot S)) tau 0 = true) :
    ZHUpper tau tblRot (shiftTree tau sh t) := by
  apply zhUpper_le_trie (zhUpper_trieRotL htau ht hZ sh) hwf
  intro S _ hSlt
  rw [trieRotL, trieGet_trieOfFn tau _ S hSlt]
  have h1 := checkRangeBin_sound _ tau 0 hrot S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp only [Nat.zero_add, hSf, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

theorem zhComb_check {tau : Nat} (htau : 1 ≤ tau) {l r : RepBinTree} {tL tR tbl : Trie}
    (hZL : ZHUpper tau tL l) (hZR : ZHUpper tau tR r) (hwf : TrieWF tau tbl)
    (hStep : checkRangeBin (fun S => (S == 0) || decide (zhStepFn tau tL tR S ≤ trieGet tau tbl S)) tau 0 = true) :
    ZHUpper tau tbl (.node l r) := by
  apply zhComb_sound htau hZL hZR hwf
  intro S _ hSlt
  have h1 := checkRangeBin_sound _ tau 0 hStep S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp only [Nat.zero_add, hSf, Bool.false_or, decide_eq_true_eq] at h1
  exact h1

theorem zhUpper_leaf0_check (tau : Nat) (htau : 1 ≤ tau) (tbl : Trie)
    (hwf : TrieWF tau tbl) (hle : pow2_80 ≤ trieGet tau tbl 1) :
    ZHUpper tau tbl (.leaf 0) := by
  apply zhUpper_le_trie (zhLeaf_sound tau 0 htau) hwf
  intro S _ hSlt
  rw [zhLeaf, trieGet_trieOfFn tau _ S hSlt]
  by_cases hS : S = 1
  · subst hS; simpa using hle
  · simp [hS]

theorem kronLeaf0_sound_check {tau ccap M ba : Nat} (htau : 1 ≤ tau) (hba : 1 < ba) (hM : 1 ≤ M)
    (tbl : Trie) (hwf : TrieWF tau tbl)
    (h1 : trieGet tau tbl 1 = 1)
    (h0 : checkRangeBin (fun S => (S == 1) || (trieGet tau tbl S == 0)) tau 0 = true) :
    KronExact tau ccap tbl (.leaf 0) ∧ TrieLimbBounded tau M ba tbl := by
  have hEq : ∀ S, trieGet tau tbl S = trieGet tau (kronLeaf tau 0) S := by
    intro S
    by_cases hSlt : S < 2 ^ tau
    · rw [kronLeaf, trieGet_trieOfFn tau _ S hSlt]
      by_cases hS : S = 1
      · subst hS; simpa using h1
      · have hc := checkRangeBin_sound _ tau 0 h0 S hSlt
        have hSf : (S == 1) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
        simp only [Nat.zero_add, hSf, Bool.false_or, beq_iff_eq] at hc
        simp [hS, hc]
    · rw [trieGet_of_not_lt tau tbl S hwf hSlt, trieGet_of_not_lt tau (kronLeaf tau 0) S (trieWF_trieOfFn tau _) hSlt]
  have hK := kronLeaf_sound tau 0 ccap htau
  have hB := kronLeaf_bounded tau 0 M ba hba hM
  refine ⟨⟨hwf, by rw [hEq 0]; exact hK.2.1, fun S c hS1 hSlt hc => by rw [hEq S]; exact hK.2.2 S c hS1 hSlt hc⟩,
          fun S => by rw [hEq S]; exact hB S⟩

theorem kronExact_of_rotCheck {tau sh ccap M ba : Nat} (htau : 1 ≤ tau) (hba : 0 < ba)
    {tbl tblRot : Trie} {t : RepBinTree}
    (ht : AllLabelsBelow tau t) (hK : KronExact tau ccap tbl t) (hb : TrieLimbBounded tau M ba tbl)
    (hwf : TrieWF tau tblRot) (hz : trieGet tau tblRot 0 = 0)
    (hrot : checkRangeBin (fun S => (S == 0) || (trieGet tau tblRot S == trieGet tau tbl (rotR tau sh S))) tau 0 = true) :
    KronExact tau ccap tblRot (shiftTree tau sh t) ∧ TrieLimbBounded tau M ba tblRot := by
  have hEq : ∀ S, 1 ≤ S → S < 2 ^ tau → trieGet tau tblRot S = trieGet tau tbl (rotR tau sh S) := by
    intro S _ hSlt
    have h1 := checkRangeBin_sound _ tau 0 hrot S hSlt
    have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
    simp only [Nat.zero_add, hSf, Bool.false_or, beq_iff_eq] at h1
    exact h1
  refine ⟨⟨hwf, hz, fun S c hS1 hSlt hc => ?_⟩, fun S => ?_⟩
  · rw [repTreeDP_shiftTree tau htau t ht sh S c hSlt, hEq S hS1 hSlt]
    exact hK.2.2 (rotR tau sh S) c (rotR_ne_zero tau hS1 hSlt) (rotR_lt tau sh S) hc
  · by_cases hSlt : S < 2 ^ tau
    · by_cases hS0 : S = 0
      · subst hS0; rw [hz]
        exact ⟨pow_pos_of_pos kBase_pos M, fun c => by rw [trieGet_kLimb_zero]; exact hba⟩
      · rw [hEq S (by omega) hSlt]; exact hb (rotR tau sh S)
    · rw [trieGet_of_not_lt tau tblRot S hwf hSlt]
      exact ⟨pow_pos_of_pos kBase_pos M, fun c => by rw [trieGet_kLimb_zero]; exact hba⟩

theorem kronExactComb_check_eq {tau ccap M ba bb : Nat} {l r : RepBinTree} {tL tR tbl : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronExact tau ccap tL l) (hKR : KronExact tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hwf : TrieWF tau tbl) (hz : trieGet tau tbl 0 = 0)
    (hStep : checkRangeBin (fun S => (S == 0) ||
      (kronStepFn tau tL tR S == trieGet tau tbl S)) tau 0 = true) :
    KronExact tau ccap tbl (.node l r) := by
  apply kronExactComb_sound hba hbb hKL hKR hbL hbR hCap hwf hz
  intro S c _ hSlt _
  have h1 := checkRangeBin_sound _ tau 0 hStep S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp only [Nat.zero_add, hSf, Bool.false_or, beq_iff_eq] at h1
  rw [h1]

theorem kronExactComb_check_limbs {tau ccap M ba bb : Nat} {l r : RepBinTree} {tL tR tbl : Trie}
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronExact tau ccap tL l) (hKR : KronExact tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hwf : TrieWF tau tbl) (hz : trieGet tau tbl 0 = 0)
    (hStep : checkRangeBin (fun S => (S == 0) || checkPackedEqAux (ccap + 1)
      (kronStepFn tau tL tR S) (trieGet tau tbl S)) tau 0 = true) :
    KronExact tau ccap tbl (.node l r) := by
  apply kronExactComb_sound hba hbb hKL hKR hbL hbR hCap hwf hz
  intro S c _ hSlt hc
  have h1 := checkRangeBin_sound _ tau 0 hStep S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp only [Nat.zero_add, hSf, Bool.false_or] at h1
  exact checkPackedEqAux_sound (ccap + 1) _ _ h1 c (by omega)

theorem seqExact_succ_check_eq {tau r ccap M ba bb : Nat} {tPrev tSub tOut : Trie} {sub : RepBinTree}
    (hr : 1 ≤ r)
    (hPrev : SeqExact tau r ccap tPrev sub) (hSub : KronExact tau ccap tSub sub)
    (hbP : TrieLimbBounded tau M ba tPrev) (hbS : TrieLimbBounded tau M bb tSub)
    (hCap : (2 ^ tau) * (M * (ba * bb)) < kBase)
    (hwf : TrieWF tau tOut) (hz : trieGet tau tOut 0 = 0)
    (hStep : checkRangeBin (fun S => (S == 0) ||
      (sumSplits Nat.mul tau tPrev tSub S == trieGet tau tOut S)) tau 0 = true) :
    SeqExact tau (r + 1) ccap tOut sub := by
  have hSeq := seqExact_succ hr hPrev hSub hbP hbS hCap
  refine ⟨hwf, hz, fun S c hS1 hSlt hc => ?_⟩
  have h1 := checkRangeBin_sound _ tau 0 hStep S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp only [Nat.zero_add, hSf, Bool.false_or, beq_iff_eq] at h1
  have hBase := hSeq.2.2 S c hS1 hSlt hc
  rw [seqStepTrie, trieGet_trieOfFn tau _ S hSlt, h1] at hBase
  exact hBase

/-! ## Literal powers & divide-and-conquer packed limb checkers -/

def p280Lit : Nat := 0x100000000000000000000
def p280m1Lit : Nat := 0xffffffffffffffffffff

theorem p280Lit_eq : p280Lit = pow2_80 := by
  unfold p280Lit pow2_80; decide +kernel

def zhMulLit (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else (a * b + p280m1Lit) / p280Lit

theorem zhMulLit_eq (a b : Nat) : zhMulLit a b = zhMulOp a b := by
  unfold zhMulLit
  by_cases ha : a = 0
  · subst ha; simp [zhMulOp_zero_left]
  · by_cases hb : b = 0
    · subst hb; simp [zhMulOp_zero_right]
    · have haf : (a == 0) = false := Bool.eq_false_iff.mpr (fun e => ha (Nat.beq_eq.mp e))
      have hbf : (b == 0) = false := Bool.eq_false_iff.mpr (fun e => hb (Nat.beq_eq.mp e))
      simp only [haf, hbf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, zhMulOp]
      have hp : p280Lit = pow2_80 := p280Lit_eq
      have hm : p280m1Lit = pow2_80 - 1 := by unfold p280m1Lit pow2_80; decide +kernel
      rw [hp, hm]
      have hsub : a * b + (pow2_80 - 1) = a * b + pow2_80 - 1 := by
        have hpos : 0 < pow2_80 := by unfold pow2_80; decide +kernel
        omega
      rw [hsub]

def mulFast (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else a * b

theorem mulFast_eq (a b : Nat) : mulFast a b = a * b := by
  unfold mulFast
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have haf : (a == 0) = false := Bool.eq_false_iff.mpr (fun e => ha (Nat.beq_eq.mp e))
      have hbf : (b == 0) = false := Bool.eq_false_iff.mpr (fun e => hb (Nat.beq_eq.mp e))
      simp [haf, hbf]

def k1Lit : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000
def k2Lit : Nat := k1Lit * k1Lit
def k4Lit : Nat := k2Lit * k2Lit
def k8Lit : Nat := k4Lit * k4Lit
def k16Lit : Nat := k8Lit * k8Lit
def k32Lit : Nat := k16Lit * k16Lit
def k64Lit : Nat := k32Lit * k32Lit
def k92Lit : Nat := k64Lit * k16Lit * k8Lit * k4Lit
def k100Lit : Nat := k64Lit * k32Lit * k4Lit
def k101Lit : Nat := k100Lit * k1Lit

theorem k1Lit_eq : k1Lit = kBase ^ 1 := by unfold k1Lit kBase; decide +kernel
theorem k2Lit_eq : k2Lit = kBase ^ 2 := by
  unfold k2Lit; rw [k1Lit_eq, ← Nat.pow_add]
theorem k4Lit_eq : k4Lit = kBase ^ 4 := by
  unfold k4Lit; rw [k2Lit_eq, ← Nat.pow_add]
theorem k8Lit_eq : k8Lit = kBase ^ 8 := by
  unfold k8Lit; rw [k4Lit_eq, ← Nat.pow_add]
theorem k16Lit_eq : k16Lit = kBase ^ 16 := by
  unfold k16Lit; rw [k8Lit_eq, ← Nat.pow_add]
theorem k32Lit_eq : k32Lit = kBase ^ 32 := by
  unfold k32Lit; rw [k16Lit_eq, ← Nat.pow_add]
theorem k64Lit_eq : k64Lit = kBase ^ 64 := by
  unfold k64Lit; rw [k32Lit_eq, ← Nat.pow_add]
theorem k92Lit_eq : k92Lit = kBase ^ 92 := by
  unfold k92Lit; rw [k64Lit_eq, k16Lit_eq, k8Lit_eq, k4Lit_eq, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
theorem k100Lit_eq : k100Lit = kBase ^ 100 := by
  unfold k100Lit; rw [k64Lit_eq, k32Lit_eq, k4Lit_eq, ← Nat.pow_add, ← Nat.pow_add]
theorem k101Lit_eq : k101Lit = kBase ^ 101 := by
  unfold k101Lit; rw [k100Lit_eq, k1Lit_eq, ← Nat.pow_add]

private theorem mod_mul_mod_left' (a B P : Nat) : (a % (B * P)) % B = a % B := by
  have hdiv := Nat.div_add_mod a (B * P)
  have hEq : a % (B * P) + B * (P * (a / (B * P))) = a := by
    rw [← Nat.mul_assoc]; omega
  conv => rhs; rw [← hEq]
  rw [Nat.add_mul_mod_self_left]

private theorem mod_mul_left_div_self' (a B P : Nat) (hB : 0 < B) (hP : 0 < P) :
    (a % (B * P)) / B = (a / B) % P := by
  have hdivB : B * (a / B) + a % B = a := Nat.div_add_mod a B
  have hdivP : P * ((a / B) / P) + (a / B) % P = a / B := Nat.div_add_mod (a / B) P
  have hmodB : a % B < B := Nat.mod_lt a hB
  have hmodP : (a / B) % P < P := Nat.mod_lt (a / B) hP
  have hrem : B * ((a / B) % P) + a % B < B * P := by
    have h1 : B * ((a / B) % P) + B ≤ B * P := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left B hmodP
    omega
  have ha : B * ((a / B) % P) + a % B + (B * P) * ((a / B) / P) = a := by
    calc B * ((a / B) % P) + a % B + (B * P) * ((a / B) / P)
        = B * (P * ((a / B) / P) + (a / B) % P) + a % B := by
            rw [Nat.mul_add, Nat.mul_assoc]; omega
      _ = B * (a / B) + a % B := by rw [hdivP]
      _ = a := hdivB
  have hmod : a % (B * P) = B * ((a / B) % P) + a % B := by
    conv => lhs; rw [← ha]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
  rw [hmod, Nat.mul_add_div hB, Nat.div_eq_of_lt hmodB, Nat.add_zero]

theorem kLimb_mod_kBase_pow : ∀ (m a c : Nat), c < m → kLimb (a % kBase ^ m) c = kLimb a c
  | 0, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | m + 1, a, 0, _ => by
      simp only [kLimb]
      rw [Nat.pow_succ, Nat.mul_comm, mod_mul_mod_left']
  | m + 1, a, c + 1, hc => by
      simp only [kLimb]
      rw [Nat.pow_succ, Nat.mul_comm, mod_mul_left_div_self' a kBase (kBase ^ m) kBase_pos (pow_pos_of_pos kBase_pos m)]
      exact kLimb_mod_kBase_pow m (a / kBase) c (by omega)

theorem kLimb_div_kBase_pow : ∀ (m a c : Nat), kLimb (a / kBase ^ m) c = kLimb a (m + c)
  | 0, a, c => by simp [Nat.zero_add]
  | m + 1, a, c => by
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, kLimb_div_kBase_pow m (a / kBase) c]
      have : m + 1 + c = (m + c) + 1 := by omega
      rw [this]; rfl

theorem kLimb_zero_of_lt {M x : Nat} (hx : x < kBase ^ M) {c : Nat} (hc : M ≤ c) :
    kLimb x c = 0 := by
  have hEq : c = M + (c - M) := by omega
  rw [hEq, ← kLimb_div_kBase_pow, Nat.div_eq_of_lt hx, trieGet_kLimb_zero]

def eqModPow (K a b : Nat) : Bool :=
  if a == b then true else a % K == b % K

theorem eqModPow_sound {M K : Nat} (hK : K = kBase ^ M) {a b : Nat}
    (h : eqModPow K a b = true) : ∀ c, c < M → kLimb a c = kLimb b c := by
  intro c hc
  unfold eqModPow at h
  by_cases hab : a == b
  · have := Nat.beq_eq.mp hab; subst this; rfl
  · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
    simp only [habf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
    rw [← kLimb_mod_kBase_pow M a c hc, ← kLimb_mod_kBase_pow M b c hc, ← hK, h]

theorem kronExactComb_check_eqPow {tau ccap M K ba bb : Nat} {l r : RepBinTree}
    {tL tR tOut : Trie} (hba : 0 < ba) (hbb : 0 < bb)
    (hM : M = ccap + 1) (hK : K = kBase ^ M)
    (hKL : KronExact tau ccap tL l) (hKR : KronExact tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hwf : TrieWF tau tOut) (hz : trieGet tau tOut 0 = 0)
    (hStep : checkRangeBin (fun S => (S == 0) ||
      eqModPow K (kronStepFn tau tL tR S) (trieGet tau tOut S)) tau 0 = true) :
    KronExact tau ccap tOut (.node l r) := by
  apply kronExactComb_sound hba hbb hKL hKR hbL hbR hCap hwf hz
  intro S c hS1 hSlt hc
  have h1 := checkRangeBin_sound _ tau 0 hStep S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp only [Nat.zero_add, hSf, Bool.false_or] at h1
  exact eqModPow_sound hK h1 c (by omega)

def le1 (a b : Nat) : Bool :=
  if a == 0 || a == b then true else decide (a % k1Lit ≤ b % k1Lit)

theorem le1_sound (a b : Nat) (h : le1 a b = true) :
    ∀ c, c < 1 → kLimb a c ≤ kLimb b c := by
  intro c hc
  have hc0 : c = 0 := by omega
  subst hc0
  unfold le1 at h
  by_cases ha0 : a == 0
  · have := Nat.beq_eq.mp ha0; subst this; rw [trieGet_kLimb_zero]; exact Nat.zero_le _
  · by_cases hab : a == b
    · have := Nat.beq_eq.mp hab; subst this; exact Nat.le_refl _
    · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
      have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
      simp only [ha0f, habf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      simp only [kLimb]
      rw [← Nat.pow_one kBase, ← k1Lit_eq]; exact h

def leSplit (K : Nat) (fL fR : Nat → Nat → Bool) (a b : Nat) : Bool :=
  if a == 0 || a == b then true else fL (a % K) (b % K) && fR (a / K) (b / K)

theorem leSplit_sound {m n K : Nat} {fL fR : Nat → Nat → Bool}
    (hK : K = kBase ^ m)
    (hfL : ∀ x y, fL x y = true → ∀ c, c < m → kLimb x c ≤ kLimb y c)
    (hfR : ∀ x y, fR x y = true → ∀ c, c < n → kLimb x c ≤ kLimb y c)
    (a b : Nat) (h : leSplit K fL fR a b = true) :
    ∀ c, c < m + n → kLimb a c ≤ kLimb b c := by
  intro c hc
  unfold leSplit at h
  by_cases ha0 : a == 0
  · have := Nat.beq_eq.mp ha0; subst this; rw [trieGet_kLimb_zero]; exact Nat.zero_le _
  · by_cases hab : a == b
    · have := Nat.beq_eq.mp hab; subst this; exact Nat.le_refl _
    · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
      have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
      simp only [ha0f, habf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases hcm : c < m
      · rw [← kLimb_mod_kBase_pow m a c hcm, ← kLimb_mod_kBase_pow m b c hcm, ← hK]
        exact hfL (a % K) (b % K) h.1 c hcm
      · have hEq : c = m + (c - m) := by omega
        rw [hEq, ← kLimb_div_kBase_pow m a (c - m), ← kLimb_div_kBase_pow m b (c - m), ← hK]
        exact hfR (a / K) (b / K) h.2 (c - m) (by omega)

def le2 : Nat → Nat → Bool := leSplit k1Lit le1 le1
def le4 : Nat → Nat → Bool := leSplit k2Lit le2 le2
def le5 : Nat → Nat → Bool := leSplit k4Lit le4 le1
def le8 : Nat → Nat → Bool := leSplit k4Lit le4 le4
def le16 : Nat → Nat → Bool := leSplit k8Lit le8 le8
def le28 : Nat → Nat → Bool := leSplit k16Lit le16 (leSplit k8Lit le8 le4)
def le32 : Nat → Nat → Bool := leSplit k16Lit le16 le16
def le36 : Nat → Nat → Bool := leSplit k32Lit le32 le4
def le37 : Nat → Nat → Bool := leSplit k32Lit le32 le5
def le64 : Nat → Nat → Bool := leSplit k32Lit le32 le32
def le92 : Nat → Nat → Bool := leSplit k64Lit le64 le28
def le100 : Nat → Nat → Bool := leSplit k64Lit le64 le36
def le101 : Nat → Nat → Bool := leSplit k64Lit le64 le37

theorem le2_sound : ∀ a b, le2 a b = true → ∀ c, c < 2 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k1Lit_eq le1_sound le1_sound
theorem le4_sound : ∀ a b, le4 a b = true → ∀ c, c < 4 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k2Lit_eq le2_sound le2_sound
theorem le5_sound : ∀ a b, le5 a b = true → ∀ c, c < 5 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k4Lit_eq le4_sound le1_sound
theorem le8_sound : ∀ a b, le8 a b = true → ∀ c, c < 8 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k4Lit_eq le4_sound le4_sound
theorem le16_sound : ∀ a b, le16 a b = true → ∀ c, c < 16 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k8Lit_eq le8_sound le8_sound
theorem le28_sound : ∀ a b, le28 a b = true → ∀ c, c < 28 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k16Lit_eq le16_sound (leSplit_sound k8Lit_eq le8_sound le4_sound)
theorem le32_sound : ∀ a b, le32 a b = true → ∀ c, c < 32 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k16Lit_eq le16_sound le16_sound
theorem le36_sound : ∀ a b, le36 a b = true → ∀ c, c < 36 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k32Lit_eq le32_sound le4_sound
theorem le37_sound : ∀ a b, le37 a b = true → ∀ c, c < 37 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k32Lit_eq le32_sound le5_sound
theorem le64_sound : ∀ a b, le64 a b = true → ∀ c, c < 64 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k32Lit_eq le32_sound le32_sound
theorem le92_sound : ∀ a b, le92 a b = true → ∀ c, c < 92 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k64Lit_eq le64_sound le28_sound
theorem le100_sound : ∀ a b, le100 a b = true → ∀ c, c < 100 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k64Lit_eq le64_sound le36_sound
theorem le101_sound : ∀ a b, le101 a b = true → ∀ c, c < 101 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k64Lit_eq le64_sound le37_sound

def chk1 (ba x : Nat) : Bool :=
  decide (x < ba)

theorem chk1_sound (ba : Nat) (hle : ba ≤ kBase) (x : Nat) (h : chk1 ba x = true) :
    x < kBase ^ 1 ∧ ∀ c, c < 1 → kLimb x c < ba := by
  have hx : x < ba := of_decide_eq_true h
  have hxk : x < kBase := Nat.lt_of_lt_of_le hx hle
  refine ⟨by simpa using hxk, fun c hc => ?_⟩
  have hc0 : c = 0 := by omega
  subst hc0; simp only [kLimb, Nat.mod_eq_of_lt hxk]; exact hx

def chkSplit (K : Nat) (fL fR : Nat → Bool) (x : Nat) : Bool :=
  if x == 0 then true else fL (x % K) && fR (x / K)

theorem chkSplit_sound {m n K ba : Nat} {fL fR : Nat → Bool}
    (hK : K = kBase ^ m) (hba : 0 < ba)
    (hfL : ∀ y, fL y = true → y < kBase ^ m ∧ ∀ c, c < m → kLimb y c < ba)
    (hfR : ∀ y, fR y = true → y < kBase ^ n ∧ ∀ c, c < n → kLimb y c < ba)
    (x : Nat) (h : chkSplit K fL fR x = true) :
    x < kBase ^ (m + n) ∧ ∀ c, c < m + n → kLimb x c < ba := by
  unfold chkSplit at h
  by_cases hx0 : x == 0
  · have := Nat.beq_eq.mp hx0; subst this
    exact ⟨pow_pos_of_pos kBase_pos _, fun c _ => by rw [trieGet_kLimb_zero]; exact hba⟩
  · have hx0f : (x == 0) = false := Bool.eq_false_iff.mpr hx0
    simp only [hx0f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    rcases hfR (x / K) h.2 with ⟨hq, hcR⟩
    rcases hfL (x % K) h.1 with ⟨hr, hcL⟩
    have hlt : x < kBase ^ (m + n) := by
      have hdiv := Nat.div_add_mod x K
      have hKpos : 0 < K := by rw [hK]; exact pow_pos_of_pos kBase_pos m
      have hmodlt : x % K < kBase ^ m := by rw [← hK]; exact Nat.mod_lt x hKpos
      have hmul : kBase ^ m * (x / K + 1) ≤ kBase ^ m * kBase ^ n :=
        Nat.mul_le_mul_left _ hq
      rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hmul
      rw [← hK] at hmul
      omega
    refine ⟨hlt, fun c hc => ?_⟩
    by_cases hcm : c < m
    · rw [← kLimb_mod_kBase_pow m x c hcm, ← hK]; exact hcL c hcm
    · have hEq : c = m + (c - m) := by omega
      rw [hEq, ← kLimb_div_kBase_pow m x (c - m), ← hK]; exact hcR (c - m) (by omega)

def chk2 (ba : Nat) : Nat → Bool := chkSplit k1Lit (chk1 ba) (chk1 ba)
def chk4 (ba : Nat) : Nat → Bool := chkSplit k2Lit (chk2 ba) (chk2 ba)
def chk5 (ba : Nat) : Nat → Bool := chkSplit k4Lit (chk4 ba) (chk1 ba)
def chk8 (ba : Nat) : Nat → Bool := chkSplit k4Lit (chk4 ba) (chk4 ba)
def chk16 (ba : Nat) : Nat → Bool := chkSplit k8Lit (chk8 ba) (chk8 ba)
def chk28 (ba : Nat) : Nat → Bool := chkSplit k16Lit (chk16 ba) (chkSplit k8Lit (chk8 ba) (chk4 ba))
def chk32 (ba : Nat) : Nat → Bool := chkSplit k16Lit (chk16 ba) (chk16 ba)
def chk36 (ba : Nat) : Nat → Bool := chkSplit k32Lit (chk32 ba) (chk4 ba)
def chk37 (ba : Nat) : Nat → Bool := chkSplit k32Lit (chk32 ba) (chk5 ba)
def chk64 (ba : Nat) : Nat → Bool := chkSplit k32Lit (chk32 ba) (chk32 ba)
def chk92 (ba : Nat) : Nat → Bool := chkSplit k64Lit (chk64 ba) (chk28 ba)
def chk100 (ba : Nat) : Nat → Bool := chkSplit k64Lit (chk64 ba) (chk36 ba)
def chk101 (ba : Nat) : Nat → Bool := chkSplit k64Lit (chk64 ba) (chk37 ba)

theorem chk2_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk2 ba x = true → x < kBase ^ 2 ∧ ∀ c, c < 2 → kLimb x c < ba :=
  chkSplit_sound k1Lit_eq hba (chk1_sound ba hle) (chk1_sound ba hle)
theorem chk4_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk4 ba x = true → x < kBase ^ 4 ∧ ∀ c, c < 4 → kLimb x c < ba :=
  chkSplit_sound k2Lit_eq hba (chk2_sound ba hba hle) (chk2_sound ba hba hle)
theorem chk5_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk5 ba x = true → x < kBase ^ 5 ∧ ∀ c, c < 5 → kLimb x c < ba :=
  chkSplit_sound k4Lit_eq hba (chk4_sound ba hba hle) (chk1_sound ba hle)
theorem chk8_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk8 ba x = true → x < kBase ^ 8 ∧ ∀ c, c < 8 → kLimb x c < ba :=
  chkSplit_sound k4Lit_eq hba (chk4_sound ba hba hle) (chk4_sound ba hba hle)
theorem chk16_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk16 ba x = true → x < kBase ^ 16 ∧ ∀ c, c < 16 → kLimb x c < ba :=
  chkSplit_sound k8Lit_eq hba (chk8_sound ba hba hle) (chk8_sound ba hba hle)
theorem chk28_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk28 ba x = true → x < kBase ^ 28 ∧ ∀ c, c < 28 → kLimb x c < ba :=
  chkSplit_sound k16Lit_eq hba (chk16_sound ba hba hle)
    (chkSplit_sound k8Lit_eq hba (chk8_sound ba hba hle) (chk4_sound ba hba hle))
theorem chk32_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk32 ba x = true → x < kBase ^ 32 ∧ ∀ c, c < 32 → kLimb x c < ba :=
  chkSplit_sound k16Lit_eq hba (chk16_sound ba hba hle) (chk16_sound ba hba hle)
theorem chk36_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk36 ba x = true → x < kBase ^ 36 ∧ ∀ c, c < 36 → kLimb x c < ba :=
  chkSplit_sound k32Lit_eq hba (chk32_sound ba hba hle) (chk4_sound ba hba hle)
theorem chk37_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk37 ba x = true → x < kBase ^ 37 ∧ ∀ c, c < 37 → kLimb x c < ba :=
  chkSplit_sound k32Lit_eq hba (chk32_sound ba hba hle) (chk5_sound ba hba hle)
theorem chk64_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk64 ba x = true → x < kBase ^ 64 ∧ ∀ c, c < 64 → kLimb x c < ba :=
  chkSplit_sound k32Lit_eq hba (chk32_sound ba hba hle) (chk32_sound ba hba hle)
theorem chk92_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk92 ba x = true → x < kBase ^ 92 ∧ ∀ c, c < 92 → kLimb x c < ba :=
  chkSplit_sound k64Lit_eq hba (chk64_sound ba hba hle) (chk28_sound ba hba hle)
theorem chk100_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk100 ba x = true → x < kBase ^ 100 ∧ ∀ c, c < 100 → kLimb x c < ba :=
  chkSplit_sound k64Lit_eq hba (chk64_sound ba hba hle) (chk36_sound ba hba hle)
theorem chk101_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk101 ba x = true → x < kBase ^ 101 ∧ ∀ c, c < 101 → kLimb x c < ba :=
  chkSplit_sound k64Lit_eq hba (chk64_sound ba hba hle) (chk37_sound ba hba hle)

def checkTrieLimbsDC (f : Nat → Bool) : Trie → Bool
  | .nil => true
  | .val v => f v
  | .node l r => checkTrieLimbsDC f l && checkTrieLimbsDC f r

theorem checkTrieLimbsDC_sound (M ba : Nat) (hba : 0 < ba) (f : Nat → Bool)
    (hf : ∀ v, f v = true → v < kBase ^ M ∧ ∀ c, c < M → kLimb v c < ba) :
    ∀ (tau : Nat) (t : Trie), TrieWF tau t → checkTrieLimbsDC f t = true →
      TrieLimbBounded tau M ba t
  | d, .nil, _, _, _ => by
      cases d <;> exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by simp [trieGet, trieGet_kLimb_zero]; exact hba⟩
  | 0, .val v, _, h, S => by
      simp only [checkTrieLimbsDC] at h
      rcases hf v h with ⟨hv, hvc⟩
      by_cases hS : S = 0
      · subst hS; simp only [trieGet, beq_self_eq_true, ↓reduceIte]
        refine ⟨hv, fun c => ?_⟩
        by_cases hc : c < M
        · exact hvc c hc
        · rw [kLimb_zero_of_lt hv (by omega)]; exact hba
      · have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => hS (Nat.beq_eq.mp e))
        simp only [trieGet, hSf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hba⟩
  | d + 1, .val _, hwf, _, _ => by simp [TrieWF] at hwf
  | 0, .node _ _, hwf, _, _ => by simp [TrieWF] at hwf
  | d + 1, .node l r, hwf, h, S => by
      simp only [checkTrieLimbsDC, Bool.and_eq_true] at h
      simp only [trieGet]
      split
      · exact checkTrieLimbsDC_sound M ba hba f hf d l hwf.1 h.1 (S / 2)
      · exact checkTrieLimbsDC_sound M ba hba f hf d r hwf.2 h.2 (S / 2)

theorem kronComb_sym_dc_sound {tau vd ccap M ba bb : Nat} {l r : RepBinTree}
    {vL vR vOut idx : Trie} (orbReps : List Nat) (leFn : Nat → Nat → Bool)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronUpper tau ccap (trieMapIdx vd vL idx) l)
    (hKR : KronUpper tau ccap (trieMapIdx vd vR idx) r)
    (hbL : TrieLimbBounded tau M ba (trieMapIdx vd vL idx))
    (hbR : TrieLimbBounded tau M bb (trieMapIdx vd vR idx))
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hI : TrieWF tau idx) (hI0 : trieGet tau idx 0 = 0) (hRot : checkRotInv tau idx = true)
    (hL0 : trieGet vd vL 0 = 0) (hR0 : trieGet vd vR 0 = 0) (hOut0 : trieGet vd vOut 0 = 0)
    (hCov : checkOrbCovers tau orbReps = true)
    (hStep : checkList (fun S => leFn
      (kronStepSym tau vd vL vR idx S)
      (trieGet vd vOut (trieGet tau idx S))) orbReps = true) :
    KronUpper tau ccap (trieMapIdx vd vOut idx) (.node l r) := by
  have hwfO := trieWF_trieMapIdx vd vOut tau idx hI
  have hzO := trieGet_zero_trieMapIdx hOut0 hI hI0
  have hRotL := checkRotInv_trieMapIdx hL0 hI hRot
  have hRotR := checkRotInv_trieMapIdx hR0 hI hRot
  have hRotO := checkRotInv_trieMapIdx hOut0 hI hRot
  apply kronComb_sound hba hbb hKL hKR hbL hbR hCap hwfO hzO
  intro S c hS1 hSlt hc
  have hf : ∀ x, x < 2 ^ tau →
      kLimb (kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) (rotR1 tau x)) c =
      kLimb (kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) x) c := by
    intro x hx
    rw [kronStepFn_rotR1 hKL.1 hKR.1 (rotInv_of_checkRotInv hRotL) (rotInv_of_checkRotInv hRotR) x hx]
  have hg : ∀ x, x < 2 ^ tau →
      kLimb (trieGet tau (trieMapIdx vd vOut idx) (rotR1 tau x)) c =
      kLimb (trieGet tau (trieMapIdx vd vOut idx) x) c := by
    intro x hx; rw [rotInv_of_checkRotInv hRotO x hx]
  apply rotInv_le_of_orbReps
    (fun x => kLimb (kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) x) c)
    (fun x => kLimb (trieGet tau (trieMapIdx vd vOut idx) x) c)
    orbReps hCov hf hg _ S hS1 hSlt
  intro s hs
  have hChk := checkList_sound _ orbReps hStep s hs
  rw [← kronStepSym_eq hL0 hR0 hI s, trieGet_trieMapIdx vd vOut hOut0 tau idx hI s]
  exact hle _ _ hChk c hc

theorem kronLower_into_sym_dc_sound {tau vd ccap M ba bb : Nat} {l r : RepBinTree}
    {tL tR : Trie} {vOut idx : Trie} (leFn : Nat → Nat → Bool)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronLower tau ccap tL l) (hKR : KronLower tau ccap tR r)
    (hbL : TrieLimbBounded tau M ba tL) (hbR : TrieLimbBounded tau M bb tR)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hI : TrieWF tau idx) (hI0 : trieGet tau idx 0 = 0) (hOut0 : trieGet vd vOut 0 = 0)
    (hStep : checkRangeBin (fun S => (S == 0) ||
      leFn (trieGet vd vOut (trieGet tau idx S)) (kronStepFn tau tL tR S)) tau 0 = true) :
    KronLower tau ccap (trieMapIdx vd vOut idx) (.node l r) := by
  have hwfO := trieWF_trieMapIdx vd vOut tau idx hI
  have hzO := trieGet_zero_trieMapIdx hOut0 hI hI0
  apply kronLower_comb_sound hba hbb hKL hKR hbL hbR hCap hwfO hzO
  · intro S c hS1 hSlt hc
    have h1 := checkRangeBin_sound _ tau 0 hStep S hSlt
    have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
    simp only [Nat.zero_add, hSf, Bool.false_or] at h1
    rw [trieGet_trieMapIdx vd vOut hOut0 tau idx hI S]
    exact hle _ _ h1 c hc

theorem kronLower_comb_sym_dc_sound {tau vd ccap M ba bb : Nat} {l r : RepBinTree}
    {vL vR vOut idx : Trie} (orbReps : List Nat) (leFn : Nat → Nat → Bool)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hba : 0 < ba) (hbb : 0 < bb)
    (hKL : KronLower tau ccap (trieMapIdx vd vL idx) l)
    (hKR : KronLower tau ccap (trieMapIdx vd vR idx) r)
    (hbL : TrieLimbBounded tau M ba (trieMapIdx vd vL idx))
    (hbR : TrieLimbBounded tau M bb (trieMapIdx vd vR idx))
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hI : TrieWF tau idx) (hI0 : trieGet tau idx 0 = 0) (hRot : checkRotInv tau idx = true)
    (hL0 : trieGet vd vL 0 = 0) (hR0 : trieGet vd vR 0 = 0) (hOut0 : trieGet vd vOut 0 = 0)
    (hCov : checkOrbCovers tau orbReps = true)
    (hStep : checkList (fun S => leFn
      (trieGet vd vOut (trieGet tau idx S))
      (kronStepSym tau vd vL vR idx S)) orbReps = true) :
    KronLower tau ccap (trieMapIdx vd vOut idx) (.node l r) := by
  have hwfO := trieWF_trieMapIdx vd vOut tau idx hI
  have hzO := trieGet_zero_trieMapIdx hOut0 hI hI0
  have hRotL := checkRotInv_trieMapIdx hL0 hI hRot
  have hRotR := checkRotInv_trieMapIdx hR0 hI hRot
  have hRotO := checkRotInv_trieMapIdx hOut0 hI hRot
  apply kronLower_comb_sound hba hbb hKL hKR hbL hbR hCap hwfO hzO
  intro S c hS1 hSlt hc
  have hf : ∀ x, x < 2 ^ tau →
      kLimb (trieGet tau (trieMapIdx vd vOut idx) (rotR1 tau x)) c =
      kLimb (trieGet tau (trieMapIdx vd vOut idx) x) c := by
    intro x hx; rw [rotInv_of_checkRotInv hRotO x hx]
  have hg : ∀ x, x < 2 ^ tau →
      kLimb (kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) (rotR1 tau x)) c =
      kLimb (kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) x) c := by
    intro x hx
    rw [kronStepFn_rotR1 hKL.1 hKR.1 (rotInv_of_checkRotInv hRotL) (rotInv_of_checkRotInv hRotR) x hx]
  apply rotInv_le_of_orbReps
    (fun x => kLimb (trieGet tau (trieMapIdx vd vOut idx) x) c)
    (fun x => kLimb (kronStepFn tau (trieMapIdx vd vL idx) (trieMapIdx vd vR idx) x) c)
    orbReps hCov hf hg _ S hS1 hSlt
  intro s hs
  have hChk := checkList_sound _ orbReps hStep s hs
  rw [trieGet_trieMapIdx vd vOut hOut0 tau idx hI s, ← kronStepSym_eq hL0 hR0 hI s]
  exact hle _ _ hChk c hc

/-! ## Unified Bucket-DP & Weight-DP Engine (`ZH` & `Kron`) -/

def binCoeff : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binCoeff n k + binCoeff n (k + 1)

theorem binCoeff_gt_zero : ∀ (n k : Nat), n < k → binCoeff n k = 0
  | 0, k + 1, _ => rfl
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      simp only [binCoeff, binCoeff_gt_zero n k (by omega), binCoeff_gt_zero n (k + 1) (by omega), Nat.add_zero]

def sumUpTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumUpTo n f + f n

theorem sumUpTo_congr {f g : Nat → Nat} : ∀ (n : Nat),
    (∀ k, k < n → f k = g k) → sumUpTo n f = sumUpTo n g
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumUpTo]
      rw [sumUpTo_congr n (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n))),
          h n (Nat.lt_succ_self n)]

theorem sumUpTo_add (f g : Nat → Nat) : ∀ n : Nat,
    sumUpTo n (fun k => f k + g k) = sumUpTo n f + sumUpTo n g
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo, sumUpTo_add f g n]; omega

theorem sumUpTo_mul_left (m : Nat) (f : Nat → Nat) : ∀ n : Nat,
    sumUpTo n (fun k => m * f k) = m * sumUpTo n f
  | 0 => by simp [sumUpTo]
  | n + 1 => by simp only [sumUpTo, sumUpTo_mul_left m f n, Nat.mul_add]

theorem sumUpTo_succ_binCoeff (c : Nat) (H : Nat → Nat) : ∀ k : Nat,
    sumUpTo (k + 1) (fun d => binCoeff (c + 1) d * H d) =
    sumUpTo k (fun d => binCoeff c d * H (d + 1)) +
    sumUpTo (k + 1) (fun d => binCoeff c d * H d)
  | 0 => by simp [sumUpTo, binCoeff]
  | k + 1 => by
      have ih := sumUpTo_succ_binCoeff c H k
      simp only [sumUpTo, binCoeff, Nat.add_mul] at ih ⊢
      omega

theorem sumUpTo_succ_binCoeff_exact (c : Nat) (H : Nat → Nat) :
    sumUpTo (c + 2) (fun d => binCoeff (c + 1) d * H d) =
    sumUpTo (c + 1) (fun d => binCoeff c d * H (d + 1)) +
    sumUpTo (c + 1) (fun d => binCoeff c d * H d) := by
  rw [sumUpTo_succ_binCoeff c H (c + 1)]
  rw [show sumUpTo (c + 2) (fun d => binCoeff c d * H d) =
      sumUpTo (c + 1) (fun d => binCoeff c d * H d) + binCoeff c (c + 1) * H (c + 1) from rfl,
    binCoeff_gt_zero c (c + 1) (Nat.lt_succ_self c), Nat.zero_mul]
  omega

def allUpTo : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allUpTo n f && f n

theorem allUpTo_sound (f : Nat → Bool) : ∀ (n : Nat),
    allUpTo n f = true → ∀ k, k < n → f k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
      simp only [allUpTo, Bool.and_eq_true] at h
      by_cases hkn : k = n
      · subst hkn; exact h.2
      · exact allUpTo_sound f n h.1 k (by omega)

def listGet : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGet xs i

def listAnyPos : List Nat → Bool
  | [] => false
  | x :: xs => decide (0 < x) || listAnyPos xs

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sigOf (ws : List Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, S => (S % 2) * listGet ws b + sigOf ws bs (S / 2)

theorem sigOf_zero (ws : List Nat) : ∀ bs : List Nat, sigOf ws bs 0 = 0
  | [] => rfl
  | b :: bs => by simp [sigOf, sigOf_zero ws bs]

def incAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, c :: cs => (c + 1) :: cs
  | i + 1, c :: cs => c :: incAt i cs

theorem incAt_length : ∀ (i : Nat) (cs : List Nat), (incAt i cs).length = cs.length
  | i, [] => by cases i <;> rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: cs => by simp [incAt, incAt_length i cs]

theorem incAt_get_eq : ∀ (i : Nat) (cs : List Nat), i < cs.length →
    listGet (incAt i cs) i = listGet cs i + 1
  | _, [], hi => absurd hi (Nat.not_lt_zero _)
  | 0, c :: _, _ => rfl
  | i + 1, _ :: cs, hi => by
      simp only [incAt, listGet]
      exact incAt_get_eq i cs (by simp at hi; omega)

theorem incAt_get_ne : ∀ (i j : Nat) (cs : List Nat), j ≠ i →
    listGet (incAt i cs) j = listGet cs j
  | i, _, [], _ => by cases i <;> rfl
  | 0, 0, _ :: _, h => absurd rfl h
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | i + 1, j + 1, _ :: cs, h => by
      simp only [incAt, listGet]
      exact incAt_get_ne i j cs (fun e => h (congrArg Nat.succ e))

theorem incAt_any_pos : ∀ (i : Nat) (cs : List Nat), i < cs.length →
    listAnyPos (incAt i cs) = true
  | _, [], hi => absurd hi (Nat.not_lt_zero _)
  | 0, c :: _, _ => by simp [incAt, listAnyPos]
  | i + 1, _ :: cs, hi => by
      simp only [incAt, listAnyPos, Bool.or_eq_true]
      exact Or.inr (incAt_any_pos i cs (by simp at hi; omega))

theorem listAnyPos_incAt_of : ∀ (i : Nat) (cs : List Nat),
    listAnyPos cs = true → listAnyPos (incAt i cs) = true
  | _, [], h => by simp [listAnyPos] at h
  | 0, c :: cs, h => by simp [incAt, listAnyPos]
  | i + 1, c :: cs, h => by
      simp only [incAt, listAnyPos, Bool.or_eq_true] at h ⊢
      rcases h with hc | hcs
      · exact Or.inl hc
      · exact Or.inr (listAnyPos_incAt_of i cs hcs)

theorem sumList_incAt : ∀ (i : Nat) (cs : List Nat), i < cs.length →
    sumList (incAt i cs) = sumList cs + 1
  | _, [], hi => absurd hi (Nat.not_lt_zero _)
  | 0, c :: cs, _ => by simp [incAt, sumList]; omega
  | i + 1, c :: cs, hi => by
      simp only [incAt, sumList]
      rw [sumList_incAt i cs (by simp at hi; omega)]; omega

def countsOf (m : Nat) : List Nat → Nat → List Nat
  | [], _ => List.replicate m 0
  | b :: bs, S =>
      let rest := countsOf m bs (S / 2)
      if S % 2 == 0 then rest else incAt b rest

theorem countsOf_length (m : Nat) : ∀ (bs : List Nat) (S : Nat),
    (countsOf m bs S).length = m
  | [], _ => by simp [countsOf]
  | b :: bs, S => by
      simp only [countsOf]
      split
      · exact countsOf_length m bs (S / 2)
      · rw [incAt_length]; exact countsOf_length m bs (S / 2)

theorem countsOf_any_pos (m : Nat) : ∀ (bs : List Nat) (S : Nat),
    (∀ b ∈ bs, b < m) → 1 ≤ S → S < 2 ^ bs.length →
    listAnyPos (countsOf m bs S) = true
  | [], S, _, h1, hlt => by simp at hlt; omega
  | b :: bs, S, hMem, h1, hlt => by
      have hb : b < m := hMem b (by simp)
      have hMem' : ∀ x ∈ bs, x < m := fun x hx => hMem x (by simp [hx])
      have hp : 2 ^ (b :: bs).length = 2 * 2 ^ bs.length := by
        simp only [List.length_cons, Nat.pow_succ]; omega
      have hdiv : S / 2 < 2 ^ bs.length := by omega
      simp only [countsOf]
      by_cases hmod : (S % 2 == 0) = true
      · simp only [hmod, ↓reduceIte]
        have hm0 : S % 2 = 0 := Nat.beq_eq.mp hmod
        exact countsOf_any_pos m bs (S / 2) hMem' (by omega) hdiv
      · have hmodf : (S % 2 == 0) = false := Bool.eq_false_iff.mpr hmod
        simp only [hmodf, Bool.false_eq_true, ↓reduceIte]
        exact incAt_any_pos b _ (by rw [countsOf_length]; exact hb)

def countElem (i : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => (if b == i then 1 else 0) + countElem i bs

def countElemsAux : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | k + 1, off, bs => countElem off bs :: countElemsAux k (off + 1) bs

def countElems (m : Nat) (bs : List Nat) : List Nat :=
  countElemsAux m 0 bs

theorem listGet_countElemsAux : ∀ (k off i : Nat) (bs : List Nat), i < k →
    listGet (countElemsAux k off bs) i = countElem (off + i) bs
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, off, 0, bs, _ => by simp [countElemsAux, listGet]
  | k + 1, off, i + 1, bs, hi => by
      simp only [countElemsAux, listGet]
      rw [listGet_countElemsAux k (off + 1) i bs (by omega)]
      congr 1; omega

theorem listGet_countElems (m i : Nat) (bs : List Nat) (hi : i < m) :
    listGet (countElems m bs) i = countElem i bs := by
  simpa [countElems] using listGet_countElemsAux m 0 i bs hi

theorem countElemsAux_length : ∀ (k off : Nat) (bs : List Nat),
    (countElemsAux k off bs).length = k
  | 0, _, _ => rfl
  | k + 1, off, bs => by simp [countElemsAux, countElemsAux_length k (off + 1) bs]

theorem countElems_length (m : Nat) (bs : List Nat) : (countElems m bs).length = m :=
  countElemsAux_length m 0 bs

private theorem listGet_replicate_zero : ∀ (m i : Nat),
    listGet (List.replicate m 0) i = 0
  | 0, _ => rfl
  | m + 1, 0 => rfl
  | m + 1, i + 1 => by simp only [List.replicate, listGet]; exact listGet_replicate_zero m i

theorem countsOf_get_le_countElem (m i : Nat) : ∀ (bs : List Nat) (S : Nat),
    listGet (countsOf m bs S) i ≤ countElem i bs
  | [], _ => by
      simp only [countsOf, countElem, listGet_replicate_zero, Nat.le_refl]
  | b :: bs, S => by
      have ih := countsOf_get_le_countElem m i bs (S / 2)
      simp only [countsOf, countElem]
      split
      · omega
      · by_cases hbi : i = b
        · subst hbi
          have hbeq : (i == i) = true := by simp
          simp only [hbeq, ↓reduceIte]
          by_cases hil : i < (countsOf m bs (S / 2)).length
          · rw [incAt_get_eq i _ hil]; omega
          · have hge : listGet (incAt i (countsOf m bs (S / 2))) i ≤ listGet (countsOf m bs (S / 2)) i + 1 := by
              clear ih hil hbeq
              induction (countsOf m bs (S / 2)) generalizing i with
              | nil => simp [incAt, listGet]
              | cons c cs ihc =>
                  cases i with
                  | zero => simp [incAt, listGet]
                  | succ i' => simp [incAt, listGet]; exact ihc i'
            omega
        · have hne : (b == i) = false := Bool.eq_false_iff.mpr (fun e => hbi (Nat.beq_eq.mp e).symm)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [incAt_get_ne b i _ hbi]; omega

def TupleBound : List Nat → List Nat → Prop
  | [], [] => True
  | c :: cs, d :: ds => c ≤ d ∧ TupleBound cs ds
  | _, _ => False

def tupleLe : List Nat → List Nat → Bool
  | [], [] => true
  | c :: cs, d :: ds => decide (c ≤ d) && tupleLe cs ds
  | _, _ => false

theorem tupleBound_of_tupleLe : ∀ (xs ys : List Nat),
    tupleLe xs ys = true → TupleBound xs ys
  | [], [], _ => trivial
  | _ :: _, [], h => by simp [tupleLe] at h
  | [], _ :: _, h => by simp [tupleLe] at h
  | x :: xs, y :: ys, h => by
      simp only [tupleLe, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, tupleBound_of_tupleLe xs ys h.2⟩

theorem tupleBound_trans : ∀ {xs ys zs : List Nat},
    TupleBound xs ys → TupleBound ys zs → TupleBound xs zs
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h2 => False.elim h2
  | [], _ :: _, _, h1, _ => False.elim h1
  | _ :: _, [], _, h1, _ => False.elim h1
  | _ :: _, _ :: _, [], _, h2 => False.elim h2
  | _ :: _xs, _ :: _ys, _ :: _zs, ⟨hx, hxs⟩, ⟨hy, hys⟩ =>
      ⟨Nat.le_trans hx hy, tupleBound_trans hxs hys⟩

theorem tupleBound_of_forall_get : ∀ (xs ys : List Nat),
    xs.length = ys.length → (∀ i, i < ys.length → listGet xs i ≤ listGet ys i) → TupleBound xs ys
  | [], [], _, _ => trivial
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hget => by
      refine ⟨hget 0 (by simp), tupleBound_of_forall_get xs ys (by simp at hlen; exact hlen) (fun i hi => ?_)⟩
      exact hget (i + 1) (by simp at hi ⊢; omega)

def checkDims (dims ws bs : List Nat) : Bool :=
  Nat.beq dims.length ws.length &&
  tupleLe (countElems ws.length bs) dims

theorem tupleBound_countsOf (dims ws bs : List Nat) (S : Nat)
    (hDims : checkDims dims ws bs = true) :
    TupleBound (countsOf ws.length bs S) dims := by
  simp only [checkDims, Bool.and_eq_true] at hDims
  have hlen : dims.length = ws.length := Nat.beq_eq.mp hDims.1
  have h1 : TupleBound (countsOf ws.length bs S) (countElems ws.length bs) := by
    apply tupleBound_of_forall_get
    · rw [countsOf_length, countElems_length]
    · intro i hi
      rw [countElems_length] at hi
      rw [listGet_countElems ws.length i bs hi]
      exact countsOf_get_le_countElem ws.length i bs S
  exact tupleBound_trans h1 (tupleBound_of_tupleLe _ _ hDims.2)

def dotList : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, c :: cs => c * w + dotList ws cs

theorem dotList_replicate_zero : ∀ (ws : List Nat),
    dotList ws (List.replicate ws.length 0) = 0
  | [] => rfl
  | _ :: ws => by simp [List.replicate, dotList, dotList_replicate_zero ws]

theorem dotList_incAt : ∀ (ws cs : List Nat) (b : Nat),
    b < ws.length → cs.length = ws.length →
    dotList ws (incAt b cs) = listGet ws b + dotList ws cs
  | [], _, _, hb, _ => absurd hb (Nat.not_lt_zero _)
  | _ :: _, [], _, _, hlen => by simp at hlen
  | _ :: _, _ :: _, 0, _, _ => by
      simp [incAt, dotList, listGet, Nat.succ_mul]; omega
  | w :: ws, c :: cs, b + 1, hb, hlen => by
      simp only [incAt, dotList, listGet]
      rw [dotList_incAt ws cs b (by simp at hb; omega) (by simp at hlen; exact hlen)]
      omega

theorem dotList_countsOf (ws : List Nat) : ∀ (bs : List Nat) (S : Nat),
    (∀ b ∈ bs, b < ws.length) →
    dotList ws (countsOf ws.length bs S) = sigOf ws bs S
  | [], _, _ => by simp [countsOf, sigOf, dotList_replicate_zero]
  | b :: bs, S, hMem => by
      have hb : b < ws.length := hMem b (by simp)
      have hMem' : ∀ x ∈ bs, x < ws.length := fun x hx => hMem x (by simp [hx])
      simp only [countsOf, sigOf]
      by_cases hmod : (S % 2 == 0) = true
      · have hm0 : S % 2 = 0 := Nat.beq_eq.mp hmod
        simp only [hmod, ↓reduceIte]
        rw [hm0, Nat.zero_mul, Nat.zero_add]
        exact dotList_countsOf ws bs (S / 2) hMem'
      · have hmodf : (S % 2 == 0) = false := Bool.eq_false_iff.mpr hmod
        have hm1 : S % 2 = 1 := by
          have : S % 2 ≠ 0 := fun e => hmod (Nat.beq_eq.mpr e)
          omega
        simp only [hmodf, Bool.false_eq_true, ↓reduceIte]
        rw [hm1, Nat.one_mul, dotList_incAt ws _ b hb (countsOf_length _ _ _),
          dotList_countsOf ws bs (S / 2) hMem']

private theorem sumList_replicate_zero : ∀ m : Nat,
    sumList (List.replicate m 0) = 0
  | 0 => rfl
  | m + 1 => by simp [List.replicate, sumList, sumList_replicate_zero m]

theorem sumList_countsOf (m : Nat) : ∀ (bs : List Nat) (S : Nat),
    (∀ b ∈ bs, b < m) →
    sumList (countsOf m bs S) = bitPopK bs.length S
  | [], _ => fun _ => by
      simp only [countsOf, List.length_nil, bitPopK, sumList_replicate_zero]
  | b :: bs, S => fun hMem => by
      have hb : b < m := hMem b (by simp)
      have hMem' : ∀ x ∈ bs, x < m := fun x hx => hMem x (by simp [hx])
      simp only [countsOf, List.length_cons, bitPopK]
      by_cases hmod : (S % 2 == 0) = true
      · have hm0 : S % 2 = 0 := Nat.beq_eq.mp hmod
        simp only [hmod, ↓reduceIte]
        rw [hm0, Nat.zero_add]
        exact sumList_countsOf m bs (S / 2) hMem'
      · have hmodf : (S % 2 == 0) = false := Bool.eq_false_iff.mpr hmod
        have hm1 : S % 2 = 1 := by
          have : S % 2 ≠ 0 := fun e => hmod (Nat.beq_eq.mpr e)
          omega
        simp only [hmodf, Bool.false_eq_true, ↓reduceIte]
        rw [hm1, sumList_incAt b _ (by rw [countsOf_length]; exact hb), sumList_countsOf m bs (S / 2) hMem']
        omega

theorem sigOf_weight : ∀ (d S : Nat),
    sigOf [1] (List.replicate d 0) S = bitPopK d S
  | 0, _ => rfl
  | d + 1, S => by
      simp only [List.replicate, sigOf, listGet, Nat.mul_one, bitPopK, sigOf_weight d (S / 2)]

def sigAll (ws bs : List Nat) : Nat :=
  match bs with
  | [] => 0
  | b :: rest => listGet ws b + sigAll ws rest

theorem sigOf_allOnes (ws : List Nat) : ∀ (bs : List Nat),
    sigOf ws bs ((1 <<< bs.length) - 1) = sigAll ws bs
  | [] => rfl
  | b :: bs => by
      have h1 : 1 <<< (b :: bs).length = 2 * (1 <<< bs.length) := by
        simp only [List.length_cons, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      have hpos : 1 ≤ 1 <<< bs.length := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
      have hmod : (1 <<< (b :: bs).length - 1) % 2 = 1 := by omega
      have hdiv : (1 <<< (b :: bs).length - 1) / 2 = 1 <<< bs.length - 1 := by omega
      simp only [sigOf, hmod, hdiv, Nat.one_mul, sigAll, sigOf_allOnes ws bs]

theorem countsOf_allOnes (m : Nat) : ∀ (bs : List Nat) (i : Nat),
    i < m → listGet (countsOf m bs ((1 <<< bs.length) - 1)) i = countElem i bs
  | [], i, hi => by
      simp only [countsOf, countElem]
      induction m generalizing i with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ m' ih =>
          cases i with
          | zero => simp [List.replicate, listGet]
          | succ i' => simp [List.replicate, listGet]; exact ih i' (by omega)
  | b :: bs, i, hi => by
      have h1 : 1 <<< (b :: bs).length = 2 * (1 <<< bs.length) := by
        simp only [List.length_cons, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      have hpos : 1 ≤ 1 <<< bs.length := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
      have hmodf : ((1 <<< (b :: bs).length - 1) % 2 == 0) = false := by
        apply Bool.eq_false_iff.mpr; intro e; have := Nat.beq_eq.mp e; omega
      have hdiv : (1 <<< (b :: bs).length - 1) / 2 = 1 <<< bs.length - 1 := by omega
      simp only [countsOf, hmodf, Bool.false_eq_true, ↓reduceIte, hdiv, countElem]
      by_cases hbi : i = b
      · subst hbi
        have hlt : i < (countsOf m bs ((1 <<< bs.length) - 1)).length := by
          rw [countsOf_length]; exact hi
        rw [incAt_get_eq i _ hlt, countsOf_allOnes m bs i hi]
        have hbeq : (i == i) = true := beq_self_eq_true i
        rw [hbeq]; simp; omega
      · have hne : (b == i) = false := Bool.eq_false_iff.mpr (fun e => hbi (Nat.beq_eq.mp e).symm)
        rw [incAt_get_ne b i _ hbi, countsOf_allOnes m bs i hi]
        simp [hne]

theorem countsOf_allOnes_eq (m : Nat) (bs : List Nat) :
    countsOf m bs ((1 <<< bs.length) - 1) = countElems m bs := by
  have h1 : (countsOf m bs ((1 <<< bs.length) - 1)).length = m := countsOf_length m bs _
  have h2 : (countElems m bs).length = m := countElems_length m bs
  suffices h : ∀ (l1 l2 : List Nat), l1.length = l2.length →
      (∀ i, i < l1.length → listGet l1 i = listGet l2 i) → l1 = l2 by
    apply h _ _ (by omega)
    intro i hi
    rw [h1] at hi
    rw [countsOf_allOnes m bs i hi, listGet_countElems m i bs hi]
  clear m bs h1 h2
  intro l1 l2
  induction l1 generalizing l2 with
  | nil =>
      intro hl _; cases l2 with | nil => rfl | cons => simp at hl
  | cons x xs ih =>
      intro hl hg
      cases l2 with
      | nil => simp at hl
      | cons y ys =>
          have hxy : x = y := hg 0 (by simp)
          subst hxy
          congr 1
          exact ih ys (by simp at hl; exact hl) (fun i hi => hg (i + 1) (by simp at hi ⊢; omega))

def bucketConvAux (op : Nat → Nat → Nat) (F G : Nat → Nat) :
    List Nat → List Nat → Nat → Nat → Nat → Nat
  | [], _, mult, sigL, sigR => mult * op (F sigL) (G sigR)
  | _ :: _, [], _, _, _ => 0
  | w :: ws, c :: cs, mult, sigL, sigR =>
      sumUpTo (c + 1) fun d =>
        bucketConvAux op F G ws cs (mult * binCoeff c d) (sigL + d * w) (sigR + (c - d) * w)

theorem bucketConvAux_op_congr {op1 op2 : Nat → Nat → Nat} (h : ∀ a b, op1 a b = op2 a b)
    (F G : Nat → Nat) : ∀ (ws cs : List Nat) (mult sigL sigR : Nat),
    bucketConvAux op1 F G ws cs mult sigL sigR = bucketConvAux op2 F G ws cs mult sigL sigR
  | [], _, mult, sigL, sigR => by simp [bucketConvAux, h]
  | _ :: _, [], _, _, _ => rfl
  | w :: ws, c :: cs, mult, sigL, sigR => by
      simp only [bucketConvAux]
      apply sumUpTo_congr; intro d _
      exact bucketConvAux_op_congr h F G ws cs _ _ _

theorem bucketConvAux_mul_scale (op : Nat → Nat → Nat) (F G : Nat → Nat) :
    ∀ (ws cs : List Nat) (m sigL sigR : Nat),
    bucketConvAux op F G ws cs m sigL sigR = m * bucketConvAux op F G ws cs 1 sigL sigR
  | [], _, m, sigL, sigR => by simp [bucketConvAux]
  | _ :: _, [], _, _, _ => by simp [bucketConvAux]
  | w :: ws, c :: cs, m, sigL, sigR => by
      simp only [bucketConvAux]
      rw [← sumUpTo_mul_left m _ (c + 1)]
      apply sumUpTo_congr; intro d _
      rw [bucketConvAux_mul_scale op F G ws cs (m * binCoeff c d) _ _,
          bucketConvAux_mul_scale op F G ws cs (1 * binCoeff c d) _ _, Nat.one_mul, Nat.mul_assoc]

theorem bucketConvAux_mul_factor (op : Nat → Nat → Nat) (F G : Nat → Nat)
    (ws cs : List Nat) (mult k sigL sigR : Nat) :
    bucketConvAux op F G ws cs (mult * k) sigL sigR =
    k * bucketConvAux op F G ws cs mult sigL sigR := by
  rw [bucketConvAux_mul_scale, bucketConvAux_mul_scale op F G ws cs mult sigL sigR]
  rw [Nat.mul_comm mult k, Nat.mul_assoc]

theorem bucketConvAux_replicate_zero (op : Nat → Nat → Nat) (F G : Nat → Nat) :
    ∀ (ws : List Nat) (mult sigL sigR : Nat),
    bucketConvAux op F G ws (List.replicate ws.length 0) mult sigL sigR = mult * op (F sigL) (G sigR)
  | [], mult, sigL, sigR => rfl
  | w :: ws, mult, sigL, sigR => by
      simp only [List.length_cons, List.replicate, bucketConvAux, sumUpTo, Nat.zero_add,
        binCoeff, Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
      exact bucketConvAux_replicate_zero op F G ws mult sigL sigR

theorem bucketConvAux_incAt (op : Nat → Nat → Nat) (F G : Nat → Nat) :
    ∀ (ws cs : List Nat) (b mult sigL sigR : Nat),
    b < ws.length → cs.length = ws.length →
    bucketConvAux op F G ws (incAt b cs) mult sigL sigR =
    bucketConvAux op F G ws cs mult (sigL + listGet ws b) sigR +
    bucketConvAux op F G ws cs mult sigL (sigR + listGet ws b)
  | [], _, _, _, _, _, hb, _ => absurd hb (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, _, hlen => by simp at hlen
  | w :: ws, c :: cs, 0, mult, sigL, sigR, _, _ => by
      simp only [incAt, listGet, bucketConvAux]
      let H := fun d => bucketConvAux op F G ws cs mult (sigL + d * w) (sigR + (c + 1 - d) * w)
      have hLHS : sumUpTo (c + 2) (fun d => bucketConvAux op F G ws cs (mult * binCoeff (c + 1) d)
          (sigL + d * w) (sigR + (c + 1 - d) * w)) =
          sumUpTo (c + 2) (fun d => binCoeff (c + 1) d * H d) := by
        apply sumUpTo_congr; intro d _
        exact bucketConvAux_mul_factor op F G ws cs mult (binCoeff (c + 1) d) _ _
      rw [hLHS, sumUpTo_succ_binCoeff_exact c H]
      congr 1
      · apply sumUpTo_congr; intro d _
        rw [bucketConvAux_mul_factor op F G ws cs mult (binCoeff c d)]
        dsimp only [H]
        have hL : sigL + (d + 1) * w = sigL + w + d * w := by
          rw [Nat.succ_mul]; omega
        have hR : c + 1 - (d + 1) = c - d := by omega
        rw [hL, hR]
      · apply sumUpTo_congr; intro d hd
        rw [bucketConvAux_mul_factor op F G ws cs mult (binCoeff c d)]
        dsimp only [H]
        have hR : sigR + (c + 1 - d) * w = sigR + w + (c - d) * w := by
          have hsub : c + 1 - d = (c - d) + 1 := by omega
          rw [hsub, Nat.succ_mul]; omega
        rw [hR]
  | w :: ws, c :: cs, b + 1, mult, sigL, sigR, hb, hlen => by
      simp only [incAt, listGet, bucketConvAux]
      rw [← sumUpTo_add]
      apply sumUpTo_congr; intro d _
      rw [bucketConvAux_incAt op F G ws cs b (mult * binCoeff c d) _ _
        (by simp at hb; omega) (by simp at hlen; exact hlen)]
      have hL : (sigL + d * w) + listGet ws b = (sigL + listGet ws b) + d * w := by omega
      have hR : (sigR + (c - d) * w) + listGet ws b = (sigR + listGet ws b) + (c - d) * w := by omega
      rw [hL, hR]

theorem sumDisjointOp_bucket (op : Nat → Nat → Nat) (F G : Nat → Nat) (ws : List Nat) :
    ∀ (bs : List Nat) (S sigL sigR : Nat),
    (∀ b ∈ bs, b < ws.length) → S < 2 ^ bs.length →
    sumDisjointOp op (fun x => F (sigL + sigOf ws bs x))
      (fun y => G (sigR + sigOf ws bs y)) bs.length S =
    bucketConvAux op F G ws (countsOf ws.length bs S) 1 sigL sigR
  | [], S, sigL, sigR, _, hS => by
      have hS0 : S = 0 := by simp at hS; exact hS
      subst hS0
      simp only [List.length_nil, sumDisjointOp, beq_self_eq_true, ↓reduceIte,
        sigOf, Nat.add_zero, countsOf, bucketConvAux_replicate_zero, Nat.one_mul]
  | b :: bs, S, sigL, sigR, hMem, hS => by
      have hb : b < ws.length := hMem b (by simp)
      have hMem' : ∀ x ∈ bs, x < ws.length := fun x hx => hMem x (by simp [hx])
      have hp : 2 ^ (b :: bs).length = 2 * 2 ^ bs.length := by
        simp only [List.length_cons, Nat.pow_succ]; omega
      have hdiv : S / 2 < 2 ^ bs.length := by omega
      simp only [List.length_cons, sumDisjointOp, countsOf]
      by_cases hmod : (S % 2 == 0) = true
      · simp only [hmod, ↓reduceIte]
        have hL : (fun k => F (sigL + sigOf ws (b :: bs) (2 * k))) =
            (fun k => F (sigL + sigOf ws bs k)) := by
          funext k
          have hm0 : (2 * k) % 2 = 0 := by omega
          have hd0 : (2 * k) / 2 = k := by omega
          simp only [sigOf, hm0, hd0, Nat.zero_mul, Nat.zero_add]
        have hR : (fun k => G (sigR + sigOf ws (b :: bs) (2 * k))) =
            (fun k => G (sigR + sigOf ws bs k)) := by
          funext k
          have hm0 : (2 * k) % 2 = 0 := by omega
          have hd0 : (2 * k) / 2 = k := by omega
          simp only [sigOf, hm0, hd0, Nat.zero_mul, Nat.zero_add]
        rw [hL, hR]
        exact sumDisjointOp_bucket op F G ws bs (S / 2) sigL sigR hMem' hdiv
      · have hmodf : (S % 2 == 0) = false := Bool.eq_false_iff.mpr hmod
        simp only [hmodf, Bool.false_eq_true, ↓reduceIte]
        have hL1 : (fun k => F (sigL + sigOf ws (b :: bs) (2 * k + 1))) =
            (fun k => F ((sigL + listGet ws b) + sigOf ws bs k)) := by
          funext k
          have hm1 : (2 * k + 1) % 2 = 1 := by omega
          have hd1 : (2 * k + 1) / 2 = k := by omega
          simp only [sigOf, hm1, hd1, Nat.one_mul, Nat.add_assoc]
        have hL0 : (fun k => F (sigL + sigOf ws (b :: bs) (2 * k))) =
            (fun k => F (sigL + sigOf ws bs k)) := by
          funext k
          have hm0 : (2 * k) % 2 = 0 := by omega
          have hd0 : (2 * k) / 2 = k := by omega
          simp only [sigOf, hm0, hd0, Nat.zero_mul, Nat.zero_add]
        have hR0 : (fun k => G (sigR + sigOf ws (b :: bs) (2 * k))) =
            (fun k => G (sigR + sigOf ws bs k)) := by
          funext k
          have hm0 : (2 * k) % 2 = 0 := by omega
          have hd0 : (2 * k) / 2 = k := by omega
          simp only [sigOf, hm0, hd0, Nat.zero_mul, Nat.zero_add]
        have hR1 : (fun k => G (sigR + sigOf ws (b :: bs) (2 * k + 1))) =
            (fun k => G ((sigR + listGet ws b) + sigOf ws bs k)) := by
          funext k
          have hm1 : (2 * k + 1) % 2 = 1 := by omega
          have hd1 : (2 * k + 1) / 2 = k := by omega
          simp only [sigOf, hm1, hd1, Nat.one_mul, Nat.add_assoc]
        rw [hL1, hR0, hL0, hR1]
        rw [sumDisjointOp_bucket op F G ws bs (S / 2) (sigL + listGet ws b) sigR hMem' hdiv,
            sumDisjointOp_bucket op F G ws bs (S / 2) sigL (sigR + listGet ws b) hMem' hdiv]
        exact (bucketConvAux_incAt op F G ws (countsOf ws.length bs (S / 2)) b 1 sigL sigR hb
          (countsOf_length _ _ _)).symm

def checkAllTuplesAux (f : List Nat → Nat → Bool → Bool) :
    List Nat → List Nat → List Nat → Nat → Bool → Bool
  | [], [], accRev, sig, nz => f accRev.reverse sig nz
  | d :: ds, w :: ws, accRev, sig, nz =>
      allUpTo (d + 1) fun c =>
        checkAllTuplesAux f ds ws (c :: accRev) (sig + c * w) (nz || decide (0 < c))
  | _, _, _, _, _ => false

theorem checkAllTuplesAux_sound (f : List Nat → Nat → Bool → Bool) :
    ∀ (ds ws cs accRev : List Nat) (sig : Nat) (nz : Bool),
    TupleBound cs ds → cs.length = ws.length →
    checkAllTuplesAux f ds ws accRev sig nz = true →
    f (accRev.reverse ++ cs) (sig + dotList ws cs) (nz || listAnyPos cs) = true
  | [], [], [], accRev, sig, nz, _, _, h => by
      simpa [checkAllTuplesAux, dotList, listAnyPos] using h
  | [], [], _ :: _, _, _, _, hb, _, _ => False.elim hb
  | [], _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _ :: _, _, _, _, hb, _, _ => False.elim hb
  | _ :: _, [], [], _, _, _, hb, _, _ => False.elim hb
  | _ :: _, [], _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | d :: ds, w :: ws, [], _, _, _, hb, _, _ => False.elim hb
  | d :: ds, w :: ws, c :: cs, accRev, sig, nz, ⟨hc, hcs⟩, hlen, h => by
      simp only [checkAllTuplesAux] at h
      have h1 := allUpTo_sound _ (d + 1) h c (by omega)
      have ih := checkAllTuplesAux_sound f ds ws cs (c :: accRev) (sig + c * w)
        (nz || decide (0 < c)) hcs (by simp at hlen; exact hlen) h1
      have hrev : (c :: accRev).reverse ++ cs = accRev.reverse ++ (c :: cs) := by
        simp [List.reverse_cons, List.append_assoc]
      have hdot : sig + c * w + dotList ws cs = sig + dotList (w :: ws) (c :: cs) := by
        simp [dotList, Nat.add_assoc]
      have hnz : ((nz || decide (0 < c)) || listAnyPos cs) = (nz || listAnyPos (c :: cs)) := by
        simp only [listAnyPos]; rw [Bool.or_assoc]
      rw [hrev, hdot, hnz] at ih
      exact ih

theorem checkAllTuples_sound (f : List Nat → Nat → Bool → Bool)
    (dims ws cs : List Nat) (hb : TupleBound cs dims) (hlen : cs.length = ws.length)
    (h : checkAllTuplesAux f dims ws [] 0 false = true) :
    f cs (dotList ws cs) (listAnyPos cs) = true := by
  simpa using checkAllTuplesAux_sound f dims ws cs [] 0 false hb hlen h

theorem rotR_add (tau : Nat) : ∀ (a b S : Nat), S < 2 ^ tau →
    rotR tau (a + b) S = rotR tau b (rotR tau a S)
  | a, 0, _, _ => by simp [rotR, Nat.mod_eq_of_lt (rotR_lt tau a _)]
  | a, b + 1, S, hS => by
      rw [← Nat.add_assoc]
      simp only [rotR, rotR_add tau a b S hS]

theorem bitPopK_add_pow2 : ∀ (d a c : Nat), a < 2 ^ d →
    bitPopK (d + 1) (a + c * 2 ^ d) = bitPopK d a + c % 2
  | 0, a, c, ha => by
      have ha0 : a = 0 := by simp at ha; exact ha
      subst ha0; simp [bitPopK]
  | d + 1, a, c, ha => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have ha2 : a / 2 < 2 ^ d := by omega
      have hmod : (a + c * 2 ^ (d + 1)) % 2 = a % 2 := by
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm c 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      have hdiv : (a + c * 2 ^ (d + 1)) / 2 = a / 2 + c * 2 ^ d := by
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm c 2, Nat.mul_assoc, Nat.mul_comm 2 (c * 2 ^ d),
          Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      have houter : bitPopK (d + 2) (a + c * 2 ^ (d + 1)) =
          (a + c * 2 ^ (d + 1)) % 2 + bitPopK (d + 1) ((a + c * 2 ^ (d + 1)) / 2) := rfl
      rw [houter, hmod, hdiv, bitPopK_add_pow2 d (a / 2) c ha2]
      have houter2 : bitPopK (d + 1) a = a % 2 + bitPopK d (a / 2) := rfl
      rw [houter2]
      omega

theorem bitPopK_rotR1 : ∀ (tau S : Nat), S < 2 ^ tau →
    bitPopK tau (rotR1 tau S) = bitPopK tau S
  | 0, _, _ => by simp [bitPopK]
  | tau' + 1, S, hS => by
      have hp : 2 ^ (tau' + 1) = 2 * 2 ^ tau' := by rw [Nat.pow_succ]; omega
      simp only [rotR1, Nat.mod_eq_of_lt hS]
      rw [bitPopK_add_pow2 tau' (S / 2) (S % 2) (by omega)]
      have hm2 : (S % 2) % 2 = S % 2 := Nat.mod_mod _ _
      simp only [bitPopK, hm2]; omega

theorem bitPopK_rotR (tau : Nat) : ∀ (sh S : Nat), S < 2 ^ tau →
    bitPopK tau (rotR tau sh S) = bitPopK tau S
  | 0, S, hS => by simp [rotR, Nat.mod_eq_of_lt hS]
  | sh + 1, S, hS => by
      simp only [rotR]
      rw [bitPopK_rotR1 tau _ (rotR_lt tau sh S), bitPopK_rotR tau sh S hS]

theorem zhUpper_shiftTree_rotR {tau sh : Nat} {tbl tblRot : Trie} {t : RepBinTree}
    (htau : 1 ≤ tau) (ht : AllLabelsBelow tau t)
    (hZ : ZHUpper tau tbl t) (hwf : TrieWF tau tblRot)
    (hrot : ∀ S, 1 ≤ S → S < 2 ^ tau → trieGet tau tbl (rotR tau sh S) ≤ trieGet tau tblRot S) :
    ZHUpper tau tblRot (shiftTree tau sh t) := by
  rcases hZ with ⟨_, hZ⟩
  refine ⟨hwf, fun H S hH hS1 hSlt => ?_⟩
  rw [repForget_shiftTree] at hH
  have hphi : phi12 tau H (shiftTree tau sh t) S = phi12 tau H t (rotR tau sh S) := by
    unfold phi12
    apply phi12Sum_congr_le; intro c _
    exact repTreeDP_shiftTree tau htau t ht sh S c hSlt
  rw [hphi]
  exact Nat.le_trans (hZ H (rotR tau sh S) hH (rotR_ne_zero tau hS1 hSlt) (rotR_lt tau sh S))
    (Nat.mul_le_mul_left _ (hrot S hS1 hSlt))

theorem kronUpper_shiftTree_rotR {tau ccap sh : Nat} {tbl tblRot : Trie} {t : RepBinTree}
    (htau : 1 ≤ tau) (ht : AllLabelsBelow tau t) (hK : KronUpper tau ccap tbl t)
    (hwf : TrieWF tau tblRot) (hz : trieGet tau tblRot 0 = 0)
    (hrot : ∀ S c, 1 ≤ S → S < 2 ^ tau → c ≤ ccap →
      kLimb (trieGet tau tbl (rotR tau sh S)) c ≤ kLimb (trieGet tau tblRot S) c) :
    KronUpper tau ccap tblRot (shiftTree tau sh t) := by
  refine ⟨hwf, hz, fun S c hS1 hSlt hc => ?_⟩
  rw [repTreeDP_shiftTree tau htau t ht sh S c hSlt]
  exact Nat.le_trans (hK.2.2 (rotR tau sh S) c (rotR_ne_zero tau hS1 hSlt) (rotR_lt tau sh S) hc)
    (hrot S c hS1 hSlt hc)

def BucketZH (tau : Nat) (F : Nat → Nat) (ws bs : List Nat) (tr : RepBinTree) : Prop :=
  ZHUpper tau (trieOfFn tau (fun S => F (sigOf ws bs S))) tr

def WeightZH (tau : Nat) (W : Nat → Nat) (tr : RepBinTree) : Prop :=
  BucketZH tau W [1] (List.replicate tau 0) tr

theorem bucketZH_of_zhUpper_shift {tau sh : Nat} {tbl : Trie} {t : RepBinTree}
    {F : Nat → Nat} {ws bs : List Nat}
    (htau : 1 ≤ tau) (ht : AllLabelsBelow tau t) (hZ : ZHUpper tau tbl t)
    (hChk : checkRangeBin (fun S => (S == 0) ||
      decide (trieGet tau tbl (rotR tau sh S) ≤ F (sigOf ws bs S))) tau 0 = true) :
    BucketZH tau F ws bs (shiftTree tau sh t) := by
  unfold BucketZH
  refine zhUpper_shiftTree_rotR htau ht hZ (trieWF_trieOfFn tau _) (fun S hS1 hSlt => ?_)
  have h1 := checkRangeBin_sound _ tau 0 hChk S hSlt
  have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
  simp only [Nat.zero_add, hSf, Bool.false_or, decide_eq_true_eq] at h1
  rw [trieGet_trieOfFn tau _ S hSlt]
  exact h1

theorem bucketZH_comb {tau : Nat} {FL FR FOut : Nat → Nat} {ws bs dims : List Nat}
    {l r : RepBinTree}
    (htau : 1 ≤ tau) (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < ws.length)) bs = true)
    (hDims : checkDims dims ws bs = true)
    (hZL : BucketZH tau FL ws bs l) (hZR : BucketZH tau FR ws bs r)
    (hStep : checkAllTuplesAux (fun cs sig nz => !nz ||
      decide ((FL sig + FR sig + 1) / 2 + bucketConvAux zhMulLit FL FR ws cs 1 0 0 ≤ FOut sig))
      dims ws [] 0 false = true) :
    BucketZH tau FOut ws bs (.node l r) := by
  unfold BucketZH at hZL hZR ⊢
  apply zhComb_sound htau hZL hZR (trieWF_trieOfFn tau _)
  intro S hS1 hSlt
  have hMem : ∀ b ∈ bs, b < ws.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
  rw [trieGet_trieOfFn tau _ S hSlt]
  unfold zhStepFn
  rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ S hSlt]
  rw [sumSplits_eq_sumDisjointOp zhMulOp zhMulOp_zero_left zhMulOp_zero_right tau _ _
    (trieWF_trieOfFn tau _) (trieWF_trieOfFn tau _) S]
  have hCongr : sumDisjointOp zhMulOp
      (trieGet tau (trieOfFn tau (fun S => FL (sigOf ws bs S))))
      (trieGet tau (trieOfFn tau (fun S => FR (sigOf ws bs S)))) tau S =
      sumDisjointOp zhMulOp (fun x => FL (0 + sigOf ws bs x)) (fun y => FR (0 + sigOf ws bs y)) bs.length S := by
    rw [hbsLen]
    apply sumDisjointOp_congr
    · intro x hx; rw [trieGet_trieOfFn tau _ x (hbsLen ▸ hx), Nat.zero_add]
    · intro y hy; rw [trieGet_trieOfFn tau _ y (hbsLen ▸ hy), Nat.zero_add]
  rw [hCongr, sumDisjointOp_bucket zhMulOp FL FR ws bs S 0 0 hMem hSL]
  rw [← bucketConvAux_op_congr zhMulLit_eq FL FR ws (countsOf ws.length bs S) 1 0 0]
  have hc := checkAllTuples_sound _ dims ws (countsOf ws.length bs S)
    (tupleBound_countsOf dims ws bs S hDims) (countsOf_length ws.length bs S) hStep
  have hnz : listAnyPos (countsOf ws.length bs S) = true := countsOf_any_pos ws.length bs S hMem hS1 hSL
  rw [dotList_countsOf ws bs S hMem, hnz] at hc
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  exact hc

theorem bucketZH_shiftEven {tau k : Nat} {F G : Nat → Nat} {ws bs : List Nat} {t : RepBinTree}
    (htau : 1 ≤ tau) (ht : AllLabelsBelow tau t)
    (hZ : BucketZH tau (fun s => F (G s)) ws bs t)
    (hRot2 : checkRangeBin (fun S => decide (G (sigOf ws bs (rotR tau 2 S)) = G (sigOf ws bs S))) tau 0 = true) :
    BucketZH tau (fun s => F (G s)) ws bs (shiftTree tau (2 * k) t) := by
  have hstep2 : ∀ S, S < 2 ^ tau → G (sigOf ws bs (rotR tau 2 S)) = G (sigOf ws bs S) := by
    intro S hSlt
    have h1 := checkRangeBin_sound _ tau 0 hRot2 S hSlt
    simpa [Nat.zero_add] using h1
  have hstepk : ∀ m S, S < 2 ^ tau → G (sigOf ws bs (rotR tau (2 * m) S)) = G (sigOf ws bs S) := by
    intro m
    induction m with
    | zero => intro S hS; simp [rotR, Nat.mod_eq_of_lt hS]
    | succ m' ih =>
        intro S hS
        have hEq : 2 * (m' + 1) = 2 * m' + 2 := by omega
        rw [hEq, rotR_add tau (2 * m') 2 S hS, hstep2 _ (rotR_lt tau (2 * m') S), ih S hS]
  apply zhUpper_shiftTree_rotR htau ht hZ (trieWF_trieOfFn tau _)
  intro S _ hSlt
  rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ (rotR tau (2 * k) S) (rotR_lt tau (2 * k) S)]
  dsimp only
  rw [hstepk k S hSlt]; exact Nat.le_refl _

theorem bucketZH_collapse_1D {tau : Nat} {FL W : Nat → Nat} {ws bs dims : List Nat}
    {tr : RepBinTree}
    (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < ws.length)) bs = true)
    (hDims : checkDims dims ws bs = true)
    (hZ : BucketZH tau FL ws bs tr)
    (hMap : checkAllTuplesAux (fun cs sig nz => !nz || decide (FL sig ≤ W (sumList cs)))
      dims ws [] 0 false = true) :
    WeightZH tau W tr := by
  unfold BucketZH at hZ; unfold WeightZH BucketZH
  apply zhUpper_le_trie hZ (trieWF_trieOfFn tau _)
  intro S hS1 hSlt
  have hMem : ∀ b ∈ bs, b < ws.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
  rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ S hSlt, sigOf_weight]
  have hc := checkAllTuples_sound _ dims ws (countsOf ws.length bs S)
    (tupleBound_countsOf dims ws bs S hDims) (countsOf_length ws.length bs S) hMap
  have hnz : listAnyPos (countsOf ws.length bs S) = true := countsOf_any_pos ws.length bs S hMem hS1 hSL
  rw [dotList_countsOf ws bs S hMem, hnz] at hc
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  rw [← hbsLen, ← sumList_countsOf ws.length bs S hMem]
  exact hc

private theorem countElem_replicate_zero : ∀ tau : Nat,
    countElem 0 (List.replicate tau 0) = tau
  | 0 => rfl
  | n + 1 => by
      have h0 : (0 == 0) = true := rfl
      simp only [List.replicate, countElem, h0, ↓reduceIte, countElem_replicate_zero n]
      omega

private theorem countElems_weight (tau : Nat) :
    countElems 1 (List.replicate tau 0) = [tau] := by
  simp [countElems, countElemsAux, countElem_replicate_zero]

private theorem sigAll_weight : ∀ tau : Nat,
    sigAll [1] (List.replicate tau 0) = tau
  | 0 => rfl
  | n + 1 => by simp [List.replicate, sigAll, listGet, sigAll_weight n]; omega

theorem weightZH_comb {tau : Nat} {WL WR WOut : Nat → Nat} {l r : RepBinTree}
    (htau : 1 ≤ tau)
    (hZL : WeightZH tau WL l) (hZR : WeightZH tau WR r)
    (hStep : checkAllTuplesAux (fun cs sig nz => !nz ||
      decide ((WL sig + WR sig + 1) / 2 + bucketConvAux zhMulLit WL WR [1] cs 1 0 0 ≤ WOut sig))
      [tau] [1] [] 0 false = true) :
    WeightZH tau WOut (.node l r) := by
  apply bucketZH_comb htau (List.length_replicate) _ _ hZL hZR hStep
  · apply checkList_of_forall; intro b hb
    have hb0 : b = 0 := (List.mem_replicate.mp hb).2
    subst hb0; decide
  · simp [checkDims, countElems_weight, tupleLe]

theorem weightZH_shiftTree {tau : Nat} {W : Nat → Nat} {t : RepBinTree}
    (htau : 1 ≤ tau) (ht : AllLabelsBelow tau t) (hZ : WeightZH tau W t) :
    ∀ sh : Nat, WeightZH tau W (shiftTree tau sh t) := by
  intro sh
  unfold WeightZH BucketZH at hZ ⊢
  apply zhUpper_shiftTree_rotR htau ht hZ (trieWF_trieOfFn tau _)
  intro S _ hSlt
  rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ (rotR tau sh S) (rotR_lt tau sh S)]
  rw [sigOf_weight, sigOf_weight, bitPopK_rotR tau sh S hSlt]
  exact Nat.le_refl _

theorem bucketZH_root_refute {tau K tOpen : Nat} {l r : RepBinTree}
    {FL FR : Nat → Nat} {ws bs : List Nat}
    (htau : 1 ≤ tau) (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < ws.length)) bs = true)
    (heq : canonicalRepHeap tau K = .node l r)
    (hZL : BucketZH tau FL ws bs l) (hZR : BucketZH tau FR ws bs r)
    (href : ((FL (sigAll ws bs) + FR (sigAll ws bs) + 1) / 2 +
      bucketConvAux zhMulLit FL FR ws (countElems ws.length bs) 1 0 0) * 2 ^ (tOpen + 25) <
      2 ^ (tau * K + wGrind tau K) * p280Lit) :
    ¬ interleavedAdmissible tau K tOpen := by
  have hSlt : (1 <<< tau) - 1 < 2 ^ tau := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have hMem : ∀ b ∈ bs, b < ws.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hSbt : (1 <<< bs.length) - 1 < 2 ^ bs.length := hbsLen ▸ hSlt
  have hPowEq : (1 <<< tau) - 1 = (1 <<< bs.length) - 1 := by rw [hbsLen]
  have hStepEq : zhStepFn tau
      (trieOfFn tau (fun S => FL (sigOf ws bs S)))
      (trieOfFn tau (fun S => FR (sigOf ws bs S))) ((1 <<< tau) - 1) =
      (FL (sigAll ws bs) + FR (sigAll ws bs) + 1) / 2 +
      bucketConvAux zhMulLit FL FR ws (countElems ws.length bs) 1 0 0 := by
    unfold zhStepFn
    rw [trieGet_trieOfFn tau _ _ hSlt, trieGet_trieOfFn tau _ _ hSlt]
    rw [sumSplits_eq_sumDisjointOp zhMulOp zhMulOp_zero_left zhMulOp_zero_right tau _ _
      (trieWF_trieOfFn tau _) (trieWF_trieOfFn tau _) ((1 <<< tau) - 1)]
    have hCongr : sumDisjointOp zhMulOp
        (trieGet tau (trieOfFn tau (fun S => FL (sigOf ws bs S))))
        (trieGet tau (trieOfFn tau (fun S => FR (sigOf ws bs S)))) tau ((1 <<< tau) - 1) =
        sumDisjointOp zhMulOp (fun x => FL (0 + sigOf ws bs x)) (fun y => FR (0 + sigOf ws bs y))
        bs.length ((1 <<< bs.length) - 1) := by
      rw [← hPowEq, hbsLen]
      apply sumDisjointOp_congr
      · intro x hx; rw [trieGet_trieOfFn tau _ x (hbsLen ▸ hx), Nat.zero_add]
      · intro y hy; rw [trieGet_trieOfFn tau _ y (hbsLen ▸ hy), Nat.zero_add]
    rw [hCongr, sumDisjointOp_bucket zhMulOp FL FR ws bs _ 0 0 hMem hSbt]
    rw [← bucketConvAux_op_congr zhMulLit_eq FL FR ws (countsOf ws.length bs ((1 <<< bs.length) - 1)) 1 0 0]
    rw [countsOf_allOnes_eq, hPowEq, sigOf_allOnes]
  unfold BucketZH at hZL hZR
  apply zhUpper_root_refute htau heq hZL hZR
  rw [hStepEq, ← p280Lit_eq]
  exact href

theorem weightZH_root_refute {tau K tOpen : Nat} {l r : RepBinTree}
    {WL WR : Nat → Nat}
    (htau : 1 ≤ tau)
    (heq : canonicalRepHeap tau K = .node l r)
    (hZL : WeightZH tau WL l) (hZR : WeightZH tau WR r)
    (href : ((WL tau + WR tau + 1) / 2 +
      bucketConvAux zhMulLit WL WR [1] [tau] 1 0 0) * 2 ^ (tOpen + 25) <
      2 ^ (tau * K + wGrind tau K) * p280Lit) :
    ¬ interleavedAdmissible tau K tOpen := by
  have hMem : checkList (fun b => decide (b < ([1] : List Nat).length)) (List.replicate tau 0) = true := by
    apply checkList_of_forall; intro b hb
    have hb0 : b = 0 := (List.mem_replicate.mp hb).2
    subst hb0; decide
  apply bucketZH_root_refute htau List.length_replicate hMem heq hZL hZR
  simpa [sigAll_weight, countElems_weight] using href

def BucketKron (tau ccap M ba : Nat) (F : Nat → Nat) (ws bs : List Nat) (tr : RepBinTree) : Prop :=
  KronUpper tau ccap (trieOfFn tau (fun S => F (sigOf ws bs S))) tr ∧
  TrieLimbBounded tau M ba (trieOfFn tau (fun S => F (sigOf ws bs S)))

def WeightKron (tau ccap M ba : Nat) (W : Nat → Nat) (tr : RepBinTree) : Prop :=
  BucketKron tau ccap M ba W [1] (List.replicate tau 0) tr

theorem bucketKron_of_kronUpper_shift {tau ccap M ba sh : Nat} {tbl : Trie} {t : RepBinTree}
    {F : Nat → Nat} {ws bs dims : List Nat} (leFn : Nat → Nat → Bool) (chkFn : Nat → Bool)
    (htau : 1 ≤ tau) (ht : AllLabelsBelow tau t) (hK : KronUpper tau ccap tbl t)
    (hba : 0 < ba)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hchk : ∀ v, chkFn v = true → v < kBase ^ M ∧ ∀ c, c < M → kLimb v c < ba)
    (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < ws.length)) bs = true)
    (hDims : checkDims dims ws bs = true)
    (hF0 : F 0 = 0)
    (hRot : checkRangeBin (fun S => (S == 0) ||
      leFn (trieGet tau tbl (rotR tau sh S)) (F (sigOf ws bs S))) tau 0 = true)
    (hLimb : checkAllTuplesAux (fun _ sig nz => !nz || chkFn (F sig)) dims ws [] 0 false = true) :
    BucketKron tau ccap M ba F ws bs (shiftTree tau sh t) := by
  have hz : trieGet tau (trieOfFn tau (fun S => F (sigOf ws bs S))) 0 = 0 := by
    rw [trieGet_trieOfFn tau _ 0 (Nat.two_pow_pos tau), sigOf_zero, hF0]
  have hMem : ∀ b ∈ bs, b < ws.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  refine ⟨kronUpper_shiftTree_rotR htau ht hK (trieWF_trieOfFn tau _) hz (fun S c hS1 hSlt hc => ?_), fun S => ?_⟩
  · have h1 := checkRangeBin_sound _ tau 0 hRot S hSlt
    have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
    simp only [Nat.zero_add, hSf, Bool.false_or] at h1
    rw [trieGet_trieOfFn tau _ S hSlt]
    exact hle _ _ h1 c hc
  · by_cases hSlt : S < 2 ^ tau
    · rw [trieGet_trieOfFn tau _ S hSlt]
      by_cases hS0 : S = 0
      · subst hS0; rw [sigOf_zero, hF0]
        exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hba⟩
      · have hS1 : 1 ≤ S := by omega
        have hSL : S < 2 ^ bs.length := by simpa [hbsLen] using hSlt
        have hc := checkAllTuples_sound _ dims ws (countsOf ws.length bs S)
          (tupleBound_countsOf dims ws bs S hDims) (countsOf_length ws.length bs S) hLimb
        have hnz : listAnyPos (countsOf ws.length bs S) = true := countsOf_any_pos ws.length bs S hMem hS1 hSL
        rw [dotList_countsOf ws bs S hMem, hnz] at hc
        simp only [Bool.not_true, Bool.false_or] at hc
        rcases hchk _ hc with ⟨hv, hvc⟩
        refine ⟨hv, fun c => ?_⟩
        by_cases hcm : c < M
        · exact hvc c hcm
        · rw [kLimb_zero_of_lt hv (by omega)]; exact hba
    · rw [trieGet_of_not_lt tau _ S (trieWF_trieOfFn tau _) hSlt]
      exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hba⟩

theorem bucketKron_comb {tau ccap M ba bb bout : Nat}
    {FL FR FOut : Nat → Nat} {ws bs dims : List Nat} {l r : RepBinTree}
    (leFn : Nat → Nat → Bool) (chkFn : Nat → Bool)
    (_htau : 1 ≤ tau) (hba : 0 < ba) (hbb : 0 < bb) (hbout : 0 < bout)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hchk : ∀ v, chkFn v = true → v < kBase ^ M ∧ ∀ c, c < M → kLimb v c < bout)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < ws.length)) bs = true)
    (hDims : checkDims dims ws bs = true)
    (hFOut0 : FOut 0 = 0)
    (hKL : BucketKron tau ccap M ba FL ws bs l)
    (hKR : BucketKron tau ccap M bb FR ws bs r)
    (hStep : checkAllTuplesAux (fun cs sig nz => !nz ||
      (leFn (((FL sig) <<< 288) + ((FR sig) <<< 288) +
        bucketConvAux mulFast FL FR ws cs 1 0 0) (FOut sig) && chkFn (FOut sig)))
      dims ws [] 0 false = true) :
    BucketKron tau ccap M bout FOut ws bs (.node l r) := by
  have hMem : ∀ b ∈ bs, b < ws.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hz : trieGet tau (trieOfFn tau (fun S => FOut (sigOf ws bs S))) 0 = 0 := by
    rw [trieGet_trieOfFn tau _ 0 (Nat.two_pow_pos tau), sigOf_zero, hFOut0]
  refine ⟨kronComb_sound hba hbb hKL.1 hKR.1 hKL.2 hKR.2 hCap (trieWF_trieOfFn tau _) hz ?_, fun S => ?_⟩
  · intro S c hS1 hSlt hc
    have hSL : S < 2 ^ bs.length := by simpa [hbsLen] using hSlt
    rw [trieGet_trieOfFn tau _ S hSlt]
    unfold kronStepFn
    rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ S hSlt]
    rw [sumSplits_eq_sumDisjointOp Nat.mul (fun _ => Nat.zero_mul _) (fun _ => Nat.mul_zero _) tau _ _
      (trieWF_trieOfFn tau _) (trieWF_trieOfFn tau _) S]
    have hCongr : sumDisjointOp Nat.mul
        (trieGet tau (trieOfFn tau (fun S => FL (sigOf ws bs S))))
        (trieGet tau (trieOfFn tau (fun S => FR (sigOf ws bs S)))) tau S =
        sumDisjointOp Nat.mul (fun x => FL (0 + sigOf ws bs x)) (fun y => FR (0 + sigOf ws bs y)) bs.length S := by
      rw [hbsLen]
      apply sumDisjointOp_congr
      · intro x hx; rw [trieGet_trieOfFn tau _ x (by simpa [hbsLen] using hx), Nat.zero_add]
      · intro y hy; rw [trieGet_trieOfFn tau _ y (by simpa [hbsLen] using hy), Nat.zero_add]
    rw [hCongr, sumDisjointOp_bucket Nat.mul FL FR ws bs S 0 0 hMem hSL]
    rw [← bucketConvAux_op_congr (fun a b => show mulFast a b = Nat.mul a b from mulFast_eq a b) FL FR ws (countsOf ws.length bs S) 1 0 0]
    have hchkS := checkAllTuples_sound _ dims ws (countsOf ws.length bs S)
      (tupleBound_countsOf dims ws bs S hDims) (countsOf_length ws.length bs S) hStep
    have hnz : listAnyPos (countsOf ws.length bs S) = true := countsOf_any_pos ws.length bs S hMem hS1 hSL
    rw [dotList_countsOf ws bs S hMem, hnz] at hchkS
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hchkS
    exact hle _ _ hchkS.1 c hc
  · by_cases hSlt : S < 2 ^ tau
    · rw [trieGet_trieOfFn tau _ S hSlt]
      by_cases hS0 : S = 0
      · subst hS0; rw [sigOf_zero, hFOut0]
        exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hbout⟩
      · have hS1 : 1 ≤ S := by omega
        have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
        have hchkS := checkAllTuples_sound _ dims ws (countsOf ws.length bs S)
          (tupleBound_countsOf dims ws bs S hDims) (countsOf_length ws.length bs S) hStep
        have hnz : listAnyPos (countsOf ws.length bs S) = true := countsOf_any_pos ws.length bs S hMem hS1 hSL
        rw [dotList_countsOf ws bs S hMem, hnz] at hchkS
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hchkS
        rcases hchk _ hchkS.2 with ⟨hv, hvc⟩
        refine ⟨hv, fun c => ?_⟩
        by_cases hcm : c < M
        · exact hvc c hcm
        · rw [kLimb_zero_of_lt hv (by omega)]; exact hbout
    · rw [trieGet_of_not_lt tau _ S (trieWF_trieOfFn tau _) hSlt]
      exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hbout⟩

theorem bucketKron_collapse_1D {tau ccap M ba bout : Nat}
    {FL W : Nat → Nat} {ws bs dims : List Nat} {tr : RepBinTree}
    (leFn : Nat → Nat → Bool) (chkFn : Nat → Bool)
    (hbout : 0 < bout)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hchk : ∀ v, chkFn v = true → v < kBase ^ M ∧ ∀ c, c < M → kLimb v c < bout)
    (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < ws.length)) bs = true)
    (hDims : checkDims dims ws bs = true)
    (hW0 : W 0 = 0)
    (hKL : BucketKron tau ccap M ba FL ws bs tr)
    (hMap : checkAllTuplesAux (fun cs sig nz => !nz || leFn (FL sig) (W (sumList cs)))
      dims ws [] 0 false = true)
    (hLimb : allUpTo (tau + 1) (fun w => (w == 0) || chkFn (W w)) = true) :
    WeightKron tau ccap M bout W tr := by
  have hMem : ∀ b ∈ bs, b < ws.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hz : trieGet tau (trieOfFn tau (fun S => W (sigOf [1] (List.replicate tau 0) S))) 0 = 0 := by
    rw [trieGet_trieOfFn tau _ 0 (Nat.two_pow_pos tau), sigOf_zero, hW0]
  refine ⟨⟨trieWF_trieOfFn tau _, hz, fun S c hS1 hSlt hc => ?_⟩, fun S => ?_⟩
  · have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
    have hKbase := hKL.1.2.2 S c hS1 hSlt hc
    rw [trieGet_trieOfFn tau _ S hSlt] at hKbase
    rw [trieGet_trieOfFn tau _ S hSlt, sigOf_weight]
    have hchkS := checkAllTuples_sound _ dims ws (countsOf ws.length bs S)
      (tupleBound_countsOf dims ws bs S hDims) (countsOf_length ws.length bs S) hMap
    have hnz : listAnyPos (countsOf ws.length bs S) = true := countsOf_any_pos ws.length bs S hMem hS1 hSL
    rw [dotList_countsOf ws bs S hMem, hnz] at hchkS
    simp only [Bool.not_true, Bool.false_or] at hchkS
    exact Nat.le_trans hKbase (by
      rw [← hbsLen, ← sumList_countsOf ws.length bs S hMem]
      exact hle _ _ hchkS c hc)
  · by_cases hSlt : S < 2 ^ tau
    · rw [trieGet_trieOfFn tau _ S hSlt, sigOf_weight]
      by_cases hS0 : S = 0
      · subst hS0; simp only [bitPopK_zero, hW0]
        exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hbout⟩
      · have hpop0 : (bitPopK tau S == 0) = false := by
          apply Bool.eq_false_iff.mpr; intro e
          exact hS0 ((bitPopK_eq_zero_iff_zero hSlt).mp (Nat.beq_eq.mp e))
        have hpopLe : bitPopK tau S < tau + 1 := Nat.lt_succ_of_le (bitPopK_le tau S)
        have hc := allUpTo_sound _ (tau + 1) hLimb (bitPopK tau S) hpopLe
        simp only [hpop0, Bool.false_or] at hc
        rcases hchk _ hc with ⟨hv, hvc⟩
        refine ⟨hv, fun c => ?_⟩
        by_cases hcm : c < M
        · exact hvc c hcm
        · rw [kLimb_zero_of_lt hv (by omega)]; exact hbout
    · rw [trieGet_of_not_lt tau _ S (trieWF_trieOfFn tau _) hSlt]
      exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hbout⟩

theorem weightKron_comb {tau ccap M ba bb bout : Nat}
    {WL WR WOut : Nat → Nat} {l r : RepBinTree}
    (leFn : Nat → Nat → Bool) (chkFn : Nat → Bool)
    (htau : 1 ≤ tau) (hba : 0 < ba) (hbb : 0 < bb) (hbout : 0 < bout)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hchk : ∀ v, chkFn v = true → v < kBase ^ M ∧ ∀ c, c < M → kLimb v c < bout)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hWOut0 : WOut 0 = 0)
    (hKL : WeightKron tau ccap M ba WL l)
    (hKR : WeightKron tau ccap M bb WR r)
    (hStep : checkAllTuplesAux (fun cs sig nz => !nz ||
      (leFn (((WL sig) <<< 288) + ((WR sig) <<< 288) +
        bucketConvAux mulFast WL WR [1] cs 1 0 0) (WOut sig) && chkFn (WOut sig)))
      [tau] [1] [] 0 false = true) :
    WeightKron tau ccap M bout WOut (.node l r) := by
  apply bucketKron_comb leFn chkFn htau hba hbb hbout hle hchk hCap List.length_replicate _ _ hWOut0 hKL hKR hStep
  · apply checkList_of_forall; intro b hb
    have hb0 : b = 0 := (List.mem_replicate.mp hb).2
    subst hb0; decide
  · simp [checkDims, countElems_weight, tupleLe]

theorem weightKron_shiftTree {tau ccap M ba : Nat} {W : Nat → Nat} {t : RepBinTree}
    (htau : 1 ≤ tau) (ht : AllLabelsBelow tau t) (hK : WeightKron tau ccap M ba W t) :
    ∀ sh : Nat, WeightKron tau ccap M ba W (shiftTree tau sh t) := by
  intro sh
  unfold WeightKron BucketKron at hK ⊢
  refine ⟨kronUpper_shiftTree_rotR htau ht hK.1 (trieWF_trieOfFn tau _) hK.1.2.1 (fun S c _ hSlt _ => ?_), hK.2⟩
  rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ (rotR tau sh S) (rotR_lt tau sh S)]
  rw [sigOf_weight, sigOf_weight, bitPopK_rotR tau sh S hSlt]
  exact Nat.le_refl _

theorem weightKron_root_refute {tau K tOpen ccap M ba bb : Nat}
    {l r : RepBinTree} {WL WR : Nat → Nat}
    (_htau : 1 ≤ tau) (hba : 0 < ba) (hbb : 0 < bb)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hc : tOpen ≤ ccap) (heq : canonicalRepHeap tau K = .node l r)
    (hKL : WeightKron tau ccap M ba WL l) (hKR : WeightKron tau ccap M bb WR r)
    (href : packedPrefixSum (((WL tau) <<< 288) + ((WR tau) <<< 288) +
      bucketConvAux mulFast WL WR [1] [tau] 1 0 0) tOpen * 2 ^ 25 <
      2 ^ (tau * K + wGrind tau K)) :
    ¬ interleavedAdmissible tau K tOpen := by
  have hSlt : (1 <<< tau) - 1 < 2 ^ tau := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have hMem : ∀ b ∈ List.replicate tau 0, b < ([1] : List Nat).length := by
    intro b hb; have hb0 : b = 0 := (List.mem_replicate.mp hb).2; subst hb0; decide
  have hpop : bitPopK tau ((1 <<< tau) - 1) = tau := bitPopK_allOnes tau
  have hSbt : (1 <<< (List.replicate tau 0).length) - 1 < 2 ^ (List.replicate tau 0).length := by
    rw [List.length_replicate]; exact hSlt
  have hPowEq : (1 <<< tau) - 1 = (1 <<< (List.replicate tau 0).length) - 1 := by
    rw [List.length_replicate]
  have hStepEq : kronStepFn tau
      (trieOfFn tau (fun S => WL (sigOf [1] (List.replicate tau 0) S)))
      (trieOfFn tau (fun S => WR (sigOf [1] (List.replicate tau 0) S))) ((1 <<< tau) - 1) =
      ((WL tau) <<< 288) + ((WR tau) <<< 288) + bucketConvAux mulFast WL WR [1] [tau] 1 0 0 := by
    unfold kronStepFn
    rw [trieGet_trieOfFn tau _ _ hSlt, trieGet_trieOfFn tau _ _ hSlt, sigOf_weight, hpop]
    rw [sumSplits_eq_sumDisjointOp Nat.mul (fun _ => Nat.zero_mul _) (fun _ => Nat.mul_zero _) tau _ _
      (trieWF_trieOfFn tau _) (trieWF_trieOfFn tau _) ((1 <<< tau) - 1)]
    have hCongr : sumDisjointOp Nat.mul
        (trieGet tau (trieOfFn tau (fun S => WL (sigOf [1] (List.replicate tau 0) S))))
        (trieGet tau (trieOfFn tau (fun S => WR (sigOf [1] (List.replicate tau 0) S))))
        tau ((1 <<< tau) - 1) =
        sumDisjointOp Nat.mul
          (fun x => WL (0 + sigOf [1] (List.replicate tau 0) x))
          (fun y => WR (0 + sigOf [1] (List.replicate tau 0) y))
          (List.replicate tau 0).length ((1 <<< (List.replicate tau 0).length) - 1) := by
      rw [← hPowEq, List.length_replicate]
      apply sumDisjointOp_congr
      · intro x hx; rw [trieGet_trieOfFn tau _ x (by simpa [List.length_replicate] using hx), Nat.zero_add]
      · intro y hy; rw [trieGet_trieOfFn tau _ y (by simpa [List.length_replicate] using hy), Nat.zero_add]
    rw [hCongr, sumDisjointOp_bucket Nat.mul WL WR [1] (List.replicate tau 0) _ 0 0 hMem hSbt]
    rw [← bucketConvAux_op_congr (fun a b => show mulFast a b = Nat.mul a b from mulFast_eq a b) WL WR [1] _ 1 0 0]
    rw [countsOf_allOnes_eq]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, countElems_weight]
  apply kronUpper_root_refute hba hbb heq hKL.1 hKR.1 hKL.2 hKR.2 hCap hc
  rw [hStepEq]
  exact href

/-! ## Sub-cube Embedding (`embedTrie` / `rotL`) & Fast Nested-List `BTable` Engine -/

def le85 : Nat → Nat → Bool :=
  leSplit k64Lit le64 (leSplit k16Lit le16 le5)

theorem le85_sound : ∀ a b, le85 a b = true → ∀ c, c < 85 → kLimb a c ≤ kLimb b c :=
  leSplit_sound k64Lit_eq le64_sound (leSplit_sound k16Lit_eq le16_sound le5_sound)

def chk85 (ba : Nat) : Nat → Bool :=
  chkSplit k64Lit (chk64 ba) (chkSplit k16Lit (chk16 ba) (chk5 ba))

theorem chk85_sound (ba : Nat) (hba : 0 < ba) (hle : ba ≤ kBase) :
    ∀ x, chk85 ba x = true → x < kBase ^ 85 ∧ ∀ c, c < 85 → kLimb x c < ba :=
  chkSplit_sound k64Lit_eq hba (chk64_sound ba hba hle)
    (chkSplit_sound k16Lit_eq hba (chk16_sound ba hba hle) (chk5_sound ba hba hle))

theorem allLabelsBelow_mono {d tau : Nat} (hd : d ≤ tau) :
    ∀ {t : RepBinTree}, AllLabelsBelow d t → AllLabelsBelow tau t
  | .leaf _, hr => Nat.lt_of_lt_of_le hr hd
  | .node _ _, ⟨hl, hr⟩ => ⟨allLabelsBelow_mono hd hl, allLabelsBelow_mono hd hr⟩

theorem sumDisjointOp_eq_zero_of_le (op : Nat → Nat → Nat) (f g : Nat → Nat) :
    ∀ (m S : Nat), 2 ^ m ≤ S → sumDisjointOp op f g m S = 0
  | 0, S, hS => by
      have hne : (S == 0) = false :=
        Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; simp at hS; omega)
      simp [sumDisjointOp, hne]
  | m + 1, S, hS => by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      have hdiv : 2 ^ m ≤ S / 2 := by omega
      conv => lhs; rw [sumDisjointOp]
      split
      · exact sumDisjointOp_eq_zero_of_le op _ _ m (S / 2) hdiv
      · rw [sumDisjointOp_eq_zero_of_le op _ _ m (S / 2) hdiv,
            sumDisjointOp_eq_zero_of_le op _ _ m (S / 2) hdiv]

theorem sumDisjointOp_succ_eq (op : Nat → Nat → Nat)
    (hopL : ∀ y, op 0 y = 0) (hopR : ∀ x, op x 0 = 0) :
    ∀ (m : Nat) (f g : Nat → Nat),
    (∀ x, 2 ^ m ≤ x → f x = 0) → (∀ y, 2 ^ m ≤ y → g y = 0) →
    ∀ S, sumDisjointOp op f g (m + 1) S = sumDisjointOp op f g m S
  | 0, f, g, hf, hg, S => by
      simp only [sumDisjointOp]
      by_cases hmod : (S % 2 == 0) = true
      · simp only [hmod, ↓reduceIte]
        have hm0 : S % 2 = 0 := Nat.beq_eq.mp hmod
        by_cases hdiv0 : S / 2 = 0
        · have hS0 : S = 0 := by omega
          subst hS0; simp [hdiv0]
        · have hdivf : (S / 2 == 0) = false := Bool.eq_false_iff.mpr (fun e => hdiv0 (Nat.beq_eq.mp e))
          have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
          simp [hdivf, hSf]
      · have hmodf : (S % 2 == 0) = false := Bool.eq_false_iff.mpr hmod
        have hm1 : S % 2 ≠ 0 := fun e => hmod (Nat.beq_eq.mpr e)
        have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
        simp only [hmodf, Bool.false_eq_true, ↓reduceIte, hSf]
        have hf1 : f (2 * 0 + 1) = 0 := hf 1 (by decide)
        have hg1 : g (2 * 0 + 1) = 0 := hg 1 (by decide)
        split <;> simp [hf1, hg1, hopL, hopR]
  | m + 1, f, g, hf, hg, S => by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      have hf0 : ∀ x, 2 ^ m ≤ x → f (2 * x) = 0 := fun x hx => hf (2 * x) (by omega)
      have hf1 : ∀ x, 2 ^ m ≤ x → f (2 * x + 1) = 0 := fun x hx => hf (2 * x + 1) (by omega)
      have hg0 : ∀ y, 2 ^ m ≤ y → g (2 * y) = 0 := fun y hy => hg (2 * y) (by omega)
      have hg1 : ∀ y, 2 ^ m ≤ y → g (2 * y + 1) = 0 := fun y hy => hg (2 * y + 1) (by omega)
      conv => lhs; rw [sumDisjointOp]
      conv => rhs; rw [sumDisjointOp]
      split
      · exact sumDisjointOp_succ_eq op hopL hopR m _ _ hf0 hg0 (S / 2)
      · rw [sumDisjointOp_succ_eq op hopL hopR m _ _ hf1 hg0 (S / 2),
            sumDisjointOp_succ_eq op hopL hopR m _ _ hf0 hg1 (S / 2)]

theorem sumDisjointOp_add_pad (op : Nat → Nat → Nat)
    (hopL : ∀ y, op 0 y = 0) (hopR : ∀ x, op x 0 = 0) (d : Nat) :
    ∀ (pad : Nat) (f g : Nat → Nat),
    (∀ x, 2 ^ d ≤ x → f x = 0) → (∀ y, 2 ^ d ≤ y → g y = 0) →
    ∀ S, sumDisjointOp op f g (d + pad) S = sumDisjointOp op f g d S
  | 0, _, _, _, _, S => rfl
  | pad + 1, f, g, hf, hg, S => by
      have hle : 2 ^ d ≤ 2 ^ (d + pad) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h1 : sumDisjointOp op f g (d + pad + 1) S = sumDisjointOp op f g (d + pad) S :=
        sumDisjointOp_succ_eq op hopL hopR (d + pad) f g
          (fun x hx => hf x (Nat.le_trans hle hx)) (fun y hy => hg y (Nat.le_trans hle hy)) S
      rw [show d + (pad + 1) = d + pad + 1 by omega, h1]
      exact sumDisjointOp_add_pad op hopL hopR d pad f g hf hg S

theorem repTreeDP_eq_of_allLabelsBelow {d tau : Nat} (hdt : d ≤ tau) :
    ∀ {t : RepBinTree}, AllLabelsBelow d t →
    ∀ S c, repTreeDP tau t S c = repTreeDP d t S c ∧ (2 ^ d ≤ S → repTreeDP tau t S c = 0)
  | .leaf r, hr, S, c => by
      refine ⟨rfl, fun hS => ?_⟩
      have hpow : 1 <<< r < 2 ^ d := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) hr
      have hne : (S == 1 <<< r) = false :=
        Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
      simp [repTreeDP, hne]
  | .node l r, ⟨hl, hr⟩, S, c => by
      have ihl := fun sL cL => repTreeDP_eq_of_allLabelsBelow hdt hl sL cL
      have ihr := fun sR cR => repTreeDP_eq_of_allLabelsBelow hdt hr sR cR
      by_cases hS0 : S = 0
      · subst hS0
        have hp : 0 < 2 ^ d := Nat.two_pow_pos d
        exact ⟨by rw [repTreeDP_zero, repTreeDP_zero], fun hle => absurd hle (by omega)⟩
      · have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => hS0 (Nat.beq_eq.mp e))
        have hpad : tau = d + (tau - d) := (Nat.add_sub_of_le hdt).symm
        have hMain : repTreeDP tau (.node l r) S c = repTreeDP d (.node l r) S c := by
          simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte]
          congr 1
          · cases c with
            | zero => rfl
            | succ c' => dsimp only; rw [(ihl S c').1, (ihr S c').1]
          · apply sumOverCNat_congr_le c; intro cL _
            have hPad := sumDisjointOp_add_pad Nat.mul Nat.zero_mul Nat.mul_zero d (tau - d)
              (fun sL => repTreeDP tau l sL cL) (fun sR => repTreeDP tau r sR (c - cL))
              (fun x hx => (ihl x cL).2 hx) (fun y hy => (ihr y (c - cL)).2 hy) S
            rw [← hpad] at hPad
            rw [hPad]
            exact sumDisjointOp_congr Nat.mul d S
              (fun x _ => (ihl x cL).1) (fun y _ => (ihr y (c - cL)).1)
        refine ⟨hMain, fun hS => ?_⟩
        rw [hMain]
        simp only [repTreeDP, hSf, Bool.false_eq_true, ↓reduceIte]
        have hSum : sumOverCNat (fun cL => sumDisjointOp Nat.mul
            (fun sL => repTreeDP d l sL cL) (fun sR => repTreeDP d r sR (c - cL)) d S) c = 0 :=
          sumOverCNat_eq_zero (fun cL => sumDisjointOp_eq_zero_of_le Nat.mul _ _ d S hS) c
        cases c with
        | zero => simp only [Nat.zero_add, hSum]
        | succ c' =>
            dsimp only
            rw [← (ihl S c').1, (ihl S c').2 hS, ← (ihr S c').1, (ihr S c').2 hS, hSum]

def padZeroTrie : Nat → Trie → Trie
  | 0, t => t
  | k + 1, t => smartNode (padZeroTrie k t) .nil

private theorem trieWF_nil : ∀ k : Nat, TrieWF k .nil
  | 0 => trivial
  | _ + 1 => trivial

theorem trieWF_padZeroTrie : ∀ (k : Nat) (t : Trie), TrieWF 0 t → TrieWF k (padZeroTrie k t)
  | 0, _, ht => ht
  | k + 1, t, ht => trieWF_smartNode (trieWF_padZeroTrie k t ht) (trieWF_nil k)

theorem trieGet_padZeroTrie : ∀ (k : Nat) (t : Trie) (S : Nat),
    trieGet k (padZeroTrie k t) S = if S == 0 then trieGet 0 t 0 else 0
  | 0, t, S => by
      cases t <;> simp [padZeroTrie, trieGet]
  | k + 1, t, S => by
      simp only [padZeroTrie, trieGet_smartNode]
      by_cases hmod : (S % 2 == 0) = true
      · simp only [hmod, ↓reduceIte, trieGet_padZeroTrie k t (S / 2)]
        have hm0 : S % 2 = 0 := Nat.beq_eq.mp hmod
        by_cases hS0 : S = 0
        · subst hS0; simp
        · have hdiv0 : (S / 2 == 0) = false :=
            Bool.eq_false_iff.mpr (fun e => hS0 (by have := Nat.beq_eq.mp e; omega))
          have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => hS0 (Nat.beq_eq.mp e))
          simp [hdiv0, hSf]
      · have hmodf : (S % 2 == 0) = false := Bool.eq_false_iff.mpr hmod
        have hm1 : S % 2 ≠ 0 := fun e => hmod (Nat.beq_eq.mpr e)
        have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => hm1 (by rw [Nat.beq_eq.mp e]))
        simp [hmodf, hSf, trieGet]

def embedTrie (pad : Nat) : Trie → Trie
  | .nil => .nil
  | .val v => padZeroTrie pad (smartVal v)
  | .node l r => smartNode (embedTrie pad l) (embedTrie pad r)

theorem trieWF_embedTrie (pad : Nat) : ∀ (d : Nat) (t : Trie),
    TrieWF d t → TrieWF (d + pad) (embedTrie pad t)
  | k, .nil, _ => trieWF_nil (k + pad)
  | 0, .val v, _ => by rw [Nat.zero_add]; exact trieWF_padZeroTrie pad (smartVal v) (trieWF_smartVal v)
  | _ + 1, .val _, hwf => False.elim hwf
  | 0, .node _ _, hwf => False.elim hwf
  | d + 1, .node l r, ⟨hl, hr⟩ => by
      rw [Nat.succ_add]
      exact trieWF_smartNode (trieWF_embedTrie pad d l hl) (trieWF_embedTrie pad d r hr)

theorem trieGet_embedTrie (pad : Nat) : ∀ (d : Nat) (t : Trie),
    TrieWF d t → ∀ S, trieGet (d + pad) (embedTrie pad t) S = if S < 2 ^ d then trieGet d t S else 0
  | d, .nil, _, S => by simp [embedTrie, trieGet]
  | 0, .val v, _, S => by
      simp only [Nat.zero_add, embedTrie, trieGet_padZeroTrie, trieGet_smartVal, beq_self_eq_true, ↓reduceIte]
      by_cases hS0 : S = 0
      · subst hS0; simp [trieGet]
      · have hSf : (S == 0) = false := Bool.eq_false_iff.mpr (fun e => hS0 (Nat.beq_eq.mp e))
        have hlt : ¬ (S < 2 ^ 0) := by simp; omega
        simp [hSf, hlt]
  | _ + 1, .val _, hwf, _ => False.elim hwf
  | 0, .node _ _, hwf, _ => False.elim hwf
  | d + 1, .node l r, ⟨hl, hr⟩, S => by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      rw [Nat.succ_add]
      simp only [embedTrie, trieGet_smartNode]
      split
      · rw [trieGet_embedTrie pad d l hl (S / 2)]
        simp only [trieGet, *]
        split <;> split <;> first | rfl | omega
      · rw [trieGet_embedTrie pad d r hr (S / 2)]
        simp only [trieGet, *]
        split <;> split <;> first | rfl | omega

private theorem phi12Sum_zero_after_bound (f : Nat → Nat) (N K0 : Nat)
    (h0 : ∀ c, K0 < c → f c = 0) :
    ∀ M, K0 ≤ M → phi12Sum f N M = phi12Sum f N K0
  | 0, h => by
      have hK0 : K0 = 0 := by omega
      rw [hK0]
  | M + 1, h => by
      by_cases heq : K0 = M + 1
      · subst heq; rfl
      · have hk : K0 ≤ M := by omega
        have hM1 : f (M + 1) = 0 := h0 (M + 1) (by omega)
        simp [phi12Sum, hM1, phi12Sum_zero_after_bound f N K0 h0 M hk]

private theorem phi12Sum_add_exp (f : Nat → Nat) (N pad : Nat) :
    ∀ K, K ≤ N → phi12Sum f (N + pad) K = 2 ^ pad * phi12Sum f N K
  | 0, _ => by
      simp only [phi12Sum, Nat.pow_add]
      rw [Nat.mul_comm (2 ^ N) (2 ^ pad), ← Nat.mul_assoc, Nat.mul_comm (f 0) (2 ^ pad), Nat.mul_assoc]
  | K + 1, hK => by
      have ih := phi12Sum_add_exp f N pad K (by omega)
      have hsub : N + pad - (K + 1) = (N - (K + 1)) + pad := by omega
      simp only [phi12Sum, ih, hsub, Nat.pow_add, Nat.mul_add]
      congr 1
      rw [Nat.mul_comm (2 ^ (N - (K + 1))) (2 ^ pad), ← Nat.mul_assoc,
          Nat.mul_comm (f (K + 1)) (2 ^ pad), Nat.mul_assoc]

theorem zhUpper_embed {d tau : Nat} (hd : 1 ≤ d) (hdt : d ≤ tau)
    {tbl : Trie} {t : RepBinTree} (ht : AllLabelsBelow d t) (hZ : ZHUpper d tbl t) :
    ZHUpper tau (embedTrie (tau - d) tbl) t := by
  have hsum : d + (tau - d) = tau := Nat.add_sub_of_le hdt
  have hwfT : TrieWF tau (embedTrie (tau - d) tbl) := by
    have h := trieWF_embedTrie (tau - d) d tbl hZ.1; rwa [hsum] at h
  have hgetT : ∀ X, trieGet tau (embedTrie (tau - d) tbl) X = if X < 2 ^ d then trieGet d tbl X else 0 := by
    intro X; have h := trieGet_embedTrie (tau - d) d tbl hZ.1 X; rwa [hsum] at h
  refine ⟨hwfT, fun H S hH hS1 hSlt => ?_⟩
  by_cases hSd : S < 2 ^ d
  · have hS0 : ∀ c, d * H < c → repTreeDP d t S c = 0 := by
      intro c hc
      apply repTreeDP_eq_zero_of_gt hd ht hS1 hSd
      have hpop : bitPopK d S ≤ d := bitPopK_le d S
      have hmul : bitPopK d S * treeHeight (repForget t) ≤ d * H := Nat.mul_le_mul hpop hH
      omega
    have hK0 : d * H ≤ tau * H := Nat.mul_le_mul_right H hdt
    have hN : d * H + (tau - d) * H = tau * H := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hdt]
    have hphi : phi12 tau H t S = 2 ^ ((tau - d) * H) * phi12 d H t S := by
      unfold phi12
      rw [phi12Sum_congr_le (tau * H) (tau * H) (fun c _ => (repTreeDP_eq_of_allLabelsBelow hdt ht S c).1)]
      rw [phi12Sum_zero_after_bound _ (tau * H) (d * H) hS0 (tau * H) hK0]
      rw [← hN, phi12Sum_add_exp _ (d * H) ((tau - d) * H) (d * H) (Nat.le_refl _)]
    have htbl : trieGet tau (embedTrie (tau - d) tbl) S = trieGet d tbl S := by
      rw [hgetT S]; simp only [hSd, ↓reduceIte]
    rw [hphi, htbl]
    calc pow2_80 * (2 ^ ((tau - d) * H) * phi12 d H t S)
      _ = 2 ^ ((tau - d) * H) * (pow2_80 * phi12 d H t S) := by rw [Nat.mul_left_comm]
      _ ≤ 2 ^ ((tau - d) * H) * (2 ^ (d * H) * trieGet d tbl S) :=
          Nat.mul_le_mul_left _ (hZ.2 H S hH hS1 hSd)
      _ = 2 ^ (tau * H) * trieGet d tbl S := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm ((tau - d) * H), hN]
  · have hge : 2 ^ d ≤ S := by omega
    have hphi0 : phi12 tau H t S = 0 := by
      unfold phi12
      rw [phi12Sum_congr_le (tau * H) (tau * H) (fun c _ => (repTreeDP_eq_of_allLabelsBelow hdt ht S c).2 hge)]
      rw [phi12Sum_zero_after_bound (fun _ => 0) (tau * H) 0 (fun _ _ => rfl) (tau * H) (Nat.zero_le _)]
      simp [phi12Sum]
    rw [hphi0, Nat.mul_zero]; exact Nat.zero_le _

theorem kronUpper_embed {d tau ccap : Nat} (hdt : d ≤ tau)
    {tbl : Trie} {t : RepBinTree} (ht : AllLabelsBelow d t) (hK : KronUpper d ccap tbl t) :
    KronUpper tau ccap (embedTrie (tau - d) tbl) t := by
  have hsum : d + (tau - d) = tau := Nat.add_sub_of_le hdt
  have hwfT : TrieWF tau (embedTrie (tau - d) tbl) := by
    have h := trieWF_embedTrie (tau - d) d tbl hK.1; rwa [hsum] at h
  have hgetT : ∀ X, trieGet tau (embedTrie (tau - d) tbl) X = if X < 2 ^ d then trieGet d tbl X else 0 := by
    intro X; have h := trieGet_embedTrie (tau - d) d tbl hK.1 X; rwa [hsum] at h
  have h0 : trieGet tau (embedTrie (tau - d) tbl) 0 = 0 := by
    rw [hgetT 0]; simp only [Nat.two_pow_pos d, ↓reduceIte, hK.2.1]
  refine ⟨hwfT, h0, fun S c hS1 hSlt hc => ?_⟩
  by_cases hSd : S < 2 ^ d
  · rw [(repTreeDP_eq_of_allLabelsBelow hdt ht S c).1, hgetT S]
    simp only [hSd, ↓reduceIte]
    exact hK.2.2 S c hS1 hSd hc
  · rw [(repTreeDP_eq_of_allLabelsBelow hdt ht S c).2 (by omega)]
    exact Nat.zero_le _

inductive BTable where
  | zero : BTable
  | leaf (v : Nat) : BTable
  | node (xs : List BTable) : BTable
  deriving Repr

def lnth {α : Type} (dft : α) : Nat → List α → α
  | _, [] => dft
  | 0, x :: _ => x
  | n + 1, _ :: xs => lnth dft n xs

def bGet : BTable → List Nat → Nat
  | .zero, _ => 0
  | .leaf v, [] => v
  | .leaf _, _ :: _ => 0
  | .node xs, d :: ds => bGet (lnth .zero d xs) ds
  | .node _, [] => 0

def btVal : BTable → Nat
  | .leaf v => v
  | _ => 0

def btAt : BTable → Nat → BTable
  | .zero, _ => .zero
  | .leaf _, _ => .zero
  | .node xs, d => lnth .zero d xs

theorem btVal_eq (t : BTable) : btVal t = bGet t [] := by
  cases t <;> rfl

theorem bGet_btAt (t : BTable) (d : Nat) (ds : List Nat) :
    bGet (btAt t d) ds = bGet t (d :: ds) := by
  cases t <;> cases ds <;> rfl

def binCoeffFast (n k : Nat) : Nat :=
  if n ≤ 12 && k ≤ 12 then
    match n, k with
    | _, 0 => 1
    | n, 1 => n
    | 2, 2 => 1
    | 3, 2 => 3 | 3, 3 => 1
    | 4, 2 => 6 | 4, 3 => 4 | 4, 4 => 1
    | 5, 2 => 10 | 5, 3 => 10 | 5, 4 => 5 | 5, 5 => 1
    | 6, 2 => 15 | 6, 3 => 20 | 6, 4 => 15 | 6, 5 => 6 | 6, 6 => 1
    | 7, 2 => 21 | 7, 3 => 35 | 7, 4 => 35 | 7, 5 => 21 | 7, 6 => 7 | 7, 7 => 1
    | 8, 2 => 28 | 8, 3 => 56 | 8, 4 => 70 | 8, 5 => 56 | 8, 6 => 28 | 8, 7 => 8 | 8, 8 => 1
    | 9, 2 => 36 | 9, 3 => 84 | 9, 4 => 126 | 9, 5 => 126 | 9, 6 => 84 | 9, 7 => 36 | 9, 8 => 9 | 9, 9 => 1
    | 10, 2 => 45 | 10, 3 => 120 | 10, 4 => 210 | 10, 5 => 252 | 10, 6 => 210 | 10, 7 => 120 | 10, 8 => 45 | 10, 9 => 10 | 10, 10 => 1
    | 11, 2 => 55 | 11, 3 => 165 | 11, 4 => 330 | 11, 5 => 462 | 11, 6 => 462 | 11, 7 => 330 | 11, 8 => 165 | 11, 9 => 55 | 11, 10 => 11 | 11, 11 => 1
    | 12, 2 => 66 | 12, 3 => 220 | 12, 4 => 495 | 12, 5 => 792 | 12, 6 => 924 | 12, 7 => 792 | 12, 8 => 495 | 12, 9 => 220 | 12, 10 => 66 | 12, 11 => 12 | 12, 12 => 1
    | a, b => binCoeff a b
  else if k == 0 then 1 else if k == 1 then n else binCoeff n k

private theorem binCoeff_one : ∀ n : Nat, binCoeff n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [binCoeff, binCoeff_one n]; omega

private theorem binCoeffFast_small :
    allUpTo 13 (fun a => allUpTo 13 (fun b => decide (binCoeffFast a b = binCoeff a b))) = true := by
  decide +kernel

theorem binCoeffFast_eq (n k : Nat) : binCoeffFast n k = binCoeff n k := by
  by_cases h : n ≤ 12 ∧ k ≤ 12
  · have h1 := allUpTo_sound _ 13 binCoeffFast_small n (by omega)
    exact of_decide_eq_true (allUpTo_sound _ 13 h1 k (by omega))
  · have hf : (n ≤ 12 && k ≤ 12) = false := by
      apply Bool.eq_false_iff.mpr; intro e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e; exact h e
    simp only [binCoeffFast, hf, Bool.false_eq_true, ↓reduceIte]
    cases k with
    | zero => simp [binCoeff]
    | succ k' =>
        cases k' with
        | zero => exact (binCoeff_one n).symm
        | succ _ => rfl

def bConvLoop (cont : BTable → BTable → Nat → Nat)
    (xsL xsR : List BTable) (c mult acc : Nat) : Nat → Nat
  | 0 => acc
  | d + 1 =>
      match lnth .zero d xsL, lnth .zero (c - d) xsR with
      | .zero, _ => bConvLoop cont xsL xsR c mult acc d
      | _, .zero => bConvLoop cont xsL xsR c mult acc d
      | subL, subR =>
          bConvLoop cont xsL xsR c mult
            (acc + cont subL subR (mult * binCoeffFast c d)) d

def bConv (op : Nat → Nat → Nat) : BTable → BTable → List Nat → Nat → Nat
  | tL, tR, [], mult => mult * op (btVal tL) (btVal tR)
  | .node xsL, .node xsR, c :: cs, mult =>
      bConvLoop (fun sL sR m => bConv op sL sR cs m) xsL xsR c mult 0 (c + 1)
  | _, _, _ :: _, _ => 0

def tupleConv0 (op : Nat → Nat → Nat) :
    (List Nat → Nat) → (List Nat → Nat) → List Nat → Nat → Nat
  | F, G, [], mult => mult * op (F []) (G [])
  | F, G, c :: cs, mult =>
      sumUpTo (c + 1) fun d =>
        tupleConv0 op (fun ds => F (d :: ds)) (fun ds => G ((c - d) :: ds)) cs (mult * binCoeff c d)

private theorem tupleConv0_congr_left (op : Nat → Nat → Nat) {F1 F2 G : List Nat → Nat}
    (h : ∀ ds, F1 ds = F2 ds) : ∀ (cs : List Nat) (mult : Nat),
    tupleConv0 op F1 G cs mult = tupleConv0 op F2 G cs mult
  | [], mult => by simp [tupleConv0, h []]
  | c :: cs, mult => by
      simp only [tupleConv0]
      apply sumUpTo_congr; intro d _
      exact tupleConv0_congr_left op (fun ds => h (d :: ds)) cs (mult * binCoeff c d)

private theorem tupleConv0_congr_right (op : Nat → Nat → Nat) {F G1 G2 : List Nat → Nat}
    (h : ∀ ds, G1 ds = G2 ds) : ∀ (cs : List Nat) (mult : Nat),
    tupleConv0 op F G1 cs mult = tupleConv0 op F G2 cs mult
  | [], mult => by simp [tupleConv0, h []]
  | c :: cs, mult => by
      simp only [tupleConv0]
      apply sumUpTo_congr; intro d _
      exact tupleConv0_congr_right op (fun ds => h ((c - d) :: ds)) cs (mult * binCoeff c d)

private theorem tupleConv0_zero_left (op : Nat → Nat → Nat) (hopL : ∀ y, op 0 y = 0)
    (F G : List Nat → Nat) (hF : ∀ ds, F ds = 0) : ∀ (cs : List Nat) (mult : Nat),
    tupleConv0 op F G cs mult = 0
  | [], mult => by simp [tupleConv0, hF [], hopL]
  | c :: cs, mult => by
      simp only [tupleConv0]
      apply sumUpTo_congr (n := c + 1) (g := fun _ => 0) |> (fun hEq => by
        rw [hEq (fun d _ => tupleConv0_zero_left op hopL _ _ (fun ds => hF (d :: ds)) cs _)]
        clear hEq; induction c + 1 with
        | zero => rfl
        | succ k ih => simp [sumUpTo, ih])

private theorem tupleConv0_zero_right (op : Nat → Nat → Nat) (hopR : ∀ x, op x 0 = 0)
    (F G : List Nat → Nat) (hG : ∀ ds, G ds = 0) : ∀ (cs : List Nat) (mult : Nat),
    tupleConv0 op F G cs mult = 0
  | [], mult => by simp [tupleConv0, hG [], hopR]
  | c :: cs, mult => by
      have h0 : ∀ d, tupleConv0 op (fun ds => F (d :: ds)) (fun ds => G ((c - d) :: ds)) cs (mult * binCoeff c d) = 0 :=
        fun d => tupleConv0_zero_right op hopR _ _ (fun ds => hG ((c - d) :: ds)) cs _
      simp only [tupleConv0]
      rw [sumUpTo_congr (c + 1) (fun d _ => h0 d)]
      induction c + 1 with
      | zero => rfl
      | succ k ih => simp [sumUpTo, ih]

private theorem sumUpTo_zero (k : Nat) (f : Nat → Nat) (hf : ∀ d, f d = 0) :
    sumUpTo k f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumUpTo, ih, hf k]

private theorem bConvLoop_eq (op : Nat → Nat → Nat)
    (hopL : ∀ y, op 0 y = 0) (hopR : ∀ x, op x 0 = 0)
    (cs : List Nat)
    (ih : ∀ tL tR mult, bConv op tL tR cs mult = tupleConv0 op (bGet tL) (bGet tR) cs mult)
    (xsL xsR : List BTable) (c mult : Nat) :
    ∀ k acc : Nat,
      bConvLoop (fun sL sR m => bConv op sL sR cs m) xsL xsR c mult acc k =
      acc + sumUpTo k (fun d => tupleConv0 op
        (fun ds => bGet (.node xsL) (d :: ds)) (fun ds => bGet (.node xsR) ((c - d) :: ds))
        cs (mult * binCoeff c d))
  | 0, acc => by simp [bConvLoop, sumUpTo]
  | d + 1, acc => by
      have hSubL : ∀ ds, bGet (.node xsL) (d :: ds) = bGet (lnth .zero d xsL) ds := fun _ => rfl
      have hSubR : ∀ ds, bGet (.node xsR) ((c - d) :: ds) = bGet (lnth .zero (c - d) xsR) ds := fun _ => rfl
      have hCongr : tupleConv0 op (fun ds => bGet (.node xsL) (d :: ds))
          (fun ds => bGet (.node xsR) ((c - d) :: ds)) cs (mult * binCoeff c d) =
          tupleConv0 op (bGet (lnth .zero d xsL)) (bGet (lnth .zero (c - d) xsR)) cs (mult * binCoeff c d) := by
        rw [tupleConv0_congr_left op hSubL, tupleConv0_congr_right op hSubR]
      have hTermEq : (match lnth .zero d xsL, lnth .zero (c - d) xsR with
          | .zero, _ => 0
          | _, .zero => 0
          | subL, subR => bConv op subL subR cs (mult * binCoeffFast c d)) =
          tupleConv0 op (bGet (lnth .zero d xsL)) (bGet (lnth .zero (c - d) xsR)) cs (mult * binCoeff c d) := by
        cases hL : lnth .zero d xsL <;> cases hR : lnth .zero (c - d) xsR
        · dsimp only; exact (tupleConv0_zero_left op hopL (bGet .zero) _ (fun ds => by cases ds <;> rfl) cs _).symm
        · dsimp only; exact (tupleConv0_zero_left op hopL (bGet .zero) _ (fun ds => by cases ds <;> rfl) cs _).symm
        · dsimp only; exact (tupleConv0_zero_left op hopL (bGet .zero) _ (fun ds => by cases ds <;> rfl) cs _).symm
        · dsimp only; exact (tupleConv0_zero_right op hopR _ (bGet .zero) (fun ds => by cases ds <;> rfl) cs _).symm
        · dsimp only; rw [binCoeffFast_eq c d, ih]
        · dsimp only; rw [binCoeffFast_eq c d, ih]
        · dsimp only; exact (tupleConv0_zero_right op hopR _ (bGet .zero) (fun ds => by cases ds <;> rfl) cs _).symm
        · dsimp only; rw [binCoeffFast_eq c d, ih]
        · dsimp only; rw [binCoeffFast_eq c d, ih]
      have hStep : bConvLoop (fun sL sR m => bConv op sL sR cs m) xsL xsR c mult acc (d + 1) =
          bConvLoop (fun sL sR m => bConv op sL sR cs m) xsL xsR c mult
            (acc + tupleConv0 op (bGet (lnth .zero d xsL)) (bGet (lnth .zero (c - d) xsR)) cs (mult * binCoeff c d)) d := by
        rw [← hTermEq]; simp only [bConvLoop]
        cases lnth .zero d xsL <;> cases lnth .zero (c - d) xsR <;> simp [Nat.add_zero]
      rw [hStep, bConvLoop_eq op hopL hopR cs ih xsL xsR c mult d _, sumUpTo, hCongr]
      omega

theorem bConv_eq_tupleConv0 (op : Nat → Nat → Nat)
    (hopL : ∀ y, op 0 y = 0) (hopR : ∀ x, op x 0 = 0) :
    ∀ (cs : List Nat) (tL tR : BTable) (mult : Nat),
      bConv op tL tR cs mult = tupleConv0 op (bGet tL) (bGet tR) cs mult
  | [], tL, tR, mult => by
      simp only [bConv, tupleConv0, btVal_eq]
  | c :: cs, .zero, tR, mult => by
      simp only [bConv, tupleConv0]; symm
      exact sumUpTo_zero (c + 1) _ (fun d => tupleConv0_zero_left op hopL _ _ (fun _ => rfl) cs _)
  | c :: cs, .leaf v, tR, mult => by
      simp only [bConv, tupleConv0]; symm
      exact sumUpTo_zero (c + 1) _ (fun d => tupleConv0_zero_left op hopL _ _ (fun _ => rfl) cs _)
  | c :: cs, .node xsL, .zero, mult => by
      simp only [bConv, tupleConv0]; symm
      exact sumUpTo_zero (c + 1) _ (fun d => tupleConv0_zero_right op hopR _ _ (fun _ => rfl) cs _)
  | c :: cs, .node xsL, .leaf v, mult => by
      simp only [bConv, tupleConv0]; symm
      exact sumUpTo_zero (c + 1) _ (fun d => tupleConv0_zero_right op hopR _ _ (fun _ => rfl) cs _)
  | c :: cs, .node xsL, .node xsR, mult => by
      simp only [bConv]
      rw [bConvLoop_eq op hopL hopR cs (bConv_eq_tupleConv0 op hopL hopR cs) xsL xsR c mult (c + 1) 0,
          Nat.zero_add]
      rfl

def decodeTuple : List Nat → Nat → List Nat
  | [], _ => []
  | d :: ds, sig => (sig % (d + 1)) :: decodeTuple ds (sig / (d + 1))

def mixWeightsAux : Nat → List Nat → List Nat
  | _, [] => []
  | stride, d :: ds => stride :: mixWeightsAux (stride * (d + 1)) ds

def mixWeights (dims : List Nat) : List Nat :=
  mixWeightsAux 1 dims

def bGetSig (dims : List Nat) (bt : BTable) (sig : Nat) : Nat :=
  bGet bt (decodeTuple dims sig)

theorem mixWeightsAux_length : ∀ (stride : Nat) (dims : List Nat),
    (mixWeightsAux stride dims).length = dims.length
  | _, [] => rfl
  | s, d :: ds => by simp [mixWeightsAux, mixWeightsAux_length (s * (d + 1)) ds]

theorem mixWeights_length (dims : List Nat) : (mixWeights dims).length = dims.length :=
  mixWeightsAux_length 1 dims

private theorem listMap_mul_mul (k m : Nat) : ∀ xs : List Nat,
    List.map (fun w => k * w) (List.map (fun w => m * w) xs) = List.map (fun w => (k * m) * w) xs
  | [] => rfl
  | x :: xs => by simp only [List.map, Nat.mul_assoc, listMap_mul_mul k m xs]

private theorem mixWeightsAux_eq_map : ∀ (dims : List Nat) (k : Nat),
    mixWeightsAux k dims = List.map (fun w => k * w) (mixWeightsAux 1 dims)
  | [], _ => rfl
  | d :: ds, k => by
      simp only [mixWeightsAux, List.map, Nat.mul_one]
      rw [mixWeightsAux_eq_map ds (k * (d + 1)), mixWeightsAux_eq_map ds (1 * (d + 1)),
          Nat.one_mul, listMap_mul_mul]

private theorem dotList_map_mul (k : Nat) : ∀ (ws cs : List Nat),
    dotList (List.map (fun w => k * w) ws) cs = k * dotList ws cs
  | [], _ => by simp [dotList]
  | _ :: _, [] => by simp [dotList]
  | w :: ws, c :: cs => by
      simp only [List.map, dotList, dotList_map_mul k ws cs, Nat.mul_add]
      congr 1
      exact Nat.mul_left_comm c k w

theorem decodeTuple_zero : ∀ dims : List Nat,
    decodeTuple dims 0 = List.replicate dims.length 0
  | [] => rfl
  | d :: ds => by simp [decodeTuple, decodeTuple_zero ds, List.replicate]

theorem decodeTuple_step (d : Nat) (ds : List Nat) (c q : Nat) (hc : c < d + 1) :
    decodeTuple (d :: ds) (c + (d + 1) * q) = c :: decodeTuple ds q := by
  simp only [decodeTuple]
  have hm : (c + (d + 1) * q) % (d + 1) = c := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hd : (c + (d + 1) * q) / (d + 1) = q := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos d), Nat.div_eq_of_lt hc, Nat.zero_add]
  rw [hm, hd]

theorem decodeTuple_dotList_mixWeights : ∀ (dims cs : List Nat),
    TupleBound cs dims → decodeTuple dims (dotList (mixWeights dims) cs) = cs
  | [], [], _ => rfl
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h
  | d :: ds, c :: cs, ⟨hc, htb⟩ => by
      have hlen : mixWeights (d :: ds) = 1 :: List.map (fun w => (d + 1) * w) (mixWeights ds) := by
        rw [mixWeights, mixWeightsAux, Nat.one_mul, mixWeightsAux_eq_map ds (d + 1)]; rfl
      rw [hlen, dotList, Nat.mul_one, dotList_map_mul,
          decodeTuple_step d ds c _ (Nat.lt_succ_of_le hc),
          decodeTuple_dotList_mixWeights ds cs htb]

private theorem bucketConvAux_fun_congr (op : Nat → Nat → Nat)
    {F1 F2 G1 G2 : Nat → Nat} (hF : ∀ x, F1 x = F2 x) (hG : ∀ y, G1 y = G2 y) :
    ∀ (ws cs : List Nat) (mult sigL sigR : Nat),
      bucketConvAux op F1 G1 ws cs mult sigL sigR =
      bucketConvAux op F2 G2 ws cs mult sigL sigR
  | [], _, mult, sigL, sigR => by simp [bucketConvAux, hF, hG]
  | _ :: _, [], _, _, _ => rfl
  | _ :: ws, c :: cs, mult, sigL, sigR => by
      simp only [bucketConvAux]
      apply sumUpTo_congr; intro d _
      exact bucketConvAux_fun_congr op hF hG ws cs _ _ _

private theorem bucketConvAux_map_mul (op : Nat → Nat → Nat) (k : Nat)
    (F G : Nat → Nat) (offL offR : Nat) :
    ∀ (ws cs : List Nat) (mult qL qR : Nat),
      bucketConvAux op F G (List.map (fun w => k * w) ws) cs mult (offL + k * qL) (offR + k * qR) =
      bucketConvAux op (fun x => F (offL + k * x)) (fun y => G (offR + k * y)) ws cs mult qL qR
  | [], _, mult, qL, qR => by simp [bucketConvAux]
  | _ :: _, [], _, _, _ => rfl
  | w :: ws, c :: cs, mult, qL, qR => by
      simp only [List.map, bucketConvAux]
      apply sumUpTo_congr; intro d _
      have hL : offL + k * qL + d * (k * w) = offL + k * (qL + d * w) := by
        rw [Nat.mul_add, ← Nat.add_assoc]; congr 1
        exact Nat.mul_left_comm d k w
      have hR : offR + k * qR + (c - d) * (k * w) = offR + k * (qR + (c - d) * w) := by
        rw [Nat.mul_add, ← Nat.add_assoc]; congr 1
        exact Nat.mul_left_comm (c - d) k w
      rw [hL, hR]
      exact bucketConvAux_map_mul op k F G offL offR ws cs (mult * binCoeff c d) _ _

theorem bucketConvAux_eq_tupleConv0 (op : Nat → Nat → Nat) :
    ∀ (dims cs : List Nat) (F G : List Nat → Nat) (mult : Nat),
      TupleBound cs dims →
      bucketConvAux op (fun sig => F (decodeTuple dims sig)) (fun sig => G (decodeTuple dims sig))
        (mixWeights dims) cs mult 0 0 =
      tupleConv0 op F G cs mult
  | [], [], _, _, mult, _ => by simp [mixWeights, mixWeightsAux, bucketConvAux, tupleConv0, decodeTuple]
  | _ :: _, [], _, _, _, h => False.elim h
  | [], _ :: _, _, _, _, h => False.elim h
  | d :: ds, c :: cs, F, G, mult, ⟨hc, htb⟩ => by
      have hmw : mixWeights (d :: ds) = 1 :: List.map (fun w => (d + 1) * w) (mixWeights ds) := by
        rw [mixWeights, mixWeightsAux, Nat.one_mul, mixWeightsAux_eq_map ds (d + 1)]; rfl
      rw [hmw]
      simp only [bucketConvAux, tupleConv0]
      apply sumUpTo_congr; intro x hx
      have hxd : x < d + 1 := by omega
      have hcxd : c - x < d + 1 := by omega
      have hx0 : 0 + x * 1 = x + (d + 1) * 0 := by omega
      have hcx0 : 0 + (c - x) * 1 = (c - x) + (d + 1) * 0 := by omega
      rw [hx0, hcx0, bucketConvAux_map_mul op (d + 1) _ _ x (c - x) (mixWeights ds) cs _ 0 0]
      have hStepF : ∀ q, F (decodeTuple (d :: ds) (x + (d + 1) * q)) = F (x :: decodeTuple ds q) :=
        fun q => by rw [decodeTuple_step d ds x q hxd]
      have hStepG : ∀ q, G (decodeTuple (d :: ds) ((c - x) + (d + 1) * q)) = G ((c - x) :: decodeTuple ds q) :=
        fun q => by rw [decodeTuple_step d ds (c - x) q hcxd]
      rw [bucketConvAux_fun_congr op hStepF hStepG (mixWeights ds) cs (mult * binCoeff c x) 0 0]
      exact bucketConvAux_eq_tupleConv0 op ds cs (fun r => F (x :: r)) (fun r => G ((c - x) :: r))
        (mult * binCoeff c x) htb

theorem bucketConvAux_eq_bConv (op : Nat → Nat → Nat)
    (hopL : ∀ y, op 0 y = 0) (hopR : ∀ x, op x 0 = 0)
    (dims cs : List Nat) (tL tR : BTable) (mult : Nat) (htb : TupleBound cs dims) :
    bucketConvAux op (bGetSig dims tL) (bGetSig dims tR) (mixWeights dims) cs mult 0 0 =
    bConv op tL tR cs mult := by
  unfold bGetSig
  rw [bucketConvAux_eq_tupleConv0 op dims cs (bGet tL) (bGet tR) mult htb,
      bConv_eq_tupleConv0 op hopL hopR cs tL tR mult]

def checkTuples (f : List Nat → Bool) : List Nat → List Nat → Bool → Bool
  | [], accRev, nz => !nz || f accRev.reverse
  | d :: ds, accRev, nz =>
      allUpTo (d + 1) fun c => checkTuples f ds (c :: accRev) (nz || decide (0 < c))

theorem allUpTo_of_3 {P : Nat → Bool}
    (h0 : P 0 = true) (h1 : P 1 = true) (h2 : P 2 = true) :
    allUpTo 3 P = true := by
  simp [allUpTo, h0, h1, h2]

theorem allUpTo_of_4 {P : Nat → Bool}
    (h0 : P 0 = true) (h1 : P 1 = true) (h2 : P 2 = true) (h3 : P 3 = true) :
    allUpTo 4 P = true := by
  simp [allUpTo, h0, h1, h2, h3]

theorem allUpTo_of_5 {P : Nat → Bool}
    (h0 : P 0 = true) (h1 : P 1 = true) (h2 : P 2 = true) (h3 : P 3 = true) (h4 : P 4 = true) :
    allUpTo 5 P = true := by
  simp [allUpTo, h0, h1, h2, h3, h4]

theorem checkTuples_sound (f : List Nat → Bool) :
    ∀ (dims cs accRev : List Nat) (nz : Bool),
      TupleBound cs dims →
      checkTuples f dims accRev nz = true →
      (nz || listAnyPos cs) = false ∨ f (accRev.reverse ++ cs) = true
  | [], [], accRev, nz, _, h => by
      simp only [checkTuples, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h with hnz | hf
      · left; simp [hnz, listAnyPos]
      · right; simpa using hf
  | _ :: _, [], _, _, htb, _ => False.elim htb
  | [], _ :: _, _, _, htb, _ => False.elim htb
  | d :: ds, c :: cs, accRev, nz, ⟨hc, htb⟩, h => by
      simp only [checkTuples] at h
      have hc1 := allUpTo_sound _ (d + 1) h c (Nat.lt_succ_of_le hc)
      have hsub := checkTuples_sound f ds cs (c :: accRev) (nz || decide (0 < c)) htb hc1
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hsub
      rcases hsub with h0 | hf
      · left
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h0 ⊢
        simp only [listAnyPos, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨h0.1.1, h0.1.2, h0.2⟩
      · right; exact hf

theorem checkTuples_pos_sound (f : List Nat → Bool) (dims cs : List Nat)
    (htb : TupleBound cs dims) (hnz : listAnyPos cs = true)
    (h : checkTuples f dims [] false = true) :
    f cs = true := by
  have h1 := checkTuples_sound f dims cs [] false htb h
  simp only [List.reverse_nil, List.nil_append, hnz, Bool.or_true, Bool.true_eq_false, false_or] at h1
  exact h1

theorem checkTuples_all_sound (f : List Nat → Bool) (dims cs : List Nat)
    (htb : TupleBound cs dims) (h : checkTuples f dims [] true = true) :
    f cs = true := by
  have h1 := checkTuples_sound f dims cs [] true htb h
  simp only [List.reverse_nil, List.nil_append, Bool.true_or, Bool.true_eq_false, false_or] at h1
  exact h1

private theorem bGetSig_sigOf {bt : BTable} {bs dims : List Nat} {S : Nat}
    (hMem : ∀ b ∈ bs, b < dims.length)
    (hDims : checkDims dims (mixWeights dims) bs = true) :
    bGetSig dims bt (sigOf (mixWeights dims) bs S) = bGet bt (countsOf dims.length bs S) := by
  have hMemW : ∀ b ∈ bs, b < (mixWeights dims).length := fun b hb => by
    rw [mixWeights_length]; exact hMem b hb
  have hBnd : TupleBound (countsOf dims.length bs S) dims := by
    rw [← mixWeights_length dims]
    exact tupleBound_countsOf dims (mixWeights dims) bs S hDims
  unfold bGetSig
  rw [← dotList_countsOf (mixWeights dims) bs S hMemW, mixWeights_length,
      decodeTuple_dotList_mixWeights dims _ hBnd]

private theorem tupleBound_countsOf_dims {dims bs : List Nat} (S : Nat)
    (hDims : checkDims dims (mixWeights dims) bs = true) :
    TupleBound (countsOf dims.length bs S) dims := by
  rw [← mixWeights_length dims]
  exact tupleBound_countsOf dims (mixWeights dims) bs S hDims

theorem bucketZH_b_of_low {tau d sh : Nat} {tbl : Trie} {t : RepBinTree}
    {bt : BTable} {bs dims : List Nat}
    (htau : 1 ≤ tau) (hd : 1 ≤ d) (hdt : d ≤ tau)
    (_hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (ht : AllLabelsBelow d t) (hZ : ZHUpper d tbl t)
    (hChk : checkRangeBin (fun x => (x == 0) ||
      decide (trieGet d tbl x ≤ bGet bt (countsOf dims.length bs (rotL tau sh x)))) d 0 = true) :
    BucketZH tau (bGetSig dims bt) (mixWeights dims) bs (shiftTree tau sh t) := by
  unfold BucketZH
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hZ_tau := zhUpper_embed hd hdt ht hZ
  have ht_tau := allLabelsBelow_mono hdt ht
  refine zhUpper_shiftTree_rotR htau ht_tau hZ_tau (trieWF_trieOfFn tau _) (fun S hS1 hSlt => ?_)
  have hsum : d + (tau - d) = tau := Nat.add_sub_of_le hdt
  have hgetT : ∀ X, trieGet tau (embedTrie (tau - d) tbl) X = if X < 2 ^ d then trieGet d tbl X else 0 := by
    intro X; have h := trieGet_embedTrie (tau - d) d tbl hZ.1 X; rwa [hsum] at h
  rw [trieGet_trieOfFn tau _ S hSlt, bGetSig_sigOf hMem hDims, hgetT (rotR tau sh S)]
  by_cases hxd : rotR tau sh S < 2 ^ d
  · simp only [hxd, ↓reduceIte]
    have hx1 : 1 ≤ rotR tau sh S := rotR_ne_zero tau hS1 hSlt
    have hxf : (rotR tau sh S == 0) = false :=
      Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
    have h1 := checkRangeBin_sound _ d 0 hChk (rotR tau sh S) hxd
    simp only [Nat.zero_add, hxf, Bool.false_or, decide_eq_true_eq] at h1
    rwa [rotL_rotR tau sh S hSlt] at h1
  · simp only [hxd, ↓reduceIte]; exact Nat.zero_le _

theorem bucketZH_b_comb {tau : Nat} {btL btR btOut : BTable} {bs dims : List Nat}
    {l r : RepBinTree}
    (htau : 1 ≤ tau) (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (hZL : BucketZH tau (bGetSig dims btL) (mixWeights dims) bs l)
    (hZR : BucketZH tau (bGetSig dims btR) (mixWeights dims) bs r)
    (hStep : checkTuples (fun cs =>
      decide ((bGet btL cs + bGet btR cs + 1) / 2 + bConv zhMulLit btL btR cs 1 ≤ bGet btOut cs))
      dims [] false = true) :
    BucketZH tau (bGetSig dims btOut) (mixWeights dims) bs (.node l r) := by
  unfold BucketZH at hZL hZR ⊢
  apply zhComb_sound htau hZL hZR (trieWF_trieOfFn tau _)
  intro S hS1 hSlt
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hMemW : ∀ b ∈ bs, b < (mixWeights dims).length := fun b hb => by
    rw [mixWeights_length]; exact hMem b hb
  have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
  rw [trieGet_trieOfFn tau _ S hSlt, bGetSig_sigOf hMem hDims]
  unfold zhStepFn
  rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ S hSlt,
      bGetSig_sigOf hMem hDims, bGetSig_sigOf hMem hDims]
  rw [sumSplits_eq_sumDisjointOp zhMulOp zhMulOp_zero_left zhMulOp_zero_right tau _ _
    (trieWF_trieOfFn tau _) (trieWF_trieOfFn tau _) S]
  have hCongr : sumDisjointOp zhMulOp
      (trieGet tau (trieOfFn tau (fun S => bGetSig dims btL (sigOf (mixWeights dims) bs S))))
      (trieGet tau (trieOfFn tau (fun S => bGetSig dims btR (sigOf (mixWeights dims) bs S)))) tau S =
      sumDisjointOp zhMulOp
        (fun x => bGetSig dims btL (0 + sigOf (mixWeights dims) bs x))
        (fun y => bGetSig dims btR (0 + sigOf (mixWeights dims) bs y)) bs.length S := by
    rw [hbsLen]
    apply sumDisjointOp_congr
    · intro x hx; rw [trieGet_trieOfFn tau _ x (hbsLen ▸ hx), Nat.zero_add]
    · intro y hy; rw [trieGet_trieOfFn tau _ y (hbsLen ▸ hy), Nat.zero_add]
  rw [hCongr, sumDisjointOp_bucket zhMulOp (bGetSig dims btL) (bGetSig dims btR) (mixWeights dims) bs S 0 0 hMemW hSL]
  rw [← bucketConvAux_op_congr zhMulLit_eq (bGetSig dims btL) (bGetSig dims btR) (mixWeights dims) _ 1 0 0]
  have hBnd := tupleBound_countsOf_dims S hDims
  have hnz : listAnyPos (countsOf dims.length bs S) = true := countsOf_any_pos dims.length bs S hMem hS1 hSL
  rw [mixWeights_length, bucketConvAux_eq_bConv zhMulLit
    (fun y => by rw [zhMulLit_eq]; exact zhMulOp_zero_left y)
    (fun x => by rw [zhMulLit_eq]; exact zhMulOp_zero_right x) dims _ btL btR 1 hBnd]
  exact of_decide_eq_true (checkTuples_pos_sound _ dims _ hBnd hnz hStep)

def anyUpToBool : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyUpToBool n f

theorem anyUpToBool_sound (f : Nat → Bool) : ∀ n : Nat,
    anyUpToBool n f = true → ∃ k, k < n ∧ f k = true
  | 0, h => by simp [anyUpToBool] at h
  | n + 1, h => by
      simp only [anyUpToBool, Bool.or_eq_true] at h
      rcases h with hfn | hrec
      · exact ⟨n, Nat.lt_succ_self n, hfn⟩
      · rcases anyUpToBool_sound f n hrec with ⟨k, hk, hfk⟩
        exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n), hfk⟩

def listNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && listNatEq xs ys
  | _, _ => false

theorem listNatEq_sound : ∀ xs ys : List Nat, listNatEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [listNatEq] at h
  | [], _ :: _, h => by simp [listNatEq] at h
  | x :: xs, y :: ys, h => by
      simp only [listNatEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, listNatEq_sound xs ys h.2]

def listMemNat (x : List Nat) : List (List Nat) → Bool
  | [] => false
  | y :: ys => listNatEq x y || listMemNat x ys

theorem listMemNat_sound (x : List Nat) : ∀ xs : List (List Nat),
    listMemNat x xs = true → x ∈ xs
  | [], h => by simp [listMemNat] at h
  | y :: ys, h => by
      simp only [listMemNat, Bool.or_eq_true] at h
      rcases h with hxy | hrec
      · rw [listNatEq_sound x y hxy]; exact List.Mem.head _
      · exact List.Mem.tail _ (listMemNat_sound x ys hrec)

def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

theorem zhStepFn_rotR2 {tau : Nat} {tL tR : Trie}
    (hwL : TrieWF tau tL) (hwR : TrieWF tau tR)
    (hL : ∀ S, S < 2 ^ tau → trieGet tau tL (rotR tau 2 S) = trieGet tau tL S)
    (hR : ∀ S, S < 2 ^ tau → trieGet tau tR (rotR tau 2 S) = trieGet tau tR S) :
    ∀ S, S < 2 ^ tau → zhStepFn tau tL tR (rotR tau 2 S) = zhStepFn tau tL tR S := by
  intro S hSlt
  have h1 : rotR tau 2 S = rotR1 tau (rotR1 tau S) := by simp [rotR, Nat.mod_eq_of_lt hSlt]
  unfold zhStepFn
  rw [hL S hSlt, hR S hSlt]
  congr 1
  rw [h1,
      sumSplits_eq_sumDisjointOp zhMulOp zhMulOp_zero_left zhMulOp_zero_right tau tL tR hwL hwR _,
      sumSplits_eq_sumDisjointOp zhMulOp zhMulOp_zero_left zhMulOp_zero_right tau tL tR hwL hwR S,
      ← sumDisjointOp_rotR1 zhMulOp (trieGet tau tL) (trieGet tau tR) tau (rotR1 tau S) (rotR1_lt tau S),
      ← sumDisjointOp_rotR1 zhMulOp (fun x => trieGet tau tL (rotR1 tau x))
          (fun y => trieGet tau tR (rotR1 tau y)) tau S hSlt]
  apply sumDisjointOp_congr zhMulOp tau S
  · intro x hx
    have hx2 : rotR1 tau (rotR1 tau x) = rotR tau 2 x := by simp [rotR, Nat.mod_eq_of_lt hx]
    rw [hx2, hL x hx]
  · intro y hy
    have hy2 : rotR1 tau (rotR1 tau y) = rotR tau 2 y := by simp [rotR, Nat.mod_eq_of_lt hy]
    rw [hy2, hR y hy]

def checkAllList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && checkAllList p xs

theorem checkAllList_sound {α : Type} (p : α → Bool) : ∀ (xs : List α),
    checkAllList p xs = true → ∀ x ∈ xs, p x = true
  | [], _, _, hx => by cases hx
  | _ :: xs, h, y, hy => by
      simp only [checkAllList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h.1
      · exact checkAllList_sound p xs h.2 y hy'

theorem bucketZH_b_comb_reps {tau : Nat} {btL btR btOut : BTable} {bs dims : List Nat}
    {l r : RepBinTree} (rotCs : List Nat → List Nat) (orbN : Nat) (repTuples : List (List Nat))
    (htau : 1 ≤ tau) (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (hZL : BucketZH tau (bGetSig dims btL) (mixWeights dims) bs l)
    (hZR : BucketZH tau (bGetSig dims btR) (mixWeights dims) bs r)
    (hCountsRot : checkRangeBin (fun S =>
      decide (countsOf dims.length bs (rotR tau 2 S) = rotCs (countsOf dims.length bs S))) tau 0 = true)
    (hInvL : checkTuples (fun cs => decide (bGet btL (rotCs cs) = bGet btL cs)) dims [] true = true)
    (hInvR : checkTuples (fun cs => decide (bGet btR (rotCs cs) = bGet btR cs)) dims [] true = true)
    (hInvOut : checkTuples (fun cs => decide (bGet btOut (rotCs cs) = bGet btOut cs)) dims [] true = true)
    (hCov : checkTuples (fun cs =>
      anyUpToBool orbN (fun k => listMemNat (iterFn rotCs k cs) repTuples)) dims [] false = true)
    (hReps : checkAllList (fun cs =>
      decide ((bGet btL cs + bGet btR cs + 1) / 2 + bConv zhMulLit btL btR cs 1 ≤ bGet btOut cs))
      repTuples = true) :
    BucketZH tau (bGetSig dims btOut) (mixWeights dims) bs (.node l r) := by
  unfold BucketZH at hZL hZR ⊢
  let tL := trieOfFn tau (fun S => bGetSig dims btL (sigOf (mixWeights dims) bs S))
  let tR := trieOfFn tau (fun S => bGetSig dims btR (sigOf (mixWeights dims) bs S))
  let tOut := trieOfFn tau (fun S => bGetSig dims btOut (sigOf (mixWeights dims) bs S))
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hMemW : ∀ b ∈ bs, b < (mixWeights dims).length := fun b hb => by
    rw [mixWeights_length]; exact hMem b hb
  have hCR : ∀ S, S < 2 ^ tau → countsOf dims.length bs (rotR tau 2 S) = rotCs (countsOf dims.length bs S) := by
    intro S hSlt
    simpa [Nat.zero_add] using checkRangeBin_sound _ tau 0 hCountsRot S hSlt
  have hInvFn : ∀ (bt : BTable),
      checkTuples (fun cs => decide (bGet bt (rotCs cs) = bGet bt cs)) dims [] true = true →
      ∀ S, S < 2 ^ tau →
        trieGet tau (trieOfFn tau (fun X => bGetSig dims bt (sigOf (mixWeights dims) bs X))) (rotR tau 2 S) =
        trieGet tau (trieOfFn tau (fun X => bGetSig dims bt (sigOf (mixWeights dims) bs X))) S := by
    intro bt hInv S hSlt
    rw [trieGet_trieOfFn tau _ (rotR tau 2 S) (rotR_lt tau 2 S), trieGet_trieOfFn tau _ S hSlt,
        bGetSig_sigOf hMem hDims, bGetSig_sigOf hMem hDims, hCR S hSlt]
    exact of_decide_eq_true (checkTuples_all_sound _ dims _ (tupleBound_countsOf_dims S hDims) hInv)
  have htL2 := hInvFn btL hInvL
  have htR2 := hInvFn btR hInvR
  have htO2 := hInvFn btOut hInvOut
  have hStep2 : ∀ S, S < 2 ^ tau → zhStepFn tau tL tR (rotR tau 2 S) = zhStepFn tau tL tR S :=
    zhStepFn_rotR2 (trieWF_trieOfFn tau _) (trieWF_trieOfFn tau _) htL2 htR2
  have hIter : ∀ k S, S < 2 ^ tau →
      zhStepFn tau tL tR (rotR tau (2 * k) S) = zhStepFn tau tL tR S ∧
      trieGet tau tOut (rotR tau (2 * k) S) = trieGet tau tOut S ∧
      countsOf dims.length bs (rotR tau (2 * k) S) = iterFn rotCs k (countsOf dims.length bs S) := by
    intro k
    induction k with
    | zero =>
        intro S hSlt
        simp [rotR, Nat.mod_eq_of_lt hSlt, iterFn]
    | succ k' ih =>
        intro S hSlt
        have hEq : 2 * (k' + 1) = 2 * k' + 2 := by omega
        have hlt' : rotR tau (2 * k') S < 2 ^ tau := rotR_lt tau (2 * k') S
        rcases ih S hSlt with ⟨ih1, ih2, ih3⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hEq, rotR_add tau (2 * k') 2 S hSlt, hStep2 _ hlt', ih1]
        · rw [hEq, rotR_add tau (2 * k') 2 S hSlt, htO2 _ hlt', ih2]
        · rw [hEq, rotR_add tau (2 * k') 2 S hSlt, hCR _ hlt', ih3]; rfl
  apply zhComb_sound htau hZL hZR (trieWF_trieOfFn tau _)
  intro S hS1 hSlt
  have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
  have hBndS := tupleBound_countsOf_dims S hDims
  have hnzS : listAnyPos (countsOf dims.length bs S) = true := countsOf_any_pos dims.length bs S hMem hS1 hSL
  have hCovS := checkTuples_pos_sound _ dims _ hBndS hnzS hCov
  rcases anyUpToBool_sound _ orbN hCovS with ⟨k, _, hmem⟩
  let S' := rotR tau (2 * k) S
  have hS'1 : 1 ≤ S' := rotR_ne_zero tau hS1 hSlt
  have hS'lt : S' < 2 ^ tau := rotR_lt tau (2 * k) S
  have hS'L : S' < 2 ^ bs.length := hbsLen ▸ hS'lt
  rcases hIter k S hSlt with ⟨hSt, hOt, hCt⟩
  have hIn : countsOf dims.length bs S' ∈ repTuples := by
    rw [hCt]; exact listMemNat_sound _ repTuples hmem
  have hLe := of_decide_eq_true (checkAllList_sound _ repTuples hReps _ hIn)
  have hBnd' := tupleBound_countsOf_dims S' hDims
  have hStepEq' : zhStepFn tau tL tR S' =
      (bGet btL (countsOf dims.length bs S') + bGet btR (countsOf dims.length bs S') + 1) / 2 +
      bConv zhMulLit btL btR (countsOf dims.length bs S') 1 := by
    unfold zhStepFn tL tR
    rw [trieGet_trieOfFn tau _ S' hS'lt, trieGet_trieOfFn tau _ S' hS'lt,
        bGetSig_sigOf hMem hDims, bGetSig_sigOf hMem hDims]
    rw [sumSplits_eq_sumDisjointOp zhMulOp zhMulOp_zero_left zhMulOp_zero_right tau _ _
      (trieWF_trieOfFn tau _) (trieWF_trieOfFn tau _) S']
    have hCongr : sumDisjointOp zhMulOp
        (trieGet tau (trieOfFn tau (fun X => bGetSig dims btL (sigOf (mixWeights dims) bs X))))
        (trieGet tau (trieOfFn tau (fun X => bGetSig dims btR (sigOf (mixWeights dims) bs X)))) tau S' =
        sumDisjointOp zhMulOp
          (fun x => bGetSig dims btL (0 + sigOf (mixWeights dims) bs x))
          (fun y => bGetSig dims btR (0 + sigOf (mixWeights dims) bs y)) bs.length S' := by
      rw [hbsLen]
      apply sumDisjointOp_congr
      · intro x hx; rw [trieGet_trieOfFn tau _ x (hbsLen ▸ hx), Nat.zero_add]
      · intro y hy; rw [trieGet_trieOfFn tau _ y (hbsLen ▸ hy), Nat.zero_add]
    rw [hCongr, sumDisjointOp_bucket zhMulOp (bGetSig dims btL) (bGetSig dims btR)
      (mixWeights dims) bs S' 0 0 hMemW hS'L]
    rw [← bucketConvAux_op_congr zhMulLit_eq (bGetSig dims btL) (bGetSig dims btR) (mixWeights dims) _ 1 0 0]
    rw [mixWeights_length, bucketConvAux_eq_bConv zhMulLit
      (fun y => by rw [zhMulLit_eq]; exact zhMulOp_zero_left y)
      (fun x => by rw [zhMulLit_eq]; exact zhMulOp_zero_right x) dims _ btL btR 1 hBnd']
  have hOutEq' : trieGet tau tOut S' = bGet btOut (countsOf dims.length bs S') := by
    unfold tOut
    rw [trieGet_trieOfFn tau _ S' hS'lt, bGetSig_sigOf hMem hDims]
  rw [← hSt, ← hOt, hStepEq', hOutEq']
  exact hLe

theorem bucketZH_b_shiftEven {tau k : Nat} {bt : BTable} {bs dims : List Nat}
    {t : RepBinTree} (rotCs : List Nat → List Nat)
    (htau : 1 ≤ tau) (ht : AllLabelsBelow tau t)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (hZ : BucketZH tau (bGetSig dims bt) (mixWeights dims) bs t)
    (hCountsRot : checkRangeBin (fun S =>
      decide (countsOf dims.length bs (rotR tau 2 S) = rotCs (countsOf dims.length bs S))) tau 0 = true)
    (hInv : checkTuples (fun cs => decide (bGet bt (rotCs cs) = bGet bt cs)) dims [] true = true) :
    BucketZH tau (bGetSig dims bt) (mixWeights dims) bs (shiftTree tau (2 * k) t) := by
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hstep2 : ∀ S, S < 2 ^ tau →
      bGetSig dims bt (sigOf (mixWeights dims) bs (rotR tau 2 S)) =
      bGetSig dims bt (sigOf (mixWeights dims) bs S) := by
    intro S hSlt
    have hCR : countsOf dims.length bs (rotR tau 2 S) = rotCs (countsOf dims.length bs S) := by
      simpa [Nat.zero_add] using checkRangeBin_sound _ tau 0 hCountsRot S hSlt
    rw [bGetSig_sigOf hMem hDims, bGetSig_sigOf hMem hDims, hCR]
    exact of_decide_eq_true (checkTuples_all_sound _ dims _ (tupleBound_countsOf_dims S hDims) hInv)
  have hstepk : ∀ m S, S < 2 ^ tau →
      bGetSig dims bt (sigOf (mixWeights dims) bs (rotR tau (2 * m) S)) =
      bGetSig dims bt (sigOf (mixWeights dims) bs S) := by
    intro m
    induction m with
    | zero => intro S hSlt; simp [rotR, Nat.mod_eq_of_lt hSlt]
    | succ m' ih =>
        intro S hSlt
        have hEq : 2 * (m' + 1) = 2 * m' + 2 := by omega
        rw [hEq, rotR_add tau (2 * m') 2 S hSlt, hstep2 _ (rotR_lt tau (2 * m') S), ih S hSlt]
  unfold BucketZH at hZ ⊢
  apply zhUpper_shiftTree_rotR htau ht hZ (trieWF_trieOfFn tau _)
  intro S _ hSlt
  rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ (rotR tau (2 * k) S) (rotR_lt tau (2 * k) S)]
  rw [hstepk k S hSlt]
  exact Nat.le_refl _

theorem bucketZH_b_collapse_1D {tau : Nat} {bt : BTable} {W : Nat → Nat}
    {bs dims : List Nat} {tr : RepBinTree}
    (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (hZ : BucketZH tau (bGetSig dims bt) (mixWeights dims) bs tr)
    (hMap : checkTuples (fun cs => decide (bGet bt cs ≤ W (sumList cs))) dims [] false = true) :
    WeightZH tau W tr := by
  unfold BucketZH at hZ; unfold WeightZH BucketZH
  apply zhUpper_le_trie hZ (trieWF_trieOfFn tau _)
  intro S hS1 hSlt
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
  rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ S hSlt,
      bGetSig_sigOf hMem hDims, sigOf_weight]
  have hBnd := tupleBound_countsOf_dims S hDims
  have hnz : listAnyPos (countsOf dims.length bs S) = true := countsOf_any_pos dims.length bs S hMem hS1 hSL
  have hchk := of_decide_eq_true (checkTuples_pos_sound _ dims _ hBnd hnz hMap)
  rwa [← hbsLen, ← sumList_countsOf dims.length bs S hMem]

theorem bucketZH_b_root_refute {tau K tOpen : Nat} {l r : RepBinTree}
    {btL btR : BTable} {bs dims : List Nat}
    (htau : 1 ≤ tau) (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (heq : canonicalRepHeap tau K = .node l r)
    (hZL : BucketZH tau (bGetSig dims btL) (mixWeights dims) bs l)
    (hZR : BucketZH tau (bGetSig dims btR) (mixWeights dims) bs r)
    (href : ((bGet btL (countElems dims.length bs) + bGet btR (countElems dims.length bs) + 1) / 2 +
      bConv zhMulLit btL btR (countElems dims.length bs) 1) * 2 ^ (tOpen + 25) <
      2 ^ (tau * K + wGrind tau K) * p280Lit) :
    ¬ interleavedAdmissible tau K tOpen := by
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hMemW : ∀ b ∈ bs, b < (mixWeights dims).length := fun b hb => by
    rw [mixWeights_length]; exact hMem b hb
  have hbsMemW : checkList (fun b => decide (b < (mixWeights dims).length)) bs = true := by
    rw [mixWeights_length]; exact hbsMem
  have hBnd : TupleBound (countElems dims.length bs) dims := by
    have h := tupleBound_countsOf_dims ((1 <<< bs.length) - 1) hDims
    rwa [countsOf_allOnes_eq] at h
  have hSigAll : sigAll (mixWeights dims) bs = dotList (mixWeights dims) (countElems dims.length bs) := by
    have hDc := dotList_countsOf (mixWeights dims) bs ((1 <<< bs.length) - 1) hMemW
    rw [mixWeights_length, countsOf_allOnes_eq, sigOf_allOnes] at hDc
    exact hDc.symm
  have hbL : bGetSig dims btL (sigAll (mixWeights dims) bs) = bGet btL (countElems dims.length bs) := by
    unfold bGetSig; rw [hSigAll, decodeTuple_dotList_mixWeights dims _ hBnd]
  have hbR : bGetSig dims btR (sigAll (mixWeights dims) bs) = bGet btR (countElems dims.length bs) := by
    unfold bGetSig; rw [hSigAll, decodeTuple_dotList_mixWeights dims _ hBnd]
  apply bucketZH_root_refute htau hbsLen hbsMemW heq hZL hZR
  rw [hbL, hbR, mixWeights_length,
      bucketConvAux_eq_bConv zhMulLit
        (fun y => by rw [zhMulLit_eq]; exact zhMulOp_zero_left y)
        (fun x => by rw [zhMulLit_eq]; exact zhMulOp_zero_right x) dims _ btL btR 1 hBnd]
  exact href

theorem bucketKron_b_of_low {tau d ccap M ba sh : Nat} {tbl : Trie} {t : RepBinTree}
    {bt : BTable} {bs dims : List Nat} (leFn : Nat → Nat → Bool) (chkFn : Nat → Bool)
    (htau : 1 ≤ tau) (hdt : d ≤ tau)
    (ht : AllLabelsBelow d t) (hK : KronUpper d ccap tbl t)
    (hba : 0 < ba)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hchk : ∀ v, chkFn v = true → v < kBase ^ M ∧ ∀ c, c < M → kLimb v c < ba)
    (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (hbt0 : bGet bt (List.replicate dims.length 0) = 0)
    (hRot : checkRangeBin (fun x => (x == 0) ||
      leFn (trieGet d tbl x) (bGet bt (countsOf dims.length bs (rotL tau sh x)))) d 0 = true)
    (hLimb : checkTuples (fun cs => chkFn (bGet bt cs)) dims [] false = true) :
    BucketKron tau ccap M ba (bGetSig dims bt) (mixWeights dims) bs (shiftTree tau sh t) := by
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hF0 : bGetSig dims bt 0 = 0 := by
    unfold bGetSig; rw [decodeTuple_zero, hbt0]
  have hz : trieGet tau (trieOfFn tau (fun S => bGetSig dims bt (sigOf (mixWeights dims) bs S))) 0 = 0 := by
    rw [trieGet_trieOfFn tau _ 0 (Nat.two_pow_pos tau), sigOf_zero, hF0]
  have hK_tau := kronUpper_embed hdt ht hK
  have ht_tau := allLabelsBelow_mono hdt ht
  have hsum : d + (tau - d) = tau := Nat.add_sub_of_le hdt
  have hgetT : ∀ X, trieGet tau (embedTrie (tau - d) tbl) X = if X < 2 ^ d then trieGet d tbl X else 0 := by
    intro X; have h := trieGet_embedTrie (tau - d) d tbl hK.1 X; rwa [hsum] at h
  refine ⟨kronUpper_shiftTree_rotR htau ht_tau hK_tau (trieWF_trieOfFn tau _) hz (fun S c hS1 hSlt hc => ?_), fun S => ?_⟩
  · rw [trieGet_trieOfFn tau _ S hSlt, bGetSig_sigOf hMem hDims, hgetT (rotR tau sh S)]
    by_cases hxd : rotR tau sh S < 2 ^ d
    · simp only [hxd, ↓reduceIte]
      have hx1 : 1 ≤ rotR tau sh S := rotR_ne_zero tau hS1 hSlt
      have hxf : (rotR tau sh S == 0) = false :=
        Bool.eq_false_iff.mpr (fun e => by have := Nat.beq_eq.mp e; omega)
      have h1 := checkRangeBin_sound _ d 0 hRot (rotR tau sh S) hxd
      simp only [Nat.zero_add, hxf, Bool.false_or] at h1
      rw [rotL_rotR tau sh S hSlt] at h1
      exact hle _ _ h1 c hc
    · simp only [hxd, ↓reduceIte, trieGet_kLimb_zero]; exact Nat.zero_le _
  · by_cases hSlt : S < 2 ^ tau
    · rw [trieGet_trieOfFn tau _ S hSlt]
      by_cases hS0 : S = 0
      · subst hS0; rw [sigOf_zero, hF0]
        exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hba⟩
      · have hS1 : 1 ≤ S := by omega
        have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
        rw [bGetSig_sigOf hMem hDims]
        have hBnd := tupleBound_countsOf_dims S hDims
        have hnz : listAnyPos (countsOf dims.length bs S) = true := countsOf_any_pos dims.length bs S hMem hS1 hSL
        have hc := checkTuples_pos_sound _ dims _ hBnd hnz hLimb
        rcases hchk _ hc with ⟨hv, hvc⟩
        refine ⟨hv, fun c => ?_⟩
        by_cases hcm : c < M
        · exact hvc c hcm
        · rw [kLimb_zero_of_lt hv (by omega)]; exact hba
    · rw [trieGet_of_not_lt tau _ S (trieWF_trieOfFn tau _) hSlt]
      exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hba⟩

theorem bucketKron_b_comb {tau ccap M ba bb bout : Nat}
    {btL btR btOut : BTable} {bs dims : List Nat} {l r : RepBinTree}
    (leFn : Nat → Nat → Bool) (chkFn : Nat → Bool)
    (_htau : 1 ≤ tau) (hba : 0 < ba) (hbb : 0 < bb) (hbout : 0 < bout)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hchk : ∀ v, chkFn v = true → v < kBase ^ M ∧ ∀ c, c < M → kLimb v c < bout)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (hbtOut0 : bGet btOut (List.replicate dims.length 0) = 0)
    (hKL : BucketKron tau ccap M ba (bGetSig dims btL) (mixWeights dims) bs l)
    (hKR : BucketKron tau ccap M bb (bGetSig dims btR) (mixWeights dims) bs r)
    (hStep : checkTuples (fun cs =>
      leFn (((bGet btL cs) <<< 288) + ((bGet btR cs) <<< 288) + bConv mulFast btL btR cs 1) (bGet btOut cs) &&
      chkFn (bGet btOut cs)) dims [] false = true) :
    BucketKron tau ccap M bout (bGetSig dims btOut) (mixWeights dims) bs (.node l r) := by
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hMemW : ∀ b ∈ bs, b < (mixWeights dims).length := fun b hb => by
    rw [mixWeights_length]; exact hMem b hb
  have hF0 : bGetSig dims btOut 0 = 0 := by
    unfold bGetSig; rw [decodeTuple_zero, hbtOut0]
  have hz : trieGet tau (trieOfFn tau (fun S => bGetSig dims btOut (sigOf (mixWeights dims) bs S))) 0 = 0 := by
    rw [trieGet_trieOfFn tau _ 0 (Nat.two_pow_pos tau), sigOf_zero, hF0]
  refine ⟨kronComb_sound hba hbb hKL.1 hKR.1 hKL.2 hKR.2 hCap (trieWF_trieOfFn tau _) hz ?_, fun S => ?_⟩
  · intro S c hS1 hSlt hc
    have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
    rw [trieGet_trieOfFn tau _ S hSlt, bGetSig_sigOf hMem hDims]
    unfold kronStepFn
    rw [trieGet_trieOfFn tau _ S hSlt, trieGet_trieOfFn tau _ S hSlt,
        bGetSig_sigOf hMem hDims, bGetSig_sigOf hMem hDims]
    rw [sumSplits_eq_sumDisjointOp Nat.mul (fun _ => Nat.zero_mul _) (fun _ => Nat.mul_zero _) tau _ _
      (trieWF_trieOfFn tau _) (trieWF_trieOfFn tau _) S]
    have hCongr : sumDisjointOp Nat.mul
        (trieGet tau (trieOfFn tau (fun S => bGetSig dims btL (sigOf (mixWeights dims) bs S))))
        (trieGet tau (trieOfFn tau (fun S => bGetSig dims btR (sigOf (mixWeights dims) bs S)))) tau S =
        sumDisjointOp Nat.mul
          (fun x => bGetSig dims btL (0 + sigOf (mixWeights dims) bs x))
          (fun y => bGetSig dims btR (0 + sigOf (mixWeights dims) bs y)) bs.length S := by
      rw [hbsLen]
      apply sumDisjointOp_congr
      · intro x hx; rw [trieGet_trieOfFn tau _ x (hbsLen ▸ hx), Nat.zero_add]
      · intro y hy; rw [trieGet_trieOfFn tau _ y (hbsLen ▸ hy), Nat.zero_add]
    rw [hCongr, sumDisjointOp_bucket Nat.mul (bGetSig dims btL) (bGetSig dims btR) (mixWeights dims) bs S 0 0 hMemW hSL]
    rw [← bucketConvAux_op_congr (fun a b => show mulFast a b = Nat.mul a b from mulFast_eq a b)
      (bGetSig dims btL) (bGetSig dims btR) (mixWeights dims) _ 1 0 0]
    have hBnd := tupleBound_countsOf_dims S hDims
    have hnz : listAnyPos (countsOf dims.length bs S) = true := countsOf_any_pos dims.length bs S hMem hS1 hSL
    rw [mixWeights_length, bucketConvAux_eq_bConv mulFast
      (fun y => by rw [mulFast_eq]; exact Nat.zero_mul y)
      (fun x => by rw [mulFast_eq]; exact Nat.mul_zero x) dims _ btL btR 1 hBnd]
    have hchkS := checkTuples_pos_sound _ dims _ hBnd hnz hStep
    rw [Bool.and_eq_true] at hchkS
    exact hle _ _ hchkS.1 c hc
  · by_cases hSlt : S < 2 ^ tau
    · rw [trieGet_trieOfFn tau _ S hSlt]
      by_cases hS0 : S = 0
      · subst hS0; rw [sigOf_zero, hF0]
        exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hbout⟩
      · have hS1 : 1 ≤ S := by omega
        have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
        rw [bGetSig_sigOf hMem hDims]
        have hBnd := tupleBound_countsOf_dims S hDims
        have hnz : listAnyPos (countsOf dims.length bs S) = true := countsOf_any_pos dims.length bs S hMem hS1 hSL
        have hchkS := checkTuples_pos_sound _ dims _ hBnd hnz hStep
        rw [Bool.and_eq_true] at hchkS
        rcases hchk _ hchkS.2 with ⟨hv, hvc⟩
        refine ⟨hv, fun c => ?_⟩
        by_cases hcm : c < M
        · exact hvc c hcm
        · rw [kLimb_zero_of_lt hv (by omega)]; exact hbout
    · rw [trieGet_of_not_lt tau _ S (trieWF_trieOfFn tau _) hSlt]
      exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hbout⟩

theorem bucketKron_b_collapse_1D {tau ccap M ba bout : Nat}
    {bt : BTable} {W : Nat → Nat} {bs dims : List Nat} {tr : RepBinTree}
    (leFn : Nat → Nat → Bool) (chkFn : Nat → Bool)
    (hbout : 0 < bout)
    (hle : ∀ a b, leFn a b = true → ∀ c, c ≤ ccap → kLimb a c ≤ kLimb b c)
    (hchk : ∀ v, chkFn v = true → v < kBase ^ M ∧ ∀ c, c < M → kLimb v c < bout)
    (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (hW0 : W 0 = 0)
    (hKL : BucketKron tau ccap M ba (bGetSig dims bt) (mixWeights dims) bs tr)
    (hMap : checkTuples (fun cs => leFn (bGet bt cs) (W (sumList cs))) dims [] false = true)
    (hLimb : allUpTo (tau + 1) (fun w => (w == 0) || chkFn (W w)) = true) :
    WeightKron tau ccap M bout W tr := by
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hz : trieGet tau (trieOfFn tau (fun S => W (sigOf [1] (List.replicate tau 0) S))) 0 = 0 := by
    rw [trieGet_trieOfFn tau _ 0 (Nat.two_pow_pos tau), sigOf_zero, hW0]
  refine ⟨⟨trieWF_trieOfFn tau _, hz, fun S c hS1 hSlt hc => ?_⟩, fun S => ?_⟩
  · have hSL : S < 2 ^ bs.length := hbsLen ▸ hSlt
    have hKbase := hKL.1.2.2 S c hS1 hSlt hc
    rw [trieGet_trieOfFn tau _ S hSlt, bGetSig_sigOf hMem hDims] at hKbase
    rw [trieGet_trieOfFn tau _ S hSlt, sigOf_weight]
    have hBnd := tupleBound_countsOf_dims S hDims
    have hnz : listAnyPos (countsOf dims.length bs S) = true := countsOf_any_pos dims.length bs S hMem hS1 hSL
    have hchkS := checkTuples_pos_sound _ dims _ hBnd hnz hMap
    exact Nat.le_trans hKbase (by
      rw [← hbsLen, ← sumList_countsOf dims.length bs S hMem]
      exact hle _ _ hchkS c hc)
  · by_cases hSlt : S < 2 ^ tau
    · rw [trieGet_trieOfFn tau _ S hSlt, sigOf_weight]
      by_cases hS0 : S = 0
      · subst hS0; simp only [bitPopK_zero, hW0]
        exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hbout⟩
      · have hpop0 : (bitPopK tau S == 0) = false := by
          apply Bool.eq_false_iff.mpr; intro e
          exact hS0 ((bitPopK_eq_zero_iff_zero hSlt).mp (Nat.beq_eq.mp e))
        have hpopLe : bitPopK tau S < tau + 1 := Nat.lt_succ_of_le (bitPopK_le tau S)
        have hc := allUpTo_sound _ (tau + 1) hLimb (bitPopK tau S) hpopLe
        simp only [hpop0, Bool.false_or] at hc
        rcases hchk _ hc with ⟨hv, hvc⟩
        refine ⟨hv, fun c => ?_⟩
        by_cases hcm : c < M
        · exact hvc c hcm
        · rw [kLimb_zero_of_lt hv (by omega)]; exact hbout
    · rw [trieGet_of_not_lt tau _ S (trieWF_trieOfFn tau _) hSlt]
      exact ⟨pow_pos_of_pos kBase_pos M, fun _ => by rw [trieGet_kLimb_zero]; exact hbout⟩

theorem bucketKron_b_root_refute {tau K tOpen ccap M ba bb : Nat}
    {l r : RepBinTree} {btL btR : BTable} {bs dims : List Nat}
    (_htau : 1 ≤ tau) (hba : 0 < ba) (hbb : 0 < bb)
    (hCap : (2 ^ tau) * (M * (ba * bb)) + (ba + bb) < kBase)
    (hc : tOpen ≤ ccap)
    (hbsLen : bs.length = tau)
    (hbsMem : checkList (fun b => decide (b < dims.length)) bs = true)
    (hDims : checkDims dims (mixWeights dims) bs = true)
    (heq : canonicalRepHeap tau K = .node l r)
    (hKL : BucketKron tau ccap M ba (bGetSig dims btL) (mixWeights dims) bs l)
    (hKR : BucketKron tau ccap M bb (bGetSig dims btR) (mixWeights dims) bs r)
    (href : packedPrefixSum (((bGet btL (countElems dims.length bs)) <<< 288) +
      ((bGet btR (countElems dims.length bs)) <<< 288) +
      bConv mulFast btL btR (countElems dims.length bs) 1) tOpen * 2 ^ 25 <
      2 ^ (tau * K + wGrind tau K)) :
    ¬ interleavedAdmissible tau K tOpen := by
  have hSlt : (1 <<< tau) - 1 < 2 ^ tau := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos tau) (by decide)
  have hMem : ∀ b ∈ bs, b < dims.length := fun b hb => of_decide_eq_true (checkList_sound _ bs hbsMem b hb)
  have hMemW : ∀ b ∈ bs, b < (mixWeights dims).length := fun b hb => by
    rw [mixWeights_length]; exact hMem b hb
  have hSbt : (1 <<< bs.length) - 1 < 2 ^ bs.length := hbsLen ▸ hSlt
  have hPowEq : (1 <<< tau) - 1 = (1 <<< bs.length) - 1 := by rw [hbsLen]
  have hBnd : TupleBound (countElems dims.length bs) dims := by
    have h := tupleBound_countsOf_dims ((1 <<< bs.length) - 1) hDims
    rwa [countsOf_allOnes_eq] at h
  have hSigAll : sigAll (mixWeights dims) bs = dotList (mixWeights dims) (countElems dims.length bs) := by
    have hDc := dotList_countsOf (mixWeights dims) bs ((1 <<< bs.length) - 1) hMemW
    rw [mixWeights_length, countsOf_allOnes_eq, sigOf_allOnes] at hDc
    exact hDc.symm
  have hbL : bGetSig dims btL (sigAll (mixWeights dims) bs) = bGet btL (countElems dims.length bs) := by
    unfold bGetSig; rw [hSigAll, decodeTuple_dotList_mixWeights dims _ hBnd]
  have hbR : bGetSig dims btR (sigAll (mixWeights dims) bs) = bGet btR (countElems dims.length bs) := by
    unfold bGetSig; rw [hSigAll, decodeTuple_dotList_mixWeights dims _ hBnd]
  have hStepEq : kronStepFn tau
      (trieOfFn tau (fun S => bGetSig dims btL (sigOf (mixWeights dims) bs S)))
      (trieOfFn tau (fun S => bGetSig dims btR (sigOf (mixWeights dims) bs S))) ((1 <<< tau) - 1) =
      ((bGet btL (countElems dims.length bs)) <<< 288) +
      ((bGet btR (countElems dims.length bs)) <<< 288) +
      bConv mulFast btL btR (countElems dims.length bs) 1 := by
    unfold kronStepFn
    rw [trieGet_trieOfFn tau _ _ hSlt, trieGet_trieOfFn tau _ _ hSlt, hPowEq, sigOf_allOnes, hbL, hbR]
    rw [sumSplits_eq_sumDisjointOp Nat.mul (fun _ => Nat.zero_mul _) (fun _ => Nat.mul_zero _) tau _ _
      (trieWF_trieOfFn tau _) (trieWF_trieOfFn tau _) ((1 <<< bs.length) - 1)]
    have hCongr : sumDisjointOp Nat.mul
        (trieGet tau (trieOfFn tau (fun S => bGetSig dims btL (sigOf (mixWeights dims) bs S))))
        (trieGet tau (trieOfFn tau (fun S => bGetSig dims btR (sigOf (mixWeights dims) bs S))))
        tau ((1 <<< bs.length) - 1) =
        sumDisjointOp Nat.mul
          (fun x => bGetSig dims btL (0 + sigOf (mixWeights dims) bs x))
          (fun y => bGetSig dims btR (0 + sigOf (mixWeights dims) bs y))
          bs.length ((1 <<< bs.length) - 1) := by
      rw [hbsLen]
      apply sumDisjointOp_congr
      · intro x hx; rw [trieGet_trieOfFn tau _ x (hbsLen ▸ hx), Nat.zero_add]
      · intro y hy; rw [trieGet_trieOfFn tau _ y (hbsLen ▸ hy), Nat.zero_add]
    rw [hCongr, sumDisjointOp_bucket Nat.mul (bGetSig dims btL) (bGetSig dims btR)
      (mixWeights dims) bs _ 0 0 hMemW hSbt]
    rw [← bucketConvAux_op_congr (fun a b => show mulFast a b = Nat.mul a b from mulFast_eq a b)
      (bGetSig dims btL) (bGetSig dims btR) (mixWeights dims) _ 1 0 0]
    rw [countsOf_allOnes_eq, mixWeights_length,
        bucketConvAux_eq_bConv mulFast
          (fun y => by rw [mulFast_eq]; exact Nat.zero_mul y)
          (fun x => by rw [mulFast_eq]; exact Nat.mul_zero x) dims _ btL btR 1 hBnd]
  apply kronUpper_root_refute hba hbb heq hKL.1 hKR.1 hKL.2 hKR.2 hCap hc
  rw [hStepEq]
  exact href

end InkPoolProofs.SteinerSymHelpers


