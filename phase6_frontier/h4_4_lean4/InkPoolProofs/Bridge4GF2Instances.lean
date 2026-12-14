/-
  InkPool / Aliquot Phase 6 — Track H4.4 Implementation Bridge 4 (Concrete `GF(2^m)` Field Instances)
  Module: InkPoolProofs.Bridge4GF2Instances

  Closes the concrete quotient-field instance gap between `Bridge4FrobOrder` and
  `Bridge4GabidulinDecoder` in pure Lean 4.36.0 core (`0` Mathlib, `0` `sorry`, `0` custom axioms,
  `0` `native_decide`):

  1. Constructs canonical polynomials `F2Poly = { p : List Bool // trim p = p }` over `𝔽₂[X]`
     with exact addition, schoolbook multiplication, Euclidean division (`pDivMod`/`pMod`),
     and constructive Bézout extended GCD (`pEgcd`).
  2. Constructs the concrete quotient ring/field `GF2Mod f` and proves
     `instIsCharTwoFieldGF2Mod : IsIrreducible f → IsCharTwoField (GF2Mod f)` constructively!
  3. Proves the finite-field Frobenius identity `∀ x : GF2Mod p, frobPow (deg p) x = x` for
     every irreducible `p`, and proves **Rabin's Prime-Degree Irreducibility Theorem** via
     `Bridge4GabidulinDecoder.linPoly_zero_of_indep_roots`!
  4. Links `Bridge4FrobOrder.sqMod0x9` & `Bridge4FrobOrder.sqMod173` directly to `GF2Mod` squaring,
     proving irreducibility AND constructing concrete `[IsCharTwoField]` instances for ALL THREE
     production fields executed in `gabidulin_bitsliced_ct.rs`:
     - `GF2_31  = 𝔽₂[X] / (X^{31}  + X^3 + 1)` (`0x9`,  `[30,  9], t = 10`)
     - `GF2_151 = 𝔽₂[X] / (X^{151} + X^3 + 1)` (`0x9`,  `[150, 2], t = 74`, `Aliquot-Rank-v5-Bal` & `H2.4`)
     - `GF2_173 = 𝔽₂[X] / (X^{173} + X^8 + X^5 + X^2 + 1)` (`0x125`, `[168, 2], t = 83`, `CompactPK` & `StdE2`)
     plus `GF2_5 = 𝔽₂[X] / (X^5 + X^2 + 1)` for a live computable nonzero-error decoder stress test!
  5. Proves `F2LinIndep` of the canonical basis `g_i = X^i` (`gabidulin_bitsliced_ct.rs:547-553`)
     and instantiates `gabidulin_kl_decoder_mrd_bridge_zero_dfr`, `klTruncRun_win_eq_klRun_win`,
     and `aliquot_v6_cat1_k1_in_150_2_subcode_bridge` directly on `GF2_151`, `GF2_173`, and `GF2_31`!
-/

import InkPoolProofs.NybergAndTensor
import InkPoolProofs.AliquotZeroDFR
import InkPoolProofs.Bridge4FrobOrder
import InkPoolProofs.Bridge4GabidulinDecoder

namespace InkPoolProofs.Bridge4GF2Instances

open InkPoolProofs.NybergAndTensor
open InkPoolProofs.AliquotZeroDFR
open InkPoolProofs.Bridge4FrobOrder
open InkPoolProofs.Bridge4GabidulinDecoder

/-! ## Part 1: Canonical `𝔽₂[X]` Polynomial Ring (`F2Poly`) -/

/-- Coefficient `k` of a raw little-endian binary polynomial `List Bool`. -/
def coeff (p : List Bool) (k : Nat) : Bool :=
  p.getD k false

/-- Strip trailing `false` bits so every polynomial has a unique canonical representation. -/
def trim : List Bool → List Bool
  | [] => []
  | b :: bs =>
      match trim bs with
      | [] => if b then [true] else []
      | rest => b :: rest

theorem coeff_nil (k : Nat) : coeff [] k = false := rfl

theorem coeff_cons_zero (b : Bool) (bs : List Bool) : coeff (b :: bs) 0 = b := rfl

theorem coeff_cons_succ (b : Bool) (bs : List Bool) (k : Nat) :
    coeff (b :: bs) (k + 1) = coeff bs k := rfl

theorem coeff_eq_false_of_ge : ∀ (p : List Bool) {k : Nat}, p.length ≤ k → coeff p k = false
  | [], _, _ => rfl
  | _ :: bs, 0, h => by simp at h
  | _ :: bs, k + 1, h => coeff_eq_false_of_ge bs (by simp at h; omega)

private theorem length_pos_of_ne_nil {α : Type u} : ∀ {l : List α}, l ≠ [] → 0 < l.length
  | [], h => absurd rfl h
  | _ :: _, _ => Nat.zero_lt_succ _

theorem coeff_trim : ∀ (p : List Bool) (k : Nat), coeff (trim p) k = coeff p k
  | [], _ => rfl
  | b :: bs, k => by
      have ih := coeff_trim bs
      unfold trim
      cases htr : trim bs with
      | nil =>
          cases k with
          | zero => cases b <;> rfl
          | succ k' =>
              have hbs : coeff bs k' = false := by
                rw [← ih k', htr]; rfl
              rw [coeff_cons_succ, hbs]
              cases b <;> rfl
      | cons r rs =>
          cases k with
          | zero => rfl
          | succ k' =>
              rw [coeff_cons_succ, coeff_cons_succ, ← ih k', htr]

theorem trim_length_le : ∀ (p : List Bool), (trim p).length ≤ p.length
  | [] => Nat.le_refl 0
  | b :: bs => by
      have ih := trim_length_le bs
      unfold trim
      cases htr : trim bs with
      | nil => cases b <;> simp
      | cons r rs =>
          rw [htr] at ih
          simp only [List.length_cons] at ih ⊢
          omega

theorem trim_cons (b : Bool) (bs : List Bool) :
    trim (b :: bs) = match trim bs with | [] => if b then [true] else [] | rest => b :: rest := rfl

theorem trim_idemp : ∀ (p : List Bool), trim (trim p) = trim p
  | [] => rfl
  | b :: bs => by
      have ih := trim_idemp bs
      rw [trim_cons]
      cases htr : trim bs with
      | nil => cases b <;> rfl
      | cons r rs =>
          rw [htr] at ih
          rw [trim_cons, ih]

theorem trim_eq_nil_of_coeff_false : ∀ (p : List Bool), (∀ k, coeff p k = false) → trim p = []
  | [], _ => rfl
  | b :: bs, h => by
      have hb : b = false := h 0
      have hbs : trim bs = [] := trim_eq_nil_of_coeff_false bs (fun k => h (k + 1))
      subst hb
      rw [trim_cons, hbs]
      rfl

theorem trim_eq_iff : ∀ (p q : List Bool), trim p = trim q ↔ ∀ k, coeff p k = coeff q k := by
  intro p q
  constructor
  · intro heq k
    rw [← coeff_trim p k, ← coeff_trim q k, heq]
  · intro h
    have htr : ∀ (a b : List Bool), trim a = a → trim b = b → (∀ k, coeff a k = coeff b k) → a = b := by
      intro a
      induction a with
      | nil =>
          intro b _ htb hab
          have hb0 : ∀ k, coeff b k = false := fun k => (hab k).symm
          rw [← htb, trim_eq_nil_of_coeff_false b hb0]
      | cons x xs ih =>
          intro b hta htb hab
          cases b with
          | nil =>
              have ha0 : ∀ k, coeff (x :: xs) k = false := fun k => hab k
              rw [← hta, trim_eq_nil_of_coeff_false (x :: xs) ha0]
          | cons y ys =>
              have hxy : x = y := hab 0
              subst hxy
              have htxs : trim xs = xs := by
                rw [trim_cons] at hta
                cases h1 : trim xs with
                | nil =>
                    rw [h1] at hta
                    cases x
                    · simp at hta
                    · simp at hta; exact hta.symm
                | cons r rs =>
                    rw [h1] at hta
                    have htail : r :: rs = xs := (List.cons.inj hta).2
                    rw [← htail]
              have htys : trim ys = ys := by
                rw [trim_cons] at htb
                cases h1 : trim ys with
                | nil =>
                    rw [h1] at htb
                    cases x
                    · simp at htb
                    · simp at htb; exact htb.symm
                | cons r rs =>
                    rw [h1] at htb
                    have htail : r :: rs = ys := (List.cons.inj htb).2
                    rw [← htail]
              congr 1
              exact ih ys htxs htys (fun k => hab (k + 1))
    exact htr (trim p) (trim q) (trim_idemp p) (trim_idemp q) (fun k => by rw [coeff_trim, coeff_trim, h k])

theorem trim_top_true : ∀ (p : List Bool), trim p = p → p ≠ [] → coeff p (p.length - 1) = true
  | [], _, hne => absurd rfl hne
  | b :: bs, htr, _ => by
      rw [trim_cons] at htr
      cases h1 : trim bs with
      | nil =>
          rw [h1] at htr
          cases b
          · simp at htr
          · simp at htr
            subst htr
            rfl
      | cons r rs =>
          rw [h1] at htr
          have htail : r :: rs = bs := (List.cons.inj htr).2
          have hbs_ne : bs ≠ [] := by rw [← htail]; exact List.cons_ne_nil r rs
          have hbs_tr : trim bs = bs := by rw [h1, htail]
          have ih := trim_top_true bs hbs_tr hbs_ne
          have hpos : 0 < bs.length := length_pos_of_ne_nil hbs_ne
          have heq : (b :: bs).length - 1 = (bs.length - 1) + 1 := by simp; omega
          rw [heq, coeff_cons_succ]
          exact ih

theorem trim_length_le_of_coeff_false {p : List Bool} (htr : trim p = p) (d : Nat)
    (h : ∀ k, d ≤ k → coeff p k = false) : p.length ≤ d := by
  by_cases hne : p = []
  · subst hne; simp
  · have htop := trim_top_true p htr hne
    have hpos : 0 < p.length := length_pos_of_ne_nil hne
    by_cases hle : p.length ≤ d
    · exact hle
    · exfalso
      have hge : d ≤ p.length - 1 := by omega
      have hf := h (p.length - 1) hge
      rw [htop] at hf
      exact Bool.noConfusion hf

/-- Canonical trimmed binary polynomial `p ∈ 𝔽₂[X]`. -/
structure F2Poly where
  val : List Bool
  isTrim : trim val = val
  deriving DecidableEq

theorem F2Poly.ext {a b : F2Poly} (h : ∀ k, coeff a.val k = coeff b.val k) : a = b := by
  cases a with | mk va ha =>
  cases b with | mk vb hb =>
  congr 1
  rw [← ha, ← hb]
  exact (trim_eq_iff va vb).mpr h

def ofRaw (p : List Bool) : F2Poly := ⟨trim p, trim_idemp p⟩

theorem coeff_ofRaw (p : List Bool) (k : Nat) : coeff (ofRaw p).val k = coeff p k :=
  coeff_trim p k

def pZero : F2Poly := ⟨[], rfl⟩
def pOne : F2Poly := ⟨[true], rfl⟩
def pX : F2Poly := ⟨[false, true], rfl⟩

theorem pOne_ne_pZero : pOne ≠ pZero := by
  intro h
  have := congrArg (fun p => coeff p.val 0) h
  exact Bool.noConfusion this

def pPowX (k : Nat) : F2Poly := ofRaw (List.replicate k false ++ [true])

theorem coeff_append (a b : List Bool) (k : Nat) :
    coeff (a ++ b) k = if k < a.length then coeff a k else coeff b (k - a.length) := by
  induction a generalizing k with
  | nil => simp [coeff]
  | cons x xs ih =>
      cases k with
      | zero => simp [coeff]
      | succ k' =>
          simp only [List.cons_append, List.length_cons, coeff_cons_succ, ih k']
          by_cases h : k' < xs.length
          · have h' : k' + 1 < xs.length + 1 := by omega
            simp [h, h']
          · have h' : ¬ k' + 1 < xs.length + 1 := by omega
            have hsub : k' + 1 - (xs.length + 1) = k' - xs.length := by omega
            simp [h, h', hsub]

theorem coeff_replicate_false (n k : Nat) : coeff (List.replicate n false) k = false := by
  induction n generalizing k with
  | zero => rfl
  | succ m ih =>
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

theorem coeff_pPowX (n k : Nat) : coeff (pPowX n).val k = decide (k = n) := by
  unfold pPowX
  rw [coeff_ofRaw, coeff_append, List.length_replicate]
  by_cases hlt : k < n
  · have hne : k ≠ n := by omega
    simp [hlt, hne, coeff_replicate_false]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : k = n
    · subst heq; simp [coeff]
    · have hpos : 1 ≤ k - n := by omega
      have hge : ([true] : List Bool).length ≤ k - n := by simp; omega
      simp [heq, coeff_eq_false_of_ge [true] hge]

theorem pPowX_length (n : Nat) : (pPowX n).val.length = n + 1 := by
  have hle : (pPowX n).val.length ≤ n + 1 :=
    trim_length_le_of_coeff_false (pPowX n).isTrim (n + 1) (fun k hk => by
      rw [coeff_pPowX]; simp [show k ≠ n by omega])
  have hge : n + 1 ≤ (pPowX n).val.length := by
    by_cases h : n + 1 ≤ (pPowX n).val.length
    · exact h
    · exfalso
      have hf := coeff_eq_false_of_ge (pPowX n).val (k := n) (by omega)
      rw [coeff_pPowX] at hf
      simp at hf
  omega

theorem xorB_eq_xor (a b : Bool) : xorB a b = xor a b := by
  cases a <;> cases b <;> rfl

theorem coeff_xorList : ∀ (a b : List Bool) (k : Nat),
    coeff (xorList a b) k = xor (coeff a k) (coeff b k)
  | [], ys, k => by simp [xorList, coeff_nil]
  | x :: xs, [], k => by simp [xorList, coeff_nil]
  | x :: xs, y :: ys, 0 => by simp [xorList, coeff_cons_zero, xorB_eq_xor]
  | x :: xs, y :: ys, k + 1 => by
      simp only [xorList, coeff_cons_succ]
      exact coeff_xorList xs ys k

def pAdd (a b : F2Poly) : F2Poly := ofRaw (xorList a.val b.val)

theorem coeff_pAdd (a b : F2Poly) (k : Nat) :
    coeff (pAdd a b).val k = xor (coeff a.val k) (coeff b.val k) := by
  unfold pAdd; rw [coeff_ofRaw, coeff_xorList]

theorem pAdd_assoc (a b c : F2Poly) : pAdd (pAdd a b) c = pAdd a (pAdd b c) := by
  apply F2Poly.ext; intro k
  rw [coeff_pAdd, coeff_pAdd, coeff_pAdd, coeff_pAdd]
  cases coeff a.val k <;> cases coeff b.val k <;> cases coeff c.val k <;> rfl

theorem pAdd_comm (a b : F2Poly) : pAdd a b = pAdd b a := by
  apply F2Poly.ext; intro k
  rw [coeff_pAdd, coeff_pAdd]
  cases coeff a.val k <;> cases coeff b.val k <;> rfl

theorem zero_pAdd (a : F2Poly) : pAdd pZero a = a := by
  apply F2Poly.ext; intro k; rw [coeff_pAdd]; simp [pZero, coeff_nil]

theorem pAdd_zero (a : F2Poly) : pAdd a pZero = a := by
  rw [pAdd_comm, zero_pAdd]

theorem pAdd_self (a : F2Poly) : pAdd a a = pZero := by
  apply F2Poly.ext; intro k
  rw [coeff_pAdd]; cases coeff a.val k <;> rfl

/-- Raw schoolbook multiplication over `𝔽₂[X]`. -/
def rawMul : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: bs, q => xorList (if b then q else []) (false :: rawMul bs q)

def pMul (a b : F2Poly) : F2Poly := ofRaw (rawMul a.val b.val)

private theorem xorRange_succ_shift (n : Nat) (f : Nat → Bool) :
    xorRange (n + 1) f = xor (f 0) (xorRange n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp [xorRange]
  | succ m ih =>
      have hL : xorRange (m + 1 + 1) f = xor (xorRange (m + 1) f) (f (m + 1)) := rfl
      have hR : xorRange (m + 1) (fun i => f (i + 1)) = xor (xorRange m (fun i => f (i + 1))) (f (m + 1)) := rfl
      rw [hL, hR, ih]
      cases f 0 <;> cases xorRange m (fun i => f (i + 1)) <;> cases f (m + 1) <;> rfl

private theorem xorRange_rev : ∀ (n : Nat) (f : Nat → Bool),
    xorRange n (fun i => f (n - 1 - i)) = xorRange n f
  | 0, _ => rfl
  | m + 1, f => by
      rw [xorRange_succ_shift]
      have h0 : m + 1 - 1 - 0 = m := by omega
      rw [h0]
      have hsub : (fun i => f (m + 1 - 1 - (i + 1))) = (fun i => f (m - 1 - i)) := by
        funext i; congr 1; omega
      rw [hsub, xorRange_rev m f, xorRange]
      cases f m <;> cases xorRange m f <;> rfl

private theorem xorRange_congr' (n : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [xorRange, h m (Nat.lt_succ_self m), ih (fun i hi => h i (by omega))]

private theorem xorRange_zero' (n : Nat) (f : Nat → Bool) (h : ∀ i, i < n → f i = false) :
    xorRange n f = false := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [xorRange, h m (Nat.lt_succ_self m), ih (fun i hi => h i (by omega))]; rfl

private theorem xorRange_xor' (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun i => xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [xorRange, ih]
      cases xorRange m f <;> cases xorRange m g <;> cases f m <;> cases g m <;> rfl

theorem coeff_rawMul : ∀ (a b : List Bool) (k : Nat),
    coeff (rawMul a b) k = xorRange (k + 1) (fun i => coeff a i && coeff b (k - i))
  | [], b, k => by
      simp only [rawMul, coeff_nil]
      symm; exact xorRange_zero' (k + 1) _ (fun _ _ => rfl)
  | x :: xs, b, 0 => by
      simp only [rawMul, coeff_xorList, coeff_cons_zero, xorRange, Nat.sub_zero]
      cases x <;> simp [coeff_nil] <;> cases coeff b 0 <;> rfl
  | x :: xs, b, k + 1 => by
      simp only [rawMul, coeff_xorList, coeff_cons_succ, coeff_rawMul xs b k]
      rw [xorRange_succ_shift (k + 1)]
      have h0 : (if x = true then coeff b (k + 1) else false) = (x && coeff b (k + 1)) := by
        cases x <;> rfl
      have hhead : coeff (if x = true then b else []) (k + 1) = (x && coeff b (k + 1)) := by
        cases x <;> simp [coeff_nil]
      rw [hhead]
      congr 1
      apply xorRange_congr'
      intro i _
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [coeff_cons_succ, hsub]

theorem coeff_pMul (a b : F2Poly) (k : Nat) :
    coeff (pMul a b).val k = xorRange (k + 1) (fun i => coeff a.val i && coeff b.val (k - i)) := by
  unfold pMul; rw [coeff_ofRaw, coeff_rawMul]

theorem pMul_comm (a b : F2Poly) : pMul a b = pMul b a := by
  apply F2Poly.ext; intro k
  rw [coeff_pMul, coeff_pMul, ← xorRange_rev (k + 1)]
  apply xorRange_congr'; intro i hi
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, Bool.and_comm]

theorem zero_pMul (a : F2Poly) : pMul pZero a = pZero := by
  apply F2Poly.ext; intro k; rw [coeff_pMul]; exact xorRange_zero' (k + 1) _ (fun _ _ => rfl)

theorem pMul_zero (a : F2Poly) : pMul a pZero = pZero := by
  rw [pMul_comm, zero_pMul]

theorem one_pMul (a : F2Poly) : pMul pOne a = a := by
  apply F2Poly.ext; intro k
  rw [coeff_pMul, xorRange_succ_shift]
  have htail : xorRange k (fun i => coeff pOne.val (i + 1) && coeff a.val (k - (i + 1))) = false :=
    xorRange_zero' k _ (fun i _ => by simp [pOne, coeff])
  rw [htail, Bool.xor_false]
  simp [pOne, coeff]

theorem pMul_one (a : F2Poly) : pMul a pOne = a := by
  rw [pMul_comm, one_pMul]

theorem pMul_left_distrib (a b c : F2Poly) : pMul a (pAdd b c) = pAdd (pMul a b) (pMul a c) := by
  apply F2Poly.ext; intro k
  rw [coeff_pMul, coeff_pAdd, coeff_pMul, coeff_pMul, ← xorRange_xor']
  apply xorRange_congr'; intro i _
  rw [coeff_pAdd]
  cases coeff a.val i <;> cases coeff b.val (k - i) <;> cases coeff c.val (k - i) <;> rfl

theorem pMul_right_distrib (a b c : F2Poly) : pMul (pAdd a b) c = pAdd (pMul a c) (pMul b c) := by
  rw [pMul_comm, pMul_left_distrib, pMul_comm c a, pMul_comm c b]

private theorem pMul_cons_raw (x : Bool) (xs : List Bool) (b : F2Poly) :
    pMul (ofRaw (x :: xs)) b = pAdd (if x then b else pZero) (ofRaw (false :: (pMul (ofRaw xs) b).val)) := by
  apply F2Poly.ext; intro k
  rw [coeff_pMul, coeff_pAdd, coeff_ofRaw]
  cases k with
  | zero =>
      simp only [xorRange, coeff_ofRaw, coeff_cons_zero, coeff_cons_zero, Nat.sub_zero]
      cases x <;> simp [pZero, coeff_nil]
  | succ k' =>
      rw [xorRange_succ_shift, coeff_cons_succ, coeff_pMul]
      have h0 : coeff (if x = true then b else pZero).val (k' + 1) = (x && coeff b.val (k' + 1)) := by
        cases x <;> simp [pZero, coeff_nil]
      rw [h0, coeff_ofRaw, coeff_cons_zero]
      congr 1
      apply xorRange_congr'; intro i _
      have hsub : k' + 1 - (i + 1) = k' - i := by omega
      rw [coeff_ofRaw, coeff_cons_succ, coeff_ofRaw, hsub]

private theorem pMul_shift1 (a b : F2Poly) :
    pMul (ofRaw (false :: a.val)) b = ofRaw (false :: (pMul a b).val) := by
  have h := pMul_cons_raw false a.val b
  have ha : ofRaw a.val = a := by cases a with | mk va ha => unfold ofRaw; congr 1
  rw [ha] at h
  simpa [zero_pAdd] using h

theorem pMul_assoc (a b c : F2Poly) : pMul (pMul a b) c = pMul a (pMul b c) := by
  have hraw : ∀ (xs : List Bool), pMul (pMul (ofRaw xs) b) c = pMul (ofRaw xs) (pMul b c) := by
    intro xs
    induction xs with
    | nil =>
        have hz : ofRaw [] = pZero := rfl
        rw [hz, zero_pMul, zero_pMul, zero_pMul]
    | cons x xs ih =>
        rw [pMul_cons_raw x xs b, pMul_cons_raw x xs (pMul b c),
            pMul_right_distrib, pMul_shift1, ih]
        cases x <;> simp [zero_pMul]
  have ha : ofRaw a.val = a := by cases a with | mk va ha => unfold ofRaw; congr 1
  rw [← ha]
  exact hraw a.val

private theorem pAdd_shift1 (a b : F2Poly) :
    pAdd (ofRaw (false :: a.val)) (ofRaw (false :: b.val)) = ofRaw (false :: (pAdd a b).val) := by
  apply F2Poly.ext; intro k
  cases k with
  | zero => simp [coeff_pAdd, coeff_ofRaw, coeff_cons_zero]
  | succ k' => simp [coeff_pAdd, coeff_ofRaw, coeff_cons_succ]

theorem pMul_self_eq_spread (xs : List Bool) :
    pMul (ofRaw xs) (ofRaw xs) = ofRaw (spreadList xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hsq : pMul (ofRaw (x :: xs)) (ofRaw (x :: xs)) =
          pAdd (if x then pOne else pZero)
            (ofRaw (false :: false :: (pMul (ofRaw xs) (ofRaw xs)).val)) := by
        let c : F2Poly := if x then pOne else pZero
        have hdecomp : ofRaw (x :: xs) = pAdd c (ofRaw (false :: (ofRaw xs).val)) := by
          apply F2Poly.ext; intro k
          rw [coeff_ofRaw, coeff_pAdd, coeff_ofRaw]
          cases k with
          | zero => cases x <;> simp [c, pOne, pZero, coeff]
          | succ k' =>
              have hc0 : coeff c.val (k' + 1) = false := by cases x <;> simp [c, pOne, pZero, coeff]
              rw [hc0, Bool.false_xor, coeff_cons_succ, coeff_cons_succ, coeff_ofRaw]
        have hcc : pMul c c = c := by cases x <;> simp [c, one_pMul, zero_pMul]
        rw [hdecomp, pMul_left_distrib, pMul_right_distrib, pMul_right_distrib, hcc,
            pMul_comm (ofRaw (false :: (ofRaw xs).val)) c,
            pAdd_assoc c, ← pAdd_assoc (pMul c (ofRaw (false :: (ofRaw xs).val))),
            pAdd_self, zero_pAdd, pMul_shift1, pMul_comm (ofRaw xs), pMul_shift1]
        congr 1
        apply F2Poly.ext; intro k
        cases k with
        | zero => simp only [coeff_ofRaw, coeff_cons_zero]
        | succ k' => simp only [coeff_ofRaw, coeff_cons_succ]
      rw [hsq, ih]
      cases xs with
      | nil =>
          have hz2 : ofRaw (false :: false :: (ofRaw (spreadList [])).val) = pZero := rfl
          rw [hz2, pAdd_zero]
          cases x <;> rfl
      | cons y ys =>
          apply F2Poly.ext; intro k
          rw [coeff_pAdd, coeff_ofRaw, coeff_ofRaw]
          cases k with
          | zero => cases x <;> simp [spreadList, pOne, pZero, coeff]
          | succ k' =>
              cases k' with
              | zero => cases x <;> simp [spreadList, pOne, pZero, coeff]
              | succ k'' =>
                  have hc0 : coeff (if x = true then pOne else pZero).val (k'' + 2) = false := by
                    cases x <;> simp [pOne, pZero, coeff]
                  rw [hc0, Bool.false_xor, coeff_cons_succ, coeff_cons_succ, coeff_ofRaw]
                  simp [spreadList, coeff_cons_succ]

theorem pMul_length {a b : F2Poly} (ha : a ≠ pZero) (hb : b ≠ pZero) :
    (pMul a b).val.length = a.val.length + b.val.length - 1 := by
  have ha_ne : a.val ≠ [] := fun h => ha (by cases a; subst h; rfl)
  have hb_ne : b.val ≠ [] := fun h => hb (by cases b; subst h; rfl)
  have ha_pos : 0 < a.val.length := length_pos_of_ne_nil ha_ne
  have hb_pos : 0 < b.val.length := length_pos_of_ne_nil hb_ne
  let da := a.val.length - 1
  let db := b.val.length - 1
  have htop_a : coeff a.val da = true := trim_top_true a.val a.isTrim ha_ne
  have htop_b : coeff b.val db = true := trim_top_true b.val b.isTrim hb_ne
  have hcoeff_top : coeff (pMul a b).val (da + db) = true := by
    rw [coeff_pMul]
    have hsingle : ∀ (n target : Nat) (f : Nat → Bool), target < n →
        (∀ i, i < n → i ≠ target → f i = false) → xorRange n f = f target := by
      intro n target f ht hzero
      induction n with
      | zero => omega
      | succ m ih =>
          simp only [xorRange]
          by_cases hm : target = m
          · subst hm
            rw [xorRange_zero' target f (fun i hi => hzero i (by omega) (by omega)), Bool.false_xor]
          · rw [hzero m (Nat.lt_succ_self m) (Ne.symm hm), Bool.xor_false]
            exact ih (by omega) (fun i hi hne => hzero i (by omega) hne)
    rw [hsingle (da + db + 1) da _ (by omega)]
    · have hsub : da + db - da = db := by omega
      rw [hsub, htop_a, htop_b]; rfl
    · intro i hi hne
      by_cases hgt : da < i
      · rw [coeff_eq_false_of_ge a.val (by omega), Bool.false_and]
      · have hlt : i < da := by omega
        rw [coeff_eq_false_of_ge b.val (by omega), Bool.and_false]
  have hcoeff_hi : ∀ k, da + db + 1 ≤ k → coeff (pMul a b).val k = false := by
    intro k hk
    rw [coeff_pMul]
    apply xorRange_zero'
    intro i _
    by_cases hgt : a.val.length ≤ i
    · rw [coeff_eq_false_of_ge a.val hgt, Bool.false_and]
    · rw [coeff_eq_false_of_ge b.val (by omega), Bool.and_false]
  have hle : (pMul a b).val.length ≤ da + db + 1 :=
    trim_length_le_of_coeff_false (pMul a b).isTrim (da + db + 1) hcoeff_hi
  have hge : da + db + 1 ≤ (pMul a b).val.length := by
    by_cases h : da + db + 1 ≤ (pMul a b).val.length
    · exact h
    · exfalso
      have hf := coeff_eq_false_of_ge (pMul a b).val (k := da + db) (by omega)
      rw [hcoeff_top] at hf
      exact Bool.noConfusion hf
  omega

theorem pMul_ne_zero {a b : F2Poly} (ha : a ≠ pZero) (hb : b ≠ pZero) : pMul a b ≠ pZero := by
  intro hz
  have hl := pMul_length ha hb
  rw [hz] at hl
  have ha_pos : 0 < a.val.length := length_pos_of_ne_nil (fun h => ha (by cases a; subst h; rfl))
  have hb_pos : 0 < b.val.length := length_pos_of_ne_nil (fun h => hb (by cases b; subst h; rfl))
  simp [pZero] at hl
  omega

/-- Evaluation at `0` (`eval0 p = p(0)`). -/
def eval0 (p : F2Poly) : Bool := coeff p.val 0

/-- Evaluation at `1` (`eval1 p = p(1) = XOR of all coefficients`). -/
def rawEval1 : List Bool → Bool
  | [] => false
  | b :: bs => xor b (rawEval1 bs)

def eval1 (p : F2Poly) : Bool := rawEval1 p.val

theorem eval0_pMul (a b : F2Poly) : eval0 (pMul a b) = (eval0 a && eval0 b) := by
  unfold eval0; rw [coeff_pMul]; simp [xorRange]

private theorem rawEval1_trim : ∀ (p : List Bool), rawEval1 (trim p) = rawEval1 p
  | [] => rfl
  | b :: bs => by
      have ih := rawEval1_trim bs
      rw [trim_cons]
      cases htr : trim bs with
      | nil =>
          rw [htr] at ih
          cases b <;> simp [rawEval1, ← ih]
      | cons r rs =>
          rw [htr] at ih
          change xor b (rawEval1 (r :: rs)) = xor b (rawEval1 bs)
          rw [ih]

private theorem rawEval1_xorList : ∀ (a b : List Bool),
    rawEval1 (xorList a b) = xor (rawEval1 a) (rawEval1 b)
  | [], ys => by simp [xorList, rawEval1]
  | x :: xs, [] => by simp [xorList, rawEval1]
  | x :: xs, y :: ys => by
      simp only [xorList, rawEval1, xorB_eq_xor, rawEval1_xorList xs ys]
      cases x <;> cases y <;> cases rawEval1 xs <;> cases rawEval1 ys <;> rfl

private theorem rawEval1_rawMul : ∀ (a b : List Bool),
    rawEval1 (rawMul a b) = (rawEval1 a && rawEval1 b)
  | [], _ => rfl
  | x :: xs, b => by
      simp only [rawMul, rawEval1_xorList, rawEval1, rawEval1_rawMul xs b]
      cases x
      · simp [rawEval1]
      · simp only [↓reduceIte]
        cases rawEval1 xs <;> cases rawEval1 b <;> rfl

theorem eval1_pMul (a b : F2Poly) : eval1 (pMul a b) = (eval1 a && eval1 b) := by
  unfold eval1 pMul ofRaw
  rw [rawEval1_trim, rawEval1_rawMul]

/-! ## Part 2: Euclidean Division (`pDivMod`/`pMod`) & Constructive Bézout GCD (`pEgcd`) -/

def pShiftX (s : Nat) (p : F2Poly) : F2Poly := ofRaw (List.replicate s false ++ p.val)

theorem coeff_pShiftX (s : Nat) (p : F2Poly) (k : Nat) :
    coeff (pShiftX s p).val k = if s ≤ k then coeff p.val (k - s) else false := by
  unfold pShiftX
  rw [coeff_ofRaw, coeff_append, List.length_replicate]
  by_cases hlt : k < s
  · have hge : ¬ s ≤ k := by omega
    simp [hlt, hge, coeff_replicate_false]
  · have hge : s ≤ k := by omega
    simp [hlt, hge]

theorem pShiftX_eq_pMul_pPowX (s : Nat) (p : F2Poly) :
    pShiftX s p = pMul (pPowX s) p := by
  apply F2Poly.ext; intro k
  rw [coeff_pShiftX, coeff_pMul]
  by_cases hs : s ≤ k
  · simp only [hs, ↓reduceIte]
    have hsingle : ∀ (n target : Nat) (f : Nat → Bool), target < n →
        (∀ i, i < n → i ≠ target → f i = false) → xorRange n f = f target := by
      intro n target f ht hzero
      induction n with
      | zero => omega
      | succ m ih =>
          simp only [xorRange]
          by_cases hm : target = m
          · subst hm; rw [xorRange_zero' target f (fun i hi => hzero i (by omega) (by omega)), Bool.false_xor]
          · rw [hzero m (Nat.lt_succ_self m) (Ne.symm hm), Bool.xor_false]
            exact ih (by omega) (fun i hi hne => hzero i (by omega) hne)
    rw [hsingle (k + 1) s _ (by omega)]
    · rw [coeff_pPowX]; simp
    · intro i _ hne; rw [coeff_pPowX]; simp [hne]
  · simp only [hs, ↓reduceIte]
    symm; apply xorRange_zero'; intro i hi
    rw [coeff_pPowX]; simp [show i ≠ s by omega]

def pDivModAux (b : F2Poly) (hb : b ≠ pZero) :
    (fuel : Nat) → (a : F2Poly) → a.val.length ≤ fuel → F2Poly × F2Poly
  | 0, a, ha =>
      (pZero, a)
  | fuel + 1, a, ha =>
      if hlt : a.val.length < b.val.length then
        (pZero, a)
      else
        let s := a.val.length - b.val.length
        let a' := pAdd a (pShiftX s b)
        have hdrop : a'.val.length < a.val.length := by
          have hb_ne : b.val ≠ [] := fun h => hb (by cases b; subst h; rfl)
          have hb_pos : 0 < b.val.length := length_pos_of_ne_nil hb_ne
          have ha_pos : 0 < a.val.length := by omega
          have ha_ne : a.val ≠ [] := List.ne_nil_of_length_pos ha_pos
          have htop_a : coeff a.val (a.val.length - 1) = true := trim_top_true a.val a.isTrim ha_ne
          have htop_b : coeff b.val (b.val.length - 1) = true := trim_top_true b.val b.isTrim hb_ne
          have hle_drop : a'.val.length ≤ a.val.length - 1 := by
            apply trim_length_le_of_coeff_false a'.isTrim (a.val.length - 1)
            intro k hk
            dsimp only [a']
            rw [coeff_pAdd, coeff_pShiftX]
            by_cases htop : k = a.val.length - 1
            · subst htop
              have hsle : s ≤ a.val.length - 1 := by omega
              have hsub : a.val.length - 1 - s = b.val.length - 1 := by omega
              simp only [htop_a, hsle, ↓reduceIte, hsub, htop_b]; rfl
            · have hgt : a.val.length ≤ k := by omega
              have hsle : s ≤ k := by omega
              have hbge : b.val.length ≤ k - s := by dsimp only [s]; omega
              simp only [coeff_eq_false_of_ge a.val hgt, hsle, ↓reduceIte, coeff_eq_false_of_ge b.val hbge]; rfl
          omega
        let qr := pDivModAux b hb fuel a' (by omega)
        (pAdd (pPowX s) qr.1, qr.2)

def pDivMod (a b : F2Poly) (hb : b ≠ pZero) : F2Poly × F2Poly :=
  pDivModAux b hb a.val.length a (Nat.le_refl _)

def pMod (a b : F2Poly) (hb : b ≠ pZero) : F2Poly :=
  (pDivMod a b hb).2

private theorem pDivModAux_spec (b : F2Poly) (hb : b ≠ pZero) :
    ∀ (fuel : Nat) (a : F2Poly) (ha : a.val.length ≤ fuel),
      let qr := pDivModAux b hb fuel a ha;
      a = pAdd (pMul b qr.1) qr.2 ∧ qr.2.val.length < b.val.length
  | 0, a, ha => by
      have hb_pos : 0 < b.val.length := length_pos_of_ne_nil (fun h => hb (by cases b; subst h; rfl))
      have ha0 : a.val.length = 0 := by omega
      dsimp only [pDivModAux]
      rw [pMul_zero, zero_pAdd]
      exact ⟨rfl, by omega⟩
  | fuel + 1, a, ha => by
      dsimp only [pDivModAux]
      split
      · next hlt =>
          dsimp only
          rw [pMul_zero, zero_pAdd]
          exact ⟨rfl, hlt⟩
      · next hlt =>
          dsimp only
          let s := a.val.length - b.val.length
          let a' := pAdd a (pShiftX s b)
          have hih := pDivModAux_spec b hb fuel a' (by
            have hb_ne : b.val ≠ [] := fun h => hb (by cases b; subst h; rfl)
            have hb_pos : 0 < b.val.length := length_pos_of_ne_nil hb_ne
            have ha_pos : 0 < a.val.length := by omega
            have ha_ne : a.val ≠ [] := List.ne_nil_of_length_pos ha_pos
            have hle_drop : a'.val.length ≤ a.val.length - 1 := by
              apply trim_length_le_of_coeff_false a'.isTrim (a.val.length - 1)
              intro k hk
              dsimp only [a']
              rw [coeff_pAdd, coeff_pShiftX]
              by_cases htop : k = a.val.length - 1
              · subst htop
                have hsle : s ≤ a.val.length - 1 := by omega
                have hsub : a.val.length - 1 - s = b.val.length - 1 := by dsimp only [s]; omega
                simp only [trim_top_true a.val a.isTrim ha_ne, hsle, ↓reduceIte, hsub, trim_top_true b.val b.isTrim hb_ne]; rfl
              · have hsle : s ≤ k := by omega
                have hage : a.val.length ≤ k := by omega
                have hbge : b.val.length ≤ k - s := by dsimp only [s]; omega
                simp only [coeff_eq_false_of_ge a.val hage, hsle, ↓reduceIte, coeff_eq_false_of_ge b.val hbge]; rfl
            omega)
          refine ⟨?_, hih.2⟩
          rw [pMul_left_distrib, pMul_comm b (pPowX s), ← pShiftX_eq_pMul_pPowX, pAdd_assoc, ← hih.1]
          dsimp only [a']
          rw [pAdd_comm a (pShiftX s b), ← pAdd_assoc, pAdd_self, zero_pAdd]

theorem pDivMod_spec (a b : F2Poly) (hb : b ≠ pZero) :
    let qr := pDivMod a b hb;
    a = pAdd (pMul b qr.1) qr.2 ∧ qr.2.val.length < b.val.length :=
  pDivModAux_spec b hb a.val.length a (Nat.le_refl _)

theorem pMod_lt (a b : F2Poly) (hb : b ≠ pZero) : (pMod a b hb).val.length < b.val.length :=
  (pDivMod_spec a b hb).2

theorem pMod_unique {a b q r : F2Poly} (hb : b ≠ pZero)
    (heq : a = pAdd (pMul b q) r) (hr : r.val.length < b.val.length) :
    pMod a b hb = r := by
  have hspec := pDivMod_spec a b hb
  let q0 := (pDivMod a b hb).1
  let r0 := (pDivMod a b hb).2
  change r0 = r
  have hdiff : pMul b (pAdd q0 q) = pAdd r0 r := by
    have h1 : pAdd (pMul b q0) r0 = pAdd (pMul b q) r := hspec.1.symm.trans heq
    have h2 : pAdd (pAdd (pMul b q0) r0) (pAdd (pMul b q) r0) =
        pAdd (pAdd (pMul b q) r) (pAdd (pMul b q) r0) := congrArg (fun t => pAdd t (pAdd (pMul b q) r0)) h1
    rw [pMul_left_distrib]
    have hL : pAdd (pAdd (pMul b q0) r0) (pAdd (pMul b q) r0) = pAdd (pMul b q0) (pMul b q) := by
      rw [pAdd_assoc (pMul b q0) r0, ← pAdd_assoc r0 (pMul b q) r0, pAdd_comm r0 (pMul b q),
          pAdd_assoc (pMul b q) r0 r0, pAdd_self, pAdd_zero]
    have hR : pAdd (pAdd (pMul b q) r) (pAdd (pMul b q) r0) = pAdd r0 r := by
      rw [pAdd_comm (pMul b q) r, pAdd_assoc r (pMul b q), ← pAdd_assoc (pMul b q) (pMul b q) r0,
          pAdd_self, zero_pAdd, pAdd_comm]
    rw [hL, hR] at h2
    exact h2
  have hqeq : pAdd q0 q = pZero := by
    by_cases hnz : pAdd q0 q = pZero
    · exact hnz
    · exfalso
      have hlen_l := pMul_length hb hnz
      have hq_pos : 0 < (pAdd q0 q).val.length :=
        length_pos_of_ne_nil (fun h => hnz (by cases hq : pAdd q0 q with | mk v t => rw [hq] at h; subst h; rfl))
      have hlen_r : (pAdd r0 r).val.length < b.val.length := by
        have hle : (pAdd r0 r).val.length ≤ max r0.val.length r.val.length := by
          apply trim_length_le_of_coeff_false (pAdd r0 r).isTrim
          intro k hk
          rw [coeff_pAdd, coeff_eq_false_of_ge r0.val (by omega), coeff_eq_false_of_ge r.val (by omega)]; rfl
        have hspec2 : r0.val.length < b.val.length := hspec.2
        omega
      rw [hdiff] at hlen_l
      omega
  rw [hqeq, pMul_zero] at hdiff
  have hrr : pAdd (pAdd r0 r) r = pAdd pZero r := congrArg (fun t => pAdd t r) hdiff.symm
  rw [pAdd_assoc, pAdd_self, pAdd_zero, zero_pAdd] at hrr
  exact hrr

theorem pMod_eq_self {a b : F2Poly} (hb : b ≠ pZero) (hlt : a.val.length < b.val.length) :
    pMod a b hb = a :=
  pMod_unique hb (by rw [pMul_zero, zero_pAdd]) hlt

theorem pMod_pAdd (a c b : F2Poly) (hb : b ≠ pZero) :
    pMod (pAdd a c) b hb = pAdd (pMod a b hb) (pMod c b hb) := by
  have ha := pDivMod_spec a b hb
  have hc := pDivMod_spec c b hb
  apply pMod_unique hb (q := pAdd (pDivMod a b hb).1 (pDivMod c b hb).1)
  · rw [pMul_left_distrib]
    have hswap : ∀ x y z w : F2Poly, pAdd (pAdd x y) (pAdd z w) = pAdd (pAdd x z) (pAdd y w) := fun x y z w => by
      rw [pAdd_assoc x y, ← pAdd_assoc y z w, pAdd_comm y z, pAdd_assoc z y w, ← pAdd_assoc x z]
    dsimp only [pMod]
    rw [hswap (pMul b (pDivMod a b hb).1) (pMul b (pDivMod c b hb).1) (pDivMod a b hb).2 (pDivMod c b hb).2,
        ← ha.1, ← hc.1]
  · have hle : (pAdd (pMod a b hb) (pMod c b hb)).val.length ≤ max (pMod a b hb).val.length (pMod c b hb).val.length := by
      apply trim_length_le_of_coeff_false (pAdd (pMod a b hb) (pMod c b hb)).isTrim
      intro k hk
      rw [coeff_pAdd, coeff_eq_false_of_ge (pMod a b hb).val (by omega), coeff_eq_false_of_ge (pMod c b hb).val (by omega)]; rfl
    have h1 := ha.2; have h2 := hc.2; dsimp only [pMod] at hle ⊢; omega

theorem pMod_pMul_left (a c b : F2Poly) (hb : b ≠ pZero) :
    pMod (pMul (pMod a b hb) c) b hb = pMod (pMul a c) b hb := by
  have ha := pDivMod_spec a b hb
  have hm := pDivMod_spec (pMul (pMod a b hb) c) b hb
  apply (pMod_unique hb (q := pAdd (pMul (pDivMod a b hb).1 c) (pDivMod (pMul (pMod a b hb) c) b hb).1) _ hm.2).symm
  rw [pMul_left_distrib, ← pMul_assoc, pAdd_assoc, ← hm.1]
  dsimp only [pMod]
  rw [← pMul_right_distrib, ← ha.1]

theorem pMod_pMul_right (a c b : F2Poly) (hb : b ≠ pZero) :
    pMod (pMul a (pMod c b hb)) b hb = pMod (pMul a c) b hb := by
  rw [pMul_comm a (pMod c b hb), pMod_pMul_left, pMul_comm]

theorem pMod_pMod (a b : F2Poly) (hb : b ≠ pZero) :
    pMod (pMod a b hb) b hb = pMod a b hb :=
  pMod_eq_self hb (pMod_lt a b hb)

/-- Divisibility in `𝔽₂[X]`. -/
def pDvd (g a : F2Poly) : Prop := ∃ q : F2Poly, a = pMul g q

theorem pDvd_zero (g : F2Poly) : pDvd g pZero := ⟨pZero, (pMul_zero g).symm⟩
theorem pDvd_refl (g : F2Poly) : pDvd g g := ⟨pOne, (pMul_one g).symm⟩
theorem pDvd_trans {a b c : F2Poly} (h1 : pDvd a b) (h2 : pDvd b c) : pDvd a c := by
  rcases h1 with ⟨q1, rfl⟩; rcases h2 with ⟨q2, rfl⟩
  exact ⟨pMul q1 q2, pMul_assoc a q1 q2⟩
theorem pDvd_pAdd {g a b : F2Poly} (ha : pDvd g a) (hb : pDvd g b) : pDvd g (pAdd a b) := by
  rcases ha with ⟨q1, rfl⟩; rcases hb with ⟨q2, rfl⟩
  exact ⟨pAdd q1 q2, (pMul_left_distrib g q1 q2).symm⟩
theorem pDvd_pMul_right {g a : F2Poly} (h : pDvd g a) (c : F2Poly) : pDvd g (pMul a c) := by
  rcases h with ⟨q, rfl⟩; exact ⟨pMul q c, pMul_assoc g q c⟩

/-- Constructive Extended Euclidean Algorithm over `𝔽₂[X]`: returns `(g, u, v)` with `g = u*a + v*b`. -/
def pEgcdAux : (fuel : Nat) → (a b : F2Poly) → b.val.length ≤ fuel → F2Poly × F2Poly × F2Poly
  | 0, a, _, _ => (a, pOne, pZero)
  | fuel + 1, a, b, hb_le =>
      if hb : b = pZero then
        (a, pOne, pZero)
      else
        let qr := pDivMod a b hb
        have hr_lt : qr.2.val.length < b.val.length := (pDivMod_spec a b hb).2
        let res := pEgcdAux fuel b qr.2 (by omega)
        (res.1, res.2.2, pAdd res.2.1 (pMul res.2.2 qr.1))

def pEgcd (a b : F2Poly) : F2Poly × F2Poly × F2Poly :=
  pEgcdAux b.val.length a b (Nat.le_refl _)

private theorem pEgcdAux_spec :
    ∀ (fuel : Nat) (a b : F2Poly) (hb_le : b.val.length ≤ fuel),
      let res := pEgcdAux fuel a b hb_le;
      res.1 = pAdd (pMul res.2.1 a) (pMul res.2.2 b) ∧
      pDvd res.1 a ∧ pDvd res.1 b
  | 0, a, b, hb_le => by
      have hb0 : b = pZero := by
        cases b with | mk vb htb =>
        cases vb with
        | nil => rfl
        | cons _ _ => simp at hb_le
      subst hb0
      dsimp only [pEgcdAux]
      rw [one_pMul, pMul_zero, pAdd_zero]
      exact ⟨rfl, pDvd_refl a, pDvd_zero a⟩
  | fuel + 1, a, b, hb_le => by
      dsimp only [pEgcdAux]
      by_cases hb : b = pZero
      · subst hb
        simp only [↓reduceDIte]
        rw [one_pMul, pMul_zero, pAdd_zero]
        exact ⟨rfl, pDvd_refl a, pDvd_zero a⟩
      · simp only [hb, ↓reduceDIte]
        let qr := pDivMod a b hb
        have hspec := pDivMod_spec a b hb
        have hqr2_lt : qr.2.val.length < b.val.length := hspec.2
        have hih := pEgcdAux_spec fuel b qr.2 (by omega)
        rcases hih with ⟨hbez, hdb, hdr⟩
        refine ⟨?_, ?_, hdb⟩
        · -- `g = u'*b + v'*r = v'*a + (u' + v'*q)*b` since `r = a + b*q`!
          rw [pMul_right_distrib, pMul_assoc, pMul_comm qr.1 b, ← pAdd_assoc,
              pAdd_comm (pMul _ a) (pMul _ b), pAdd_assoc, ← pMul_left_distrib]
          have hr_eq : pAdd a (pMul b qr.1) = qr.2 := by
            rw [hspec.1, pAdd_comm (pMul b qr.1) qr.2, pAdd_assoc, pAdd_self, pAdd_zero]
          rw [hr_eq]
          exact hbez
        · -- `g ∣ b` and `g ∣ r` and `a = b*q + r ⟹ g ∣ a`!
          rcases pDvd_pAdd (pDvd_pMul_right hdb qr.1) hdr with ⟨q0, hq0⟩
          exact ⟨q0, hspec.1.trans hq0⟩

theorem pEgcd_spec (a b : F2Poly) :
    let res := pEgcd a b;
    res.1 = pAdd (pMul res.2.1 a) (pMul res.2.2 b) ∧
    pDvd res.1 a ∧ pDvd res.1 b :=
  pEgcdAux_spec b.val.length a b (Nat.le_refl _)

/-! ## Part 3: Concrete Quotient Ring/Field `GF2Mod f` & Constructive `[IsCharTwoField]` -/

/-- Irreducibility over `𝔽₂[X]`: `deg(f) ≥ 1` and every factorization has a unit (`len ≤ 1`). -/
def IsIrreducible (f : F2Poly) : Prop :=
  2 ≤ f.val.length ∧ ∀ a b : F2Poly, f = pMul a b → a.val.length ≤ 1 ∨ b.val.length ≤ 1

/-- Concrete quotient-ring carrier `𝔽₂[X] / (f)` (`deg(a) < deg(f)`). -/
structure GF2Mod (f : F2Poly) where
  poly : F2Poly
  lt : poly.val.length < f.val.length
  deriving DecidableEq

theorem GF2Mod.ext {f : F2Poly} {a b : GF2Mod f} (h : a.poly = b.poly) : a = b := by
  cases a; cases b; congr

private theorem f_ne_zero_of_len2 {f : F2Poly} (hf : 2 ≤ f.val.length) : f ≠ pZero := by
  intro h; subst h; simp [pZero] at hf

def gfZero (f : F2Poly) (hf : 2 ≤ f.val.length) : GF2Mod f :=
  ⟨pZero, by simp [pZero]; omega⟩

def gfOne (f : F2Poly) (hf : 2 ≤ f.val.length) : GF2Mod f :=
  ⟨pOne, by simp [pOne]; omega⟩

def gfX (f : F2Poly) (hf : 3 ≤ f.val.length) : GF2Mod f :=
  ⟨pX, by simp [pX]; omega⟩

def gfAdd {f : F2Poly} (a b : GF2Mod f) : GF2Mod f :=
  ⟨pAdd a.poly b.poly, by
    have hle : (pAdd a.poly b.poly).val.length ≤ max a.poly.val.length b.poly.val.length := by
      apply trim_length_le_of_coeff_false (pAdd a.poly b.poly).isTrim
      intro k hk
      rw [coeff_pAdd, coeff_eq_false_of_ge a.poly.val (by omega), coeff_eq_false_of_ge b.poly.val (by omega)]; rfl
    have ha := a.lt; have hb := b.lt
    omega⟩

def gfMul {f : F2Poly} (hf : 2 ≤ f.val.length) (a b : GF2Mod f) : GF2Mod f :=
  ⟨pMod (pMul a.poly b.poly) f (f_ne_zero_of_len2 hf), pMod_lt _ _ _⟩

def gfInv {f : F2Poly} (hf : 2 ≤ f.val.length) (a : GF2Mod f) : GF2Mod f :=
  if a.poly = pZero then gfZero f hf
  else ⟨pMod (pEgcd f a.poly).2.2 f (f_ne_zero_of_len2 hf), pMod_lt _ _ _⟩

/-- Iterated squaring in the ring `GF2Mod f` (defined even before proving `IsIrreducible f`!). -/
def gfFrobPowRing (f : F2Poly) (hf : 2 ≤ f.val.length) : Nat → GF2Mod f → GF2Mod f
  | 0, x => x
  | k + 1, x => let y := gfFrobPowRing f hf k x; gfMul hf y y

/-- Concrete `IsCharTwoField` instance for `GF2Mod f` whenever `IsIrreducible f`! -/
@[instance_reducible]
def instIsCharTwoFieldGF2Mod (f : F2Poly) (hirr : IsIrreducible f) : IsCharTwoField (GF2Mod f) :=
  let hf : 2 ≤ f.val.length := hirr.1
  let hfnz : f ≠ pZero := f_ne_zero_of_len2 hf
  { zero := gfZero f hf
    one := gfOne f hf
    add := gfAdd
    neg := id
    sub := gfAdd
    mul := gfMul hf
    inv := gfInv hf
    add_assoc := fun a b c => GF2Mod.ext (pAdd_assoc a.poly b.poly c.poly)
    add_comm := fun a b => GF2Mod.ext (pAdd_comm a.poly b.poly)
    zero_add := fun a => GF2Mod.ext (zero_pAdd a.poly)
    add_zero := fun a => GF2Mod.ext (pAdd_zero a.poly)
    neg_add_cancel := fun a => GF2Mod.ext (pAdd_self a.poly)
    sub_eq_add_neg := fun _ _ => rfl
    mul_assoc := fun a b c => by
      apply GF2Mod.ext
      change pMod (pMul (pMod (pMul a.poly b.poly) f hfnz) c.poly) f hfnz =
        pMod (pMul a.poly (pMod (pMul b.poly c.poly) f hfnz)) f hfnz
      rw [pMod_pMul_left, pMod_pMul_right, pMul_assoc]
    mul_comm := fun a b => GF2Mod.ext (by change pMod (pMul a.poly b.poly) f hfnz = pMod (pMul b.poly a.poly) f hfnz; rw [pMul_comm])
    one_mul := fun a => GF2Mod.ext (by change pMod (pMul pOne a.poly) f hfnz = a.poly; rw [one_pMul, pMod_eq_self hfnz a.lt])
    mul_one := fun a => GF2Mod.ext (by change pMod (pMul a.poly pOne) f hfnz = a.poly; rw [pMul_one, pMod_eq_self hfnz a.lt])
    left_distrib := fun a b c => GF2Mod.ext (by
      change pMod (pMul a.poly (pAdd b.poly c.poly)) f hfnz = pAdd (pMod (pMul a.poly b.poly) f hfnz) (pMod (pMul a.poly c.poly) f hfnz)
      rw [pMul_left_distrib, pMod_pAdd])
    right_distrib := fun a b c => GF2Mod.ext (by
      change pMod (pMul (pAdd a.poly b.poly) c.poly) f hfnz = pAdd (pMod (pMul a.poly c.poly) f hfnz) (pMod (pMul b.poly c.poly) f hfnz)
      rw [pMul_right_distrib, pMod_pAdd])
    zero_ne_one := fun h => pOne_ne_pZero (congrArg GF2Mod.poly h).symm
    mul_inv_cancel := fun a ha => by
      have ha_nz : a.poly ≠ pZero := fun hp => ha (GF2Mod.ext hp)
      apply GF2Mod.ext
      change pMod (pMul a.poly (gfInv hf a).poly) f hfnz = pOne
      unfold gfInv
      simp only [ha_nz, ↓reduceIte]
      rw [pMod_pMul_right]
      have hspec := pEgcd_spec f a.poly
      rcases hspec with ⟨hbez, ⟨qf, hqf⟩, ⟨qa, hqa⟩⟩
      let g := (pEgcd f a.poly).1
      let u := (pEgcd f a.poly).2.1
      let v := (pEgcd f a.poly).2.2
      change g = pAdd (pMul u f) (pMul v a.poly) at hbez
      change f = pMul g qf at hqf
      change a.poly = pMul g qa at hqa
      have hg_nz : g ≠ pZero := fun hg0 => hfnz (by rw [hqf, hg0, zero_pMul])
      have hqa_nz : qa ≠ pZero := fun h0 => ha_nz (by rw [hqa, h0, pMul_zero])
      have hlen_ga : g.val.length ≤ a.poly.val.length := by
        have hl := pMul_length hg_nz hqa_nz
        rw [← hqa] at hl
        have hpos : 0 < qa.val.length := length_pos_of_ne_nil (fun h => hqa_nz (by cases qa; subst h; rfl))
        omega
      have hg_le1 : g.val.length ≤ 1 := by
        cases hirr.2 g qf hqf with
        | inl hle => exact hle
        | inr hqle =>
            have hqf_nz : qf ≠ pZero := fun h0 => hfnz (by rw [hqf, h0, pMul_zero])
            have hl := pMul_length hg_nz hqf_nz
            rw [← hqf] at hl
            have ha_lt := a.lt
            omega
      have hg_one : g = pOne := by
        have hg_ne : g.val ≠ [] := fun h => hg_nz (F2Poly.ext (fun k => by rw [h]; rfl))
        have htop := trim_top_true g.val g.isTrim hg_ne
        have hlen1 : g.val.length = 1 := by
          have := length_pos_of_ne_nil hg_ne; omega
        apply F2Poly.ext; intro k
        cases k with
        | zero =>
            have h0 : coeff g.val 0 = true := by simpa [hlen1] using htop
            exact h0
        | succ k' =>
            rw [coeff_eq_false_of_ge g.val (by omega), coeff_eq_false_of_ge pOne.val (by simp [pOne])]
      rw [hg_one] at hbez
      have hrem : pMul a.poly v = pAdd (pMul f u) pOne := by
        have h1 := congrArg (fun t => pAdd t (pMul f u)) hbez.symm
        rw [pMul_comm u f, pAdd_assoc, pAdd_comm (pMul v a.poly) (pMul f u),
            ← pAdd_assoc (pMul f u) (pMul f u), pAdd_self, zero_pAdd, pMul_comm v a.poly,
            pAdd_comm pOne] at h1
        exact h1
      exact pMod_unique hfnz hrem (by simp [pOne]; omega)
    inv_zero := by
      apply GF2Mod.ext
      change (gfInv hf (gfZero f hf)).poly = (gfZero f hf).poly
      unfold gfInv gfZero; simp
    char_two := fun a => GF2Mod.ext (pAdd_self a.poly) }

/-- Canonical monomial basis `g_i = X^i mod f` (`i : Fin N`, `N ≤ deg(f)`) matching
    `gabidulin_bitsliced_ct.rs:547-553`. -/
def gfBasis (f : F2Poly) (hf : 2 ≤ f.val.length) (N : Nat) (hN : N ≤ f.val.length - 1) :
    Fin N → GF2Mod f :=
  fun i => ⟨pPowX i.val, by rw [pPowX_length]; omega⟩

/-- **Canonical Basis `𝔽₂`-Linear Independence (`gabidulin_bitsliced_ct.rs:547-553`):**
    For EVERY irreducible `f` of degree `m = f.val.length - 1` and EVERY `N ≤ m`,
    the canonical basis `g_i = X^i` (`i : Fin N`) is `𝔽₂`-linearly independent! -/
theorem gfBasis_f2LinIndep (f : F2Poly) (hirr : IsIrreducible f) (N : Nat) (hN : N ≤ f.val.length - 1) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    F2LinIndep (gfBasis f hirr.1 N hN) := by
  letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
  have hcoeff_comb : ∀ {d : Nat} (hd : d ≤ f.val.length - 1) (off : Nat) (hoff : off + d ≤ f.val.length - 1)
      (c : Fin d → Bool) (k : Nat),
      coeff (f2LinComb c (fun i : Fin d => (⟨pPowX (off + i.val), by rw [pPowX_length]; omega⟩ : GF2Mod f))).poly.val k =
        if h : off ≤ k ∧ k < off + d then c ⟨k - off, by omega⟩ else false := by
    intro d
    induction d with
    | zero =>
        intro _ off _ c k
        have hnot : ¬ (off ≤ k ∧ k < off + 0) := by omega
        simp only [f2LinComb, hnot, ↓reduceDIte]
        rfl
    | succ d' ih =>
        intro hd off hoff c k
        simp only [f2LinComb]
        have hhead : (if c ⟨0, Nat.zero_lt_succ d'⟩ = true
            then (⟨pPowX (off + 0), by rw [pPowX_length]; omega⟩ : GF2Mod f)
            else (0 : GF2Mod f)).poly =
            if c ⟨0, Nat.zero_lt_succ d'⟩ = true then pPowX (off + 0) else pZero := by
          cases c ⟨0, Nat.zero_lt_succ d'⟩ <;> rfl
        have hadd_poly : ∀ x y : GF2Mod f, (x + y).poly = pAdd x.poly y.poly := fun _ _ => rfl
        rw [hadd_poly, hhead]
        have hshift_fn : (fun i : Fin d' => (⟨pPowX (off + i.succ.val), by rw [pPowX_length, Fin.val_succ]; have := i.isLt; have := hirr.1; omega⟩ : GF2Mod f)) =
            (fun i : Fin d' => (⟨pPowX ((off + 1) + i.val), by rw [pPowX_length]; have := i.isLt; have := hirr.1; omega⟩ : GF2Mod f)) := by
          funext i; apply GF2Mod.ext; exact congrArg pPowX (by simp only [Fin.val_succ]; omega)
        have hd' : d' ≤ f.val.length - 1 := by omega
        have hoff' : (off + 1) + d' ≤ f.val.length - 1 := by omega
        rw [coeff_pAdd, hshift_fn, ih hd' (off + 1) hoff' (fun i => c i.succ) k]
        by_cases hk0 : k = off
        · rw [hk0]
          have h1 : off ≤ off ∧ off < off + (d' + 1) := ⟨Nat.le_refl _, by omega⟩
          have h2 : ¬ (off + 1 ≤ off ∧ off < off + 1 + d') := by omega
          have hrhs : (if h : off ≤ off ∧ off < off + (d' + 1) then c ⟨off - off, by omega⟩ else false) =
              c ⟨0, Nat.zero_lt_succ d'⟩ := by
            split
            · congr 1; exact Fin.ext (Nat.sub_self off)
            · contradiction
          have hmid : (if h : off + 1 ≤ off ∧ off < off + 1 + d' then c (⟨off - (off + 1), by omega⟩ : Fin d').succ else false) = false := by
            split
            · contradiction
            · rfl
          rw [hrhs, hmid, Bool.xor_false]
          cases c ⟨0, Nat.zero_lt_succ d'⟩
          · rfl
          · simp [coeff_pPowX]
        · have hhead' : coeff (if c ⟨0, Nat.zero_lt_succ d'⟩ = true then pPowX (off + 0) else pZero).val k = false := by
            cases c ⟨0, Nat.zero_lt_succ d'⟩
            · rfl
            · simp only [↓reduceIte, coeff_pPowX]; exact decide_eq_false (by omega)
          rw [hhead', Bool.false_xor]
          by_cases htail : off + 1 ≤ k ∧ k < off + 1 + d'
          · have hall : off ≤ k ∧ k < off + (d' + 1) := ⟨by omega, by omega⟩
            have hL : (if h : off + 1 ≤ k ∧ k < off + 1 + d' then c (⟨k - (off + 1), by omega⟩ : Fin d').succ else false) =
                c (⟨k - (off + 1), by omega⟩ : Fin d').succ := by split <;> first | rfl | contradiction
            have hR : (if h : off ≤ k ∧ k < off + (d' + 1) then c ⟨k - off, by omega⟩ else false) =
                c ⟨k - off, by omega⟩ := by split <;> first | rfl | contradiction
            rw [hL, hR]
            congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
          · have hall : ¬ (off ≤ k ∧ k < off + (d' + 1)) := by omega
            have hL : (if h : off + 1 ≤ k ∧ k < off + 1 + d' then c (⟨k - (off + 1), by omega⟩ : Fin d').succ else false) = false := by
              split <;> first | rfl | contradiction
            have hR : (if h : off ≤ k ∧ k < off + (d' + 1) then c ⟨k - off, by omega⟩ else false) = false := by
              split <;> first | rfl | contradiction
            rw [hL, hR]
  intro c hsum i
  have hc := hcoeff_comb hN 0 (by omega) c i.val
  have hzero : coeff (f2LinComb c (gfBasis f hirr.1 N hN)).poly.val i.val = false := by
    rw [hsum]; rfl
  have hbg : (fun j : Fin N => (⟨pPowX (0 + j.val), by rw [pPowX_length]; omega⟩ : GF2Mod f)) = gfBasis f hirr.1 N hN := by
    funext j; apply GF2Mod.ext; simp [gfBasis]
  rw [hbg, hzero] at hc
  have hi : 0 ≤ i.val ∧ i.val < 0 + N := ⟨Nat.zero_le _, by omega⟩
  have hrhs : (if h : 0 ≤ i.val ∧ i.val < 0 + N then c ⟨i.val - 0, by omega⟩ else false) = c i := by
    split
    · rfl
    · contradiction
  rw [hrhs] at hc
  exact hc.symm

/-! ## Part 4: Finite-Field Frobenius Order & Rabin's Prime-Degree Irreducibility Theorem -/

private theorem nodup_map_of_inj {α β : Type u} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      rw [List.map_cons, List.nodup_cons]
      have hxn := (List.nodup_cons.mp h).1
      have hxs := (List.nodup_cons.mp h).2
      refine ⟨?_, nodup_map_of_inj hf hxs⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨y, hy, hyx⟩
      exact hxn (hf y x hyx ▸ hy)

private theorem not_mem_erase_of_nodup {α : Type u} [DecidableEq α] (x : α) :
    ∀ {L : List α}, L.Nodup → x ∉ L.erase x
  | [], _ => by simp
  | y :: ys, h => by
      have hyn := (List.nodup_cons.mp h).1
      have hys := (List.nodup_cons.mp h).2
      by_cases hxy : y = x
      · subst hxy
        simp [List.erase_cons_head, hyn]
      · have hbeq : (y == x) = false := beq_false_of_ne hxy
        simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
        exact ⟨Ne.symm hxy, not_mem_erase_of_nodup x hys⟩

/-- All `2^d` bit-lists of exact length `d` (duplicate-free). -/
def allBitLists : Nat → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBitLists d).map (false :: ·) ++ (allBitLists d).map (true :: ·)

private theorem allBitLists_length : ∀ d : Nat, (allBitLists d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
      simp [allBitLists, allBitLists_length d, Nat.pow_succ, Nat.mul_two]

private theorem mem_allBitLists_iff : ∀ (d : Nat) (l : List Bool), l ∈ allBitLists d ↔ l.length = d
  | 0, [] => by simp [allBitLists]
  | 0, _ :: _ => by simp [allBitLists]
  | d + 1, [] => by simp [allBitLists]
  | d + 1, b :: bs => by
      simp only [allBitLists, List.mem_append, List.mem_map, List.length_cons]
      cases b
      · constructor
        · rintro (⟨l, hl, heq⟩ | ⟨l, _, heq⟩)
          · have h1 := (List.cons.inj heq).2; subst h1
            exact congrArg Nat.succ ((mem_allBitLists_iff d l).mp hl)
          · exact Bool.noConfusion (List.cons.inj heq).1
        · intro h
          left; exact ⟨bs, (mem_allBitLists_iff d bs).mpr (Nat.succ.inj h), rfl⟩
      · constructor
        · rintro (⟨l, _, heq⟩ | ⟨l, hl, heq⟩)
          · exact Bool.noConfusion (List.cons.inj heq).1
          · have h1 := (List.cons.inj heq).2; subst h1
            exact congrArg Nat.succ ((mem_allBitLists_iff d l).mp hl)
        · intro h
          right; exact ⟨bs, (mem_allBitLists_iff d bs).mpr (Nat.succ.inj h), rfl⟩

private theorem allBitLists_nodup : ∀ d : Nat, (allBitLists d).Nodup
  | 0 => by simp [allBitLists]
  | d + 1 => by
      have ih := allBitLists_nodup d
      simp only [allBitLists, List.nodup_append]
      refine ⟨nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ih,
              nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ih, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, _, rfl⟩
      rcases hy with ⟨b, _, rfl⟩
      exact Bool.noConfusion (List.cons.inj hxy).1

/-- Right-pad a list of length `≤ d` with `false`s to exact length `d`. -/
def padToLen (d : Nat) (l : List Bool) : List Bool :=
  l ++ List.replicate (d - l.length) false

private theorem trim_padToLen {l : List Bool} {d : Nat} (htr : trim l = l) :
    trim (padToLen d l) = l := by
  have heq : trim (padToLen d l) = trim l := (trim_eq_iff (padToLen d l) l).mpr (by
    intro k
    unfold padToLen
    rw [coeff_append]
    by_cases hlt : k < l.length
    · simp [hlt]
    · have hge : l.length ≤ k := by omega
      simp [hlt, coeff_replicate_false, coeff_eq_false_of_ge l hge])
  exact heq.trans htr

/-- Finite-field product `∏_{x ∈ L} x` and power `a ^ n` over `[IsCharTwoField K]`. -/
private def listProd {K : Type u} [One K] [Mul K] : List K → K
  | [] => 1
  | x :: xs => x * listProd xs

private def fieldPow {K : Type u} [One K] [Mul K] (a : K) : Nat → K
  | 0 => 1
  | n + 1 => a * fieldPow a n

private theorem fieldPow_add {K : Type u} [IsCharTwoField K] (a : K) :
    ∀ m n : Nat, fieldPow a (m + n) = fieldPow a m * fieldPow a n
  | 0, n => by simp [fieldPow, IsField.one_mul]
  | m + 1, n => by
      have h : (m + 1) + n = (m + n) + 1 := by omega
      rw [h, fieldPow, fieldPow, fieldPow_add a m n, IsField.mul_assoc]

private theorem fieldPow_two_pow_eq_frobPow {K : Type u} [IsCharTwoField K] (a : K) :
    ∀ k : Nat, fieldPow a (2 ^ k) = frobPow k a
  | 0 => by simp [fieldPow, frobPow, IsField.mul_one]
  | k + 1 => by
      have h : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      rw [h, fieldPow_add, fieldPow_two_pow_eq_frobPow a k]
      rfl

private theorem listProd_map_mul {K : Type u} [IsCharTwoField K] (a : K) :
    ∀ L : List K, listProd (L.map (a * ·)) = fieldPow a L.length * listProd L
  | [] => by simp [listProd, fieldPow, IsField.mul_one]
  | x :: xs => by
      simp only [List.map_cons, listProd, List.length_cons, fieldPow, listProd_map_mul a xs]
      rw [IsField.mul_assoc a x, ← IsField.mul_assoc x (fieldPow a xs.length),
          IsField.mul_comm x (fieldPow a xs.length), IsField.mul_assoc (fieldPow a xs.length) x,
          ← IsField.mul_assoc a (fieldPow a xs.length)]

private theorem listProd_ne_zero {K : Type u} [IsCharTwoField K] :
    ∀ L : List K, (∀ x ∈ L, x ≠ 0) → listProd L ≠ 0
  | [], _ => fun h => IsField.zero_ne_one h.symm
  | x :: xs, h => fun hz => by
      cases mul_eq_zero hz with
      | inl hx => exact h x (List.Mem.head xs) hx
      | inr hxs => exact listProd_ne_zero xs (fun y hy => h y (List.Mem.tail x hy)) hxs

private theorem listProd_erase {K : Type u} [IsCharTwoField K] [DecidableEq K] (x : K) :
    ∀ L : List K, x ∈ L → listProd L = x * listProd (L.erase x)
  | [], h => nomatch h
  | y :: ys, h => by
      by_cases hxy : y = x
      · subst hxy; rw [List.erase_cons_head]; rfl
      · have hxys : x ∈ ys := by
          cases h with
          | head => exact absurd rfl hxy
          | tail _ hm => exact hm
        have hbeq : (y == x) = false := beq_false_of_ne hxy
        simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, listProd]
        rw [listProd_erase x ys hxys, ← IsField.mul_assoc, IsField.mul_comm y x, IsField.mul_assoc]

private theorem listProd_eq_of_nodup_subset_len {K : Type u} [IsCharTwoField K] [DecidableEq K] :
    ∀ (L1 L2 : List K), L1.Nodup → L2.Nodup → L1.length = L2.length → (∀ x ∈ L1, x ∈ L2) →
      listProd L1 = listProd L2
  | [], L2, _, _, hlen, _ => by
      cases L2 with
      | nil => rfl
      | cons _ _ => simp at hlen
  | x :: xs, L2, hnd1, hnd2, hlen, hsub => by
      have hx2 : x ∈ L2 := hsub x (List.Mem.head xs)
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd1).1
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd1).2
      have hnd_er : (L2.erase x).Nodup := hnd2.erase x
      have hlen_er : xs.length = (L2.erase x).length := by
        rw [List.length_erase_of_mem hx2]
        simp only [List.length_cons] at hlen
        have hpos : 0 < L2.length := List.length_pos_of_mem hx2
        omega
      have hsub_er : ∀ y ∈ xs, y ∈ L2.erase x := by
        intro y hy
        have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub y (List.Mem.tail x hy))
      rw [listProd, listProd_erase x L2 hx2]
      congr 1
      exact listProd_eq_of_nodup_subset_len xs (L2.erase x) hnd_xs hnd_er hlen_er hsub_er

/-- **Finite-Field Frobenius Order Theorem for EVERY Irreducible `p ∈ 𝔽₂[X]`:**
    In `GF2Mod p` of degree `d = p.val.length - 1`, every element satisfies `frobPow d x = x`! -/
theorem gfMod_frobPow_deg_eq_self (p : F2Poly) (hirr : IsIrreducible p) :
    letI : IsCharTwoField (GF2Mod p) := instIsCharTwoFieldGF2Mod p hirr
    ∀ x : GF2Mod p, frobPow (p.val.length - 1) x = x := by
  letI : IsCharTwoField (GF2Mod p) := instIsCharTwoFieldGF2Mod p hirr
  let d := p.val.length - 1
  have hd_pos : 1 ≤ d := by have := hirr.1; omega
  let toElem : List Bool → GF2Mod p := fun l =>
    if h : (trim l).length < p.val.length then ⟨ofRaw l, h⟩ else gfZero p hirr.1
  let allElems : List (GF2Mod p) := (allBitLists d).map toElem
  have htoElem_inj : ∀ l1 l2 : List Bool, l1 ∈ allBitLists d → l2 ∈ allBitLists d →
      toElem l1 = toElem l2 → l1 = l2 := by
    intro l1 l2 hl1 hl2 heq
    have hlen1 : l1.length = d := (mem_allBitLists_iff d l1).mp hl1
    have hlen2 : l2.length = d := (mem_allBitLists_iff d l2).mp hl2
    have hlt1 : (trim l1).length < p.val.length := by have := trim_length_le l1; omega
    have hlt2 : (trim l2).length < p.val.length := by have := trim_length_le l2; omega
    simp only [toElem, hlt1, hlt2, ↓reduceDIte] at heq
    have htr : trim l1 = trim l2 := congrArg (fun x => x.poly.val) heq
    have hc := (trim_eq_iff l1 l2).mp htr
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have hci := hc i
    unfold coeff at hci
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using hci
  have hall_nodup : allElems.Nodup := by
    have hnd := allBitLists_nodup d
    dsimp only [allElems]
    have hmap_nd : ∀ (L : List (List Bool)), L.Nodup → (∀ l ∈ L, l ∈ allBitLists d) → (L.map toElem).Nodup := by
      intro L hL hsub
      induction L with
      | nil => simp
      | cons x xs ih =>
          rw [List.map_cons, List.nodup_cons]
          have hxn := (List.nodup_cons.mp hL).1
          have hxs := (List.nodup_cons.mp hL).2
          refine ⟨?_, ih hxs (fun y hy => hsub y (List.Mem.tail x hy))⟩
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨y, hy, hyx⟩
          have heq := htoElem_inj y x (hsub y (List.Mem.tail x hy)) (hsub x (List.Mem.head xs)) hyx
          subst heq
          exact hxn hy
    exact hmap_nd (allBitLists d) hnd (fun _ h => h)
  have hall_mem : ∀ x : GF2Mod p, x ∈ allElems := by
    intro x
    dsimp only [allElems]
    rw [List.mem_map]
    refine ⟨padToLen d x.poly.val, (mem_allBitLists_iff d _).mpr ?_, ?_⟩
    · unfold padToLen; rw [List.length_append, List.length_replicate]; have := x.lt; omega
    · have htr : trim (padToLen d x.poly.val) = x.poly.val := trim_padToLen x.poly.isTrim
      have hlt : (trim (padToLen d x.poly.val)).length < p.val.length := by rw [htr]; exact x.lt
      simp only [toElem, hlt, ↓reduceDIte]
      apply GF2Mod.ext
      apply F2Poly.ext
      intro k
      rw [coeff_ofRaw, ← coeff_trim (padToLen d x.poly.val) k, htr]
  let nzElems : List (GF2Mod p) := allElems.erase (0 : GF2Mod p)
  have hnz_nodup : nzElems.Nodup := hall_nodup.erase 0
  have hnz_len : nzElems.length = 2 ^ d - 1 := by
    dsimp only [nzElems]
    rw [List.length_erase_of_mem (hall_mem 0)]
    dsimp only [allElems]
    rw [List.length_map, allBitLists_length]
  have hnz_mem_iff : ∀ y : GF2Mod p, y ∈ nzElems ↔ y ≠ 0 := by
    intro y
    constructor
    · intro hm hy; subst hy; exact not_mem_erase_of_nodup (0 : GF2Mod p) hall_nodup hm
    · intro hne; exact (List.mem_erase_of_ne hne).mpr (hall_mem y)
  intro x
  by_cases hx : x = 0
  · subst hx; exact frobPow_zero d
  · have hmap_nd : (nzElems.map (x * ·)).Nodup := by
      exact nodup_map_of_inj (fun a b hab => by
        have h1 : x⁻¹ * (x * a) = x⁻¹ * (x * b) := congrArg (x⁻¹ * ·) hab
        rw [← IsField.mul_assoc, ← IsField.mul_assoc, inv_mul_cancel hx, IsField.one_mul, IsField.one_mul] at h1
        exact h1) hnz_nodup
    have hmap_sub : ∀ y ∈ nzElems.map (x * ·), y ∈ nzElems := by
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩
      rw [hnz_mem_iff] at hz ⊢
      intro h0
      cases mul_eq_zero h0 with
      | inl h => exact hx h
      | inr h => exact hz h
    have hprod_eq := listProd_eq_of_nodup_subset_len (nzElems.map (x * ·)) nzElems
      hmap_nd hnz_nodup (List.length_map _) hmap_sub
    rw [listProd_map_mul, hnz_len] at hprod_eq
    have hP_nz : listProd nzElems ≠ 0 := listProd_ne_zero nzElems (fun y hy => (hnz_mem_iff y).mp hy)
    have hpow1 : fieldPow x (2 ^ d - 1) = 1 := by
      have h1 : (fieldPow x (2 ^ d - 1) * listProd nzElems) * (listProd nzElems)⁻¹ =
          listProd nzElems * (listProd nzElems)⁻¹ := congrArg (· * (listProd nzElems)⁻¹) hprod_eq
      rw [IsField.mul_assoc, IsField.mul_inv_cancel _ hP_nz, IsField.mul_one] at h1
      exact h1
    have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have h2d : 2 ^ d = (2 ^ d - 1) + 1 := by omega
    rw [← fieldPow_two_pow_eq_frobPow x d, h2d, fieldPow_add, hpow1, IsField.one_mul, fieldPow, fieldPow, IsField.mul_one]

/-- Every polynomial `f` with `deg(f) ≥ 1` (`2 ≤ f.val.length`) has an irreducible factor `p ∣ f`. -/
theorem exists_irreducible_factor :
    ∀ (bound : Nat) (f : F2Poly), f.val.length ≤ bound → 2 ≤ f.val.length →
      ∃ p : F2Poly, IsIrreducible p ∧ pDvd p f
  | 0, f, hle, h2 => by omega
  | bound + 1, f, hle, h2 => by
      by_cases hirr : IsIrreducible f
      · exact ⟨f, hirr, pDvd_refl f⟩
      · have hfact : ∃ a b : F2Poly, f = pMul a b ∧ 2 ≤ a.val.length ∧ 2 ≤ b.val.length :=
          Classical.byContradiction fun hno => by
            apply hirr
            refine ⟨h2, fun a b hab => ?_⟩
            by_cases ha : a.val.length ≤ 1
            · exact Or.inl ha
            · by_cases hb : b.val.length ≤ 1
              · exact Or.inr hb
              · exact absurd ⟨a, b, hab, by omega, by omega⟩ hno
        rcases hfact with ⟨a, b, hab, ha2, hb2⟩
        have ha_nz : a ≠ pZero := f_ne_zero_of_len2 ha2
        have hb_nz : b ≠ pZero := f_ne_zero_of_len2 hb2
        have hlen := pMul_length ha_nz hb_nz
        rw [← hab] at hlen
        rcases exists_irreducible_factor bound a (by omega) ha2 with ⟨p, hpirr, hpa⟩
        exact ⟨p, hpirr, pDvd_trans hpa ⟨b, hab⟩⟩

/-- Quotient ring projection `GF2Mod f → GF2Mod p` when `p ∣ f` (`a ↦ a mod p`). -/
private def projMod {f p : F2Poly} (hp : 2 ≤ p.val.length) (x : GF2Mod f) : GF2Mod p :=
  ⟨pMod x.poly p (f_ne_zero_of_len2 hp), pMod_lt _ _ _⟩

private theorem projMod_gfMul {f p : F2Poly} (hf : 2 ≤ f.val.length) (hp : 2 ≤ p.val.length)
    (hdvd : pDvd p f) (a b : GF2Mod f) :
    projMod hp (gfMul hf a b) = gfMul hp (projMod hp a) (projMod hp b) := by
  apply GF2Mod.ext
  change pMod (pMod (pMul a.poly b.poly) f (f_ne_zero_of_len2 hf)) p (f_ne_zero_of_len2 hp) =
    pMod (pMul (pMod a.poly p (f_ne_zero_of_len2 hp)) (pMod b.poly p (f_ne_zero_of_len2 hp))) p (f_ne_zero_of_len2 hp)
  rw [pMod_pMul_left, pMod_pMul_right]
  rcases hdvd with ⟨q, hq⟩
  have hspec := pDivMod_spec (pMul a.poly b.poly) f (f_ne_zero_of_len2 hf)
  have hpm := pDivMod_spec (pMod (pMul a.poly b.poly) f (f_ne_zero_of_len2 hf)) p (f_ne_zero_of_len2 hp)
  apply (pMod_unique (f_ne_zero_of_len2 hp)
    (q := pAdd (pMul q (pDivMod (pMul a.poly b.poly) f (f_ne_zero_of_len2 hf)).1)
               (pDivMod (pMod (pMul a.poly b.poly) f (f_ne_zero_of_len2 hf)) p (f_ne_zero_of_len2 hp)).1)
    _ hpm.2).symm
  rw [pMul_left_distrib, ← pMul_assoc, ← hq, pAdd_assoc, ← hpm.1]
  exact hspec.1

private theorem projMod_frobPowRing {f p : F2Poly} (hf : 2 ≤ f.val.length) (hp : 2 ≤ p.val.length)
    (hdvd : pDvd p f) (x : GF2Mod f) :
    ∀ k : Nat, projMod hp (gfFrobPowRing f hf k x) = gfFrobPowRing p hp k (projMod hp x)
  | 0 => rfl
  | k + 1 => by
      simp only [gfFrobPowRing]
      rw [projMod_gfMul hf hp hdvd, projMod_frobPowRing hf hp hdvd x k]

private theorem gfFrobPowRing_eq_frobPow (p : F2Poly) (hirr : IsIrreducible p) (x : GF2Mod p) :
    letI : IsCharTwoField (GF2Mod p) := instIsCharTwoFieldGF2Mod p hirr
    ∀ k : Nat, gfFrobPowRing p hirr.1 k x = frobPow k x
  | 0 => rfl
  | k + 1 => by
      letI : IsCharTwoField (GF2Mod p) := instIsCharTwoFieldGF2Mod p hirr
      simp only [gfFrobPowRing, frobPow, frob]
      rw [gfFrobPowRing_eq_frobPow p hirr x k]
      rfl

/-- Every element of `GF2Mod p` is a polynomial in `X mod p`, so if `frobPow m` fixes `X mod p`
    then `frobPow m` fixes EVERY element of `GF2Mod p`! -/
private theorem frobPow_eq_self_of_fix_X (p : F2Poly) (hirr : IsIrreducible p) (m : Nat)
    (hfix : letI : IsCharTwoField (GF2Mod p) := instIsCharTwoFieldGF2Mod p hirr
            frobPow m (⟨pMod pX p (f_ne_zero_of_len2 hirr.1), pMod_lt _ _ _⟩ : GF2Mod p) =
              (⟨pMod pX p (f_ne_zero_of_len2 hirr.1), pMod_lt _ _ _⟩ : GF2Mod p)) :
    letI : IsCharTwoField (GF2Mod p) := instIsCharTwoFieldGF2Mod p hirr
    ∀ y : GF2Mod p, frobPow m y = y := by
  letI : IsCharTwoField (GF2Mod p) := instIsCharTwoFieldGF2Mod p hirr
  let Xbar : GF2Mod p := ⟨pMod pX p (f_ne_zero_of_len2 hirr.1), pMod_lt _ _ _⟩
  have hfix' : frobPow m Xbar = Xbar := hfix
  have hraw : ∀ (cs : List Bool),
      frobPow m (⟨pMod (ofRaw cs) p (f_ne_zero_of_len2 hirr.1), pMod_lt _ _ _⟩ : GF2Mod p) =
        ⟨pMod (ofRaw cs) p (f_ne_zero_of_len2 hirr.1), pMod_lt _ _ _⟩ := by
    intro cs
    induction cs with
    | nil =>
        have hz : (⟨pMod (ofRaw []) p (f_ne_zero_of_len2 hirr.1), pMod_lt _ _ _⟩ : GF2Mod p) = 0 :=
          GF2Mod.ext (pMod_eq_self _ (by simp [ofRaw, trim]; have := hirr.1; omega))
        rw [hz, frobPow_zero]
    | cons b bs ih =>
        have hdecomp : (⟨pMod (ofRaw (b :: bs)) p (f_ne_zero_of_len2 hirr.1), pMod_lt _ _ _⟩ : GF2Mod p) =
            (if b then (1 : GF2Mod p) else 0) +
              Xbar * ⟨pMod (ofRaw bs) p (f_ne_zero_of_len2 hirr.1), pMod_lt _ _ _⟩ := by
          apply GF2Mod.ext
          have hb_poly : (if b = true then (1 : GF2Mod p) else 0).poly = if b = true then pOne else pZero := by
            cases b <;> rfl
          have hadd_poly : ∀ u v : GF2Mod p, (u + v).poly = pAdd u.poly v.poly := fun _ _ => rfl
          have hmul_poly : ∀ u v : GF2Mod p, (u * v).poly = pMod (pMul u.poly v.poly) p (f_ne_zero_of_len2 hirr.1) := fun _ _ => rfl
          rw [hadd_poly, hb_poly, hmul_poly]
          dsimp only [Xbar]
          rw [pMod_pMul_left, pMod_pMul_right]
          have hcons_eq : ofRaw (b :: bs) = pAdd (if b then pOne else pZero) (pMul pX (ofRaw bs)) := by
            apply F2Poly.ext; intro k
            rw [coeff_ofRaw, coeff_pAdd, coeff_pMul]
            cases k with
            | zero =>
                simp only [xorRange, coeff_cons_zero]
                have hx0 : coeff pX.val 0 = false := rfl
                rw [hx0, Bool.false_and, Bool.false_xor, Bool.xor_false]
                cases b <;> rfl
            | succ k' =>
                rw [xorRange_succ_shift, xorRange_succ_shift]
                have hx0 : coeff pX.val 0 = false := rfl
                have hx1 : coeff pX.val 1 = true := rfl
                have htail : xorRange k' (fun i => coeff pX.val (i + 2) && coeff (ofRaw bs).val (k' + 1 - (i + 2))) = false :=
                  xorRange_zero' k' _ (fun i _ => by rw [coeff_eq_false_of_ge pX.val (by simp [pX])]; rfl)
                have hsub : k' + 1 - 1 = k' := by omega
                rw [hx0, hx1, htail, hsub]
                have hb0 : coeff (if b = true then pOne else pZero).val (k' + 1) = false := by
                  cases b <;> simp [pOne, pZero, coeff]
                rw [hb0, Bool.false_and, Bool.false_xor, Bool.false_xor, Bool.xor_false, Bool.true_and,
                    coeff_cons_succ, coeff_ofRaw]
          rw [hcons_eq, pMod_pAdd]
          congr 1
          cases b
          · exact pMod_eq_self _ (by simp [pZero]; have := hirr.1; omega)
          · exact pMod_eq_self _ (by simp [pOne]; have := hirr.1; omega)
        rw [hdecomp, frobPow_add, frobPow_mul, hfix', ih]
        cases b <;> simp [frobPow_zero, frobPow_one]
  intro y
  have hy_eq : (⟨pMod (ofRaw y.poly.val) p (f_ne_zero_of_len2 hirr.1), pMod_lt _ _ _⟩ : GF2Mod p) = y := by
    apply GF2Mod.ext
    change pMod (ofRaw y.poly.val) p (f_ne_zero_of_len2 hirr.1) = y.poly
    have hof : ofRaw y.poly.val = y.poly := by
      apply F2Poly.ext; intro k; rw [coeff_ofRaw]
    rw [hof, pMod_eq_self _ y.lt]
  rw [← hy_eq]
  exact hraw y.poly.val

/-- **Rabin's Prime-Degree Irreducibility Theorem over `𝔽₂[X]` (Pure Lean 4 Core):**
    For ANY polynomial `f ∈ 𝔽₂[X]` of prime degree `m` (`f.val.length = m + 1`, `IsPrimeNat m`),
    if `f(0) = 1`, `f(1) = 1`, and `X^{2^m} ≡ X (mod f)`, then `f` is **IRREDUCIBLE** over `𝔽₂`! -/
theorem rabin_prime_deg_irreducible (f : F2Poly) (m : Nat)
    (hdeg : f.val.length = m + 1) (hprime : IsPrimeNat m)
    (he0 : eval0 f = true) (he1 : eval1 f = true)
    (hfrob : gfFrobPowRing f (by have := hprime.1; omega) m (gfX f (by have := hprime.1; omega)) =
             gfX f (by have := hprime.1; omega)) :
    IsIrreducible f := by
  have hm2 : 2 ≤ m := hprime.1
  have hf2 : 2 ≤ f.val.length := by omega
  have hf3 : 3 ≤ f.val.length := by omega
  rcases exists_irreducible_factor f.val.length f (Nat.le_refl _) hf2 with ⟨p, hpirr, hpdvd⟩
  let d := p.val.length - 1
  have hd_pos : 1 ≤ d := by have := hpirr.1; omega
  have hp_le_f : p.val.length ≤ f.val.length := by
    rcases hpdvd with ⟨q, hq⟩
    have hp_nz : p ≠ pZero := f_ne_zero_of_len2 hpirr.1
    have hq_nz : q ≠ pZero := fun h0 => f_ne_zero_of_len2 hf2 (by rw [hq, h0, pMul_zero])
    have hl := pMul_length hp_nz hq_nz
    rw [← hq] at hl
    have hq_pos : 0 < q.val.length := length_pos_of_ne_nil (fun h => hq_nz (by cases q; subst h; rfl))
    omega
  by_cases hfull : d = m
  · -- `deg(p) = deg(f)` and `p ∣ f ⟹ f = p`, hence `IsIrreducible f`!
    rcases hpdvd with ⟨q, hq⟩
    have hp_nz : p ≠ pZero := f_ne_zero_of_len2 hpirr.1
    have hq_nz : q ≠ pZero := fun h0 => f_ne_zero_of_len2 hf2 (by rw [hq, h0, pMul_zero])
    have hl := pMul_length hp_nz hq_nz
    rw [← hq] at hl
    have hq1 : q.val.length = 1 := by omega
    have hq_one : q = pOne := by
      have hq_ne : q.val ≠ [] := List.ne_nil_of_length_pos (by omega)
      have htop := trim_top_true q.val q.isTrim hq_ne
      apply F2Poly.ext; intro k
      cases k with
      | zero =>
          have h0 : coeff q.val 0 = true := by simpa [hq1] using htop
          exact h0
      | succ k' =>
          rw [coeff_eq_false_of_ge q.val (by omega), coeff_eq_false_of_ge pOne.val (by simp [pOne])]
    rw [hq_one, pMul_one] at hq
    rw [hq]; exact hpirr
  · -- Suppose `d < m`: derive contradiction via `gfMod_frobPow_deg_eq_self` + `linPoly_zero_of_indep_roots`!
    exfalso
    have hd_lt_m : d < m := by omega
    letI : IsCharTwoField (GF2Mod p) := instIsCharTwoFieldGF2Mod p hpirr
    have hfixX : frobPow m (⟨pMod pX p (f_ne_zero_of_len2 hpirr.1), pMod_lt _ _ _⟩ : GF2Mod p) =
        ⟨pMod pX p (f_ne_zero_of_len2 hpirr.1), pMod_lt _ _ _⟩ := by
      have hproj := congrArg (projMod hpirr.1) hfrob
      rw [projMod_frobPowRing hf2 hpirr.1 hpdvd, gfFrobPowRing_eq_frobPow p hpirr] at hproj
      exact hproj
    have hm_fix : ∀ y : GF2Mod p, frobPow m y = y := frobPow_eq_self_of_fix_X p hpirr m hfixX
    have hd_fix : ∀ y : GF2Mod p, frobPow d y = y := gfMod_frobPow_deg_eq_self p hpirr
    let r := m % d
    have hr_fix : ∀ y : GF2Mod p, frobPow r y = y := by
      intro y
      have hdm : m = (m / d) * d + r := by
        have h := Nat.div_add_mod m d
        rw [Nat.mul_comm] at h; exact h.symm
      have h1 := hm_fix y
      rw [hdm, Nat.add_comm, frobPow_add_exp, frobPow_mul_order hd_fix] at h1
      exact h1
    by_cases hr0 : r = 0
    · -- `d ∣ m` with `1 ≤ d < m` and `m` prime ⟹ `d = 1` ⟹ `p = X` or `p = X + 1`, contradicting `f(0) = f(1) = 1`!
      have hd1 : d = 1 := by
        by_cases hd2 : 2 ≤ d
        · exact absurd hr0 (hprime.2 d hd2 hd_lt_m)
        · omega
      have hplen2 : p.val.length = 2 := by omega
      have hp_cases : p = pX ∨ p = pAdd pX pOne := by
        have hp_ne : p.val ≠ [] := List.ne_nil_of_length_pos (by omega)
        have htop : coeff p.val 1 = true := by
          have := trim_top_true p.val p.isTrim hp_ne
          simpa [hplen2] using this
        cases h0 : coeff p.val 0
        · left
          apply F2Poly.ext; intro k
          match k with
          | 0 => exact h0
          | 1 => exact htop
          | k' + 2 => rw [coeff_eq_false_of_ge p.val (by omega), coeff_eq_false_of_ge pX.val (by simp [pX])]
        · right
          apply F2Poly.ext; intro k
          match k with
          | 0 => exact h0
          | 1 => exact htop
          | k' + 2 =>
              rw [coeff_eq_false_of_ge p.val (by omega), coeff_pAdd,
                  coeff_eq_false_of_ge pX.val (by simp [pX]), coeff_eq_false_of_ge pOne.val (by simp [pOne])]
              rfl
      rcases hpdvd with ⟨q, hq⟩
      cases hp_cases with
      | inl hpx =>
          rw [hq, hpx, eval0_pMul] at he0
          exact Bool.noConfusion he0
      | inr hpx1 =>
          rw [hq, hpx1, eval1_pMul] at he1
          exact Bool.noConfusion he1
    · -- `1 ≤ r < d`: `H(y) = y + y^{2^r}` has `deg_q(H) = r` (`H r = 1 ≠ 0`) and vanishes on `r + 1 ≤ d`
      -- linearly independent basis elements `1, X, ..., X^r ∈ GF2Mod p` — contradicting `linPoly_zero_of_indep_roots`!
      have hr_lt : r < d := Nat.mod_lt m (by omega)
      let H : Nat → GF2Mod p := fun k => if k = 0 then 1 else if k = r then 1 else 0
      have hH_deg : HasDegLe H r := by
        intro k hk
        dsimp only [H]
        have h1 : k ≠ 0 := by omega
        have h2 : k ≠ r := by omega
        simp [h1, h2]
      have hH_roots : ∀ i : Fin (r + 1), linEval H r (gfBasis p hpirr.1 (r + 1) (by omega) i) = 0 := by
        intro i
        let x := gfBasis p hpirr.1 (r + 1) (by omega) i
        have hmid_zero : ∀ k : Nat, 1 ≤ k → k < r → linEval H k x = x := by
          intro k hk1 hkr
          induction k with
          | zero => omega
          | succ k' ih =>
              by_cases hk0 : k' = 0
              · subst hk0
                simp only [linEval, H, ↓reduceIte, IsField.one_mul]
                have hne : (1 : Nat) ≠ r := by omega
                simp [hne, zero_mul, IsField.add_zero]
              · simp only [linEval]
                rw [ih (by omega) (by omega)]
                dsimp only [H]
                have h1 : k' + 1 ≠ 0 := by omega
                have h2 : k' + 1 ≠ r := by omega
                simp only [h1, h2, ↓reduceIte, zero_mul, IsField.add_zero]
        have heval : linEval H r x = x + frobPow r x := by
          cases hr_eq : r with
          | zero => omega
          | succ r' =>
              simp only [linEval]
              have htop : H (r' + 1) = 1 := by
                dsimp only [H]; rw [hr_eq]
                have hne0 : r' + 1 ≠ 0 := by omega
                simp only [hne0, ↓reduceIte]
              rw [htop, IsField.one_mul]
              congr 1
              cases r' with
              | zero => simp [linEval, H, IsField.one_mul]
              | succ r'' => exact hmid_zero (r'' + 1) (by omega) (by omega)
        rw [heval, hr_fix x, IsCharTwoField.char_two]
      have hH_zero := linPoly_zero_of_indep_roots r H (gfBasis p hpirr.1 (r + 1) (by omega))
        hH_deg (gfBasis_f2LinIndep p hpirr (r + 1) (by omega)) hH_roots r
      dsimp only [H] at hH_zero
      simp only [hr0, ↓reduceIte] at hH_zero
      exact IsField.zero_ne_one hH_zero.symm

/-! ## Part 5: Connecting `Bridge4FrobOrder` → Concrete Irreducible `GF(2^{31})`, `GF(2^{151})`, `GF(2^{173})` -/

/-- Trinomial `X^m + X^3 + 1` (`RED = 0x9`, used for `GF(2^{31})` and `GF(2^{151})`). -/
def polyTrinomial0x9 (m : Nat) : F2Poly :=
  pAdd (pAdd (pPowX m) (pPowX 3)) pOne

/-- Pentanomial `X^{173} + X^8 + X^5 + X^2 + 1` (`RED = 0x125`, used for `GF(2^{173})`). -/
def polyF173 : F2Poly :=
  pAdd (pAdd (pAdd (pAdd (pPowX 173) (pPowX 8)) (pPowX 5)) (pPowX 2)) pOne

def polyF31 : F2Poly := polyTrinomial0x9 31
def polyF151 : F2Poly := polyTrinomial0x9 151

/-- Small concrete test field `GF(2^5) = 𝔽₂[X] / (X^5 + X^2 + 1)` (`[5, 2], t = 1` computable stress test). -/
def polyF5 : F2Poly := pAdd (pAdd (pPowX 5) (pPowX 2)) pOne

private theorem polyTrinomial0x9_length {m : Nat} (hm : 4 ≤ m) :
    (polyTrinomial0x9 m).val.length = m + 1 := by
  have hcoeff : ∀ k, coeff (polyTrinomial0x9 m).val k = xor (xor (decide (k = m)) (decide (k = 3))) (decide (k = 0)) := by
    intro k
    unfold polyTrinomial0x9
    rw [coeff_pAdd, coeff_pAdd, coeff_pPowX, coeff_pPowX]
    congr 1
    cases k with | zero => rfl | succ k' => simp [pOne, coeff]
  have hle : (polyTrinomial0x9 m).val.length ≤ m + 1 := by
    apply trim_length_le_of_coeff_false (polyTrinomial0x9 m).isTrim (m + 1)
    intro k hk; rw [hcoeff k]; simp [show k ≠ m by omega, show k ≠ 3 by omega, show k ≠ 0 by omega]
  have hge : m + 1 ≤ (polyTrinomial0x9 m).val.length := by
    by_cases h : m + 1 ≤ (polyTrinomial0x9 m).val.length
    · exact h
    · exfalso
      have hf := coeff_eq_false_of_ge (polyTrinomial0x9 m).val (k := m) (by omega)
      rw [hcoeff m] at hf
      simp [show m ≠ 3 by omega, show m ≠ 0 by omega] at hf
  omega

private theorem polyF173_length : polyF173.val.length = 174 := by
  have hcoeff : ∀ k, coeff polyF173.val k =
      xor (xor (xor (xor (decide (k = 173)) (decide (k = 8))) (decide (k = 5))) (decide (k = 2))) (decide (k = 0)) := by
    intro k
    unfold polyF173
    rw [coeff_pAdd, coeff_pAdd, coeff_pAdd, coeff_pAdd, coeff_pPowX, coeff_pPowX, coeff_pPowX, coeff_pPowX]
    congr 1
    cases k with | zero => rfl | succ k' => simp [pOne, coeff]
  have hle : polyF173.val.length ≤ 174 := by
    apply trim_length_le_of_coeff_false polyF173.isTrim 174
    intro k hk; rw [hcoeff k]
    simp [show k ≠ 173 by omega, show k ≠ 8 by omega, show k ≠ 5 by omega, show k ≠ 2 by omega, show k ≠ 0 by omega]
  have hge : 174 ≤ polyF173.val.length := by
    by_cases h : 174 ≤ polyF173.val.length
    · exact h
    · exfalso
      have hf := coeff_eq_false_of_ge polyF173.val (k := 173) (by omega)
      rw [hcoeff 173] at hf; simp at hf
  omega

private theorem coeff_take (m : Nat) (xs : List Bool) (k : Nat) :
    coeff (xs.take m) k = if k < m then coeff xs k else false := by
  induction m generalizing xs k with
  | zero => simp [coeff]
  | succ m' ih =>
      cases xs with
      | nil => simp [coeff]
      | cons x xs' =>
          cases k with
          | zero => simp [coeff]
          | succ k' =>
              simp only [List.take_succ_cons, coeff_cons_succ, ih xs' k']
              by_cases h : k' < m'
              · simp [h, show k' + 1 < m' + 1 by omega]
              · simp [h, show ¬ k' + 1 < m' + 1 by omega]

private theorem coeff_drop (m : Nat) (xs : List Bool) (k : Nat) :
    coeff (xs.drop m) k = coeff xs (m + k) := by
  induction m generalizing xs with
  | zero => simp [coeff]
  | succ m' ih =>
      cases xs with
      | nil => simp [coeff]
      | cons x xs' =>
          simp only [List.drop_succ_cons, ih xs', show m' + 1 + k = (m' + k) + 1 by omega, coeff_cons_succ]

private theorem list_split_pAdd (m : Nat) (xs : List Bool) :
    ofRaw xs = pAdd (ofRaw (xs.take m)) (pShiftX m (ofRaw (xs.drop m))) := by
  apply F2Poly.ext; intro k
  rw [coeff_ofRaw, coeff_pAdd, coeff_ofRaw, coeff_take, coeff_pShiftX, coeff_ofRaw, coeff_drop]
  by_cases h : k < m
  · have h2 : ¬ m ≤ k := by omega
    simp [h, h2]
  · have h2 : m ≤ k := by omega
    have heq : m + (k - m) = k := by omega
    simp [h, h2, heq]

private theorem red0x9Once_mod_eq {m : Nat} (hm : 4 ≤ m) (xs : List Bool) :
    let f := polyTrinomial0x9 m
    have hf : f ≠ pZero := f_ne_zero_of_len2 (by rw [polyTrinomial0x9_length hm]; omega)
    pMod (ofRaw (red0x9Once m xs)) f hf = pMod (ofRaw xs) f hf := by
  intro f hf
  have hred_eq : ofRaw (red0x9Once m xs) =
      pAdd (ofRaw xs) (pMul f (ofRaw (xs.drop m))) := by
    have hsp := list_split_pAdd m xs
    rw [hsp]
    apply F2Poly.ext; intro k
    unfold red0x9Once f polyTrinomial0x9
    rw [coeff_ofRaw, coeff_xorList, coeff_xorList, coeff_pAdd, coeff_pAdd,
        pMul_right_distrib, pMul_right_distrib, coeff_pAdd, coeff_pAdd,
        ← pShiftX_eq_pMul_pPowX m, ← pShiftX_eq_pMul_pPowX 3, one_pMul,
        coeff_ofRaw, coeff_pShiftX, coeff_pShiftX, coeff_ofRaw]
    have h3 : coeff (false :: false :: false :: xs.drop m) k =
        if 3 ≤ k then coeff (xs.drop m) (k - 3) else false := by
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | k' + 3 => simp [coeff_cons_succ]
    rw [h3]
    simp only [coeff_ofRaw]
    generalize coeff (xs.take m) k = a
    generalize coeff (xs.drop m) k = b
    generalize (if 3 ≤ k then coeff (xs.drop m) (k - 3) else false) = c
    generalize (if m ≤ k then coeff (xs.drop m) (k - m) else false) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [hred_eq, pMod_pAdd]
  have hzero : pMod (pMul f (ofRaw (xs.drop m))) f hf = pZero :=
    pMod_unique hf (by rw [pAdd_zero]) (by simp [pZero]; rw [polyTrinomial0x9_length hm]; omega)
  rw [hzero, pAdd_zero]

private theorem red0x9Once_coeff_hi (m : Nat) (xs : List Bool) (L : Nat)
    (hxs : ∀ k, L ≤ k → coeff xs k = false) (k : Nat) (hk : max m (L - m + 3) ≤ k) :
    coeff (red0x9Once m xs) k = false := by
  unfold red0x9Once
  rw [coeff_xorList, coeff_xorList, coeff_take, coeff_drop]
  have h1 : ¬ k < m := by omega
  have h2 : L ≤ m + k := by omega
  have h3 : coeff (false :: false :: false :: xs.drop m) k = false := by
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | k' + 3 =>
        simp only [coeff_cons_succ, coeff_drop]
        exact hxs (m + k') (by omega)
  simp [h1, hxs (m + k) h2, h3]

private theorem spreadList_coeff_hi : ∀ (xs : List Bool) (k : Nat),
    2 * xs.length ≤ k → coeff (spreadList xs) k = false
  | [], _, _ => rfl
  | [_], 0, h => by simp at h
  | [_], 1, h => by simp at h
  | [_], k + 2, _ => rfl
  | _ :: y :: ys, 0, h => by simp at h
  | _ :: y :: ys, 1, h => by simp at h; omega
  | _ :: y :: ys, k + 2, h => by
      simp only [spreadList, coeff_cons_succ]
      exact spreadList_coeff_hi (y :: ys) k (by simp at h ⊢; omega)

private theorem sqMod0x9_eq_gfSqRing {m : Nat} (hm : 6 ≤ m) (xs : List Bool) (hlen : xs.length ≤ m) :
    let f := polyTrinomial0x9 m
    have hf2 : 2 ≤ f.val.length := by rw [polyTrinomial0x9_length (by omega)]; omega
    have hlt : (ofRaw xs).val.length < f.val.length := by
      have htr : (ofRaw xs).val.length ≤ xs.length := trim_length_le xs
      rw [polyTrinomial0x9_length (by omega)]; omega
    have hlt2 : (ofRaw (sqMod0x9 m xs)).val.length < f.val.length := by
      have htr : (ofRaw (sqMod0x9 m xs)).val.length ≤ (sqMod0x9 m xs).length := trim_length_le (sqMod0x9 m xs)
      have htk : (sqMod0x9 m xs).length ≤ m := List.length_take_le _ _
      rw [polyTrinomial0x9_length (by omega)]; omega
    (⟨ofRaw (sqMod0x9 m xs), hlt2⟩ : GF2Mod f) =
      gfMul hf2 ⟨ofRaw xs, hlt⟩ ⟨ofRaw xs, hlt⟩ := by
  intro f hf2 hlt hlt2
  apply GF2Mod.ext
  change ofRaw (sqMod0x9 m xs) = pMod (pMul (ofRaw xs) (ofRaw xs)) f (f_ne_zero_of_len2 hf2)
  rw [pMul_self_eq_spread]
  have hf_nz : f ≠ pZero := f_ne_zero_of_len2 hf2
  have hsp_hi : ∀ k, 2 * m ≤ k → coeff (spreadList xs) k = false :=
    fun k hk => spreadList_coeff_hi xs k (by omega)
  have hr1_hi : ∀ k, m + 3 ≤ k → coeff (red0x9Once m (spreadList xs)) k = false :=
    fun k hk => red0x9Once_coeff_hi m (spreadList xs) (2 * m) hsp_hi k (by omega)
  have hr2_hi : ∀ k, m ≤ k → coeff (red0x9Once m (red0x9Once m (spreadList xs))) k = false :=
    fun k hk => red0x9Once_coeff_hi m _ (m + 3) hr1_hi k (by omega)
  have htake_eq : ofRaw (sqMod0x9 m xs) = ofRaw (red0x9Once m (red0x9Once m (spreadList xs))) := by
    apply F2Poly.ext; intro k
    unfold sqMod0x9
    rw [coeff_ofRaw, coeff_ofRaw, coeff_take]
    by_cases hk : k < m
    · simp [hk]
    · simp [hk, hr2_hi k (by omega)]
  have hred2_lt : (ofRaw (red0x9Once m (red0x9Once m (spreadList xs)))).val.length < f.val.length := by
    have hle := trim_length_le_of_coeff_false (ofRaw (red0x9Once m (red0x9Once m (spreadList xs)))).isTrim m
      (fun k hk => by rw [coeff_ofRaw]; exact hr2_hi k hk)
    rw [polyTrinomial0x9_length (by omega)]; omega
  rw [htake_eq, ← pMod_eq_self hf_nz hred2_lt, red0x9Once_mod_eq (by omega), red0x9Once_mod_eq (by omega)]

private theorem iterSq_sqMod0x9_eq_frobPowRing {m : Nat} (hm : 6 ≤ m) :
    ∀ (k : Nat) (xs : List Bool) (hlen : xs.length ≤ m),
      let f := polyTrinomial0x9 m
      have hf2 : 2 ≤ f.val.length := by rw [polyTrinomial0x9_length (by omega)]; omega
      have hlt : (ofRaw xs).val.length < f.val.length := by
        have htr : (ofRaw xs).val.length ≤ xs.length := trim_length_le xs
        rw [polyTrinomial0x9_length (by omega)]; omega
      (gfFrobPowRing f hf2 k ⟨ofRaw xs, hlt⟩).poly = ofRaw (iterSq (sqMod0x9 m) k xs)
  | 0, xs, _ => rfl
  | k + 1, xs, hlen => by
      intro f hf2 hlt
      have hstep_len : (sqMod0x9 m xs).length ≤ m := List.length_take_le _ _
      have hcomm : ∀ (n : Nat) (y : GF2Mod f),
          gfFrobPowRing f hf2 (n + 1) y = gfFrobPowRing f hf2 n (gfMul hf2 y y) := by
        intro n y
        induction n with
        | zero => rfl
        | succ n' ihn =>
            change gfMul hf2 (gfFrobPowRing f hf2 (n' + 1) y) (gfFrobPowRing f hf2 (n' + 1) y) =
              gfMul hf2 (gfFrobPowRing f hf2 n' (gfMul hf2 y y)) (gfFrobPowRing f hf2 n' (gfMul hf2 y y))
            rw [ihn]
      rw [hcomm k ⟨ofRaw xs, hlt⟩, ← sqMod0x9_eq_gfSqRing hm xs hlen]
      exact iterSq_sqMod0x9_eq_frobPowRing hm k (sqMod0x9 m xs) hstep_len

private theorem red173Once_mod_eq (xs : List Bool) :
    have hf : polyF173 ≠ pZero := f_ne_zero_of_len2 (by rw [polyF173_length]; decide)
    pMod (ofRaw (red173Once xs)) polyF173 hf = pMod (ofRaw xs) polyF173 hf := by
  intro hf
  have hred_eq : ofRaw (red173Once xs) = pAdd (ofRaw xs) (pMul polyF173 (ofRaw (xs.drop 173))) := by
    rw [list_split_pAdd 173 xs]
    apply F2Poly.ext; intro k
    unfold red173Once polyF173
    rw [coeff_ofRaw, coeff_xorList, coeff_xorList, coeff_xorList, coeff_xorList,
        coeff_pAdd, coeff_pAdd,
        pMul_right_distrib, pMul_right_distrib, pMul_right_distrib, pMul_right_distrib,
        coeff_pAdd, coeff_pAdd, coeff_pAdd, coeff_pAdd,
        ← pShiftX_eq_pMul_pPowX 173, ← pShiftX_eq_pMul_pPowX 8, ← pShiftX_eq_pMul_pPowX 5,
        ← pShiftX_eq_pMul_pPowX 2, one_pMul,
        coeff_ofRaw, coeff_pShiftX, coeff_pShiftX, coeff_pShiftX, coeff_pShiftX, coeff_ofRaw]
    have h2 : coeff (false :: false :: xs.drop 173) k = if 2 ≤ k then coeff (xs.drop 173) (k - 2) else false := by
      match k with | 0 => rfl | 1 => rfl | k' + 2 => simp [coeff_cons_succ]
    have h5 : coeff (false :: false :: false :: false :: false :: xs.drop 173) k =
        if 5 ≤ k then coeff (xs.drop 173) (k - 5) else false := by
      match k with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | k' + 5 => simp [coeff_cons_succ]
    have h8 : coeff (false :: false :: false :: false :: false :: false :: false :: false :: xs.drop 173) k =
        if 8 ≤ k then coeff (xs.drop 173) (k - 8) else false := by
      match k with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
      | k' + 8 => simp [coeff_cons_succ]
    rw [h2, h5, h8]
    simp only [coeff_ofRaw]
    generalize coeff (xs.take 173) k = a
    generalize coeff (xs.drop 173) k = b
    generalize (if 2 ≤ k then coeff (xs.drop 173) (k - 2) else false) = c2
    generalize (if 5 ≤ k then coeff (xs.drop 173) (k - 5) else false) = c5
    generalize (if 8 ≤ k then coeff (xs.drop 173) (k - 8) else false) = c8
    generalize (if 173 ≤ k then coeff (xs.drop 173) (k - 173) else false) = d
    cases a <;> cases b <;> cases c2 <;> cases c5 <;> cases c8 <;> cases d <;> rfl
  rw [hred_eq, pMod_pAdd]
  have hzero : pMod (pMul polyF173 (ofRaw (xs.drop 173))) polyF173 hf = pZero :=
    pMod_unique hf (by rw [pAdd_zero]) (by simp [pZero]; rw [polyF173_length]; decide)
  rw [hzero, pAdd_zero]

private theorem red173Once_coeff_hi (xs : List Bool) (L : Nat)
    (hxs : ∀ k, L ≤ k → coeff xs k = false) (k : Nat) (hk : max 173 (L - 173 + 8) ≤ k) :
    coeff (red173Once xs) k = false := by
  unfold red173Once
  rw [coeff_xorList, coeff_xorList, coeff_xorList, coeff_xorList, coeff_take, coeff_drop]
  have h1 : ¬ k < 173 := by omega
  have h2 : coeff (false :: false :: xs.drop 173) k = false := by
    match k with | 0 => rfl | 1 => rfl | k' + 2 => simp only [coeff_cons_succ, coeff_drop]; exact hxs _ (by omega)
  have h5 : coeff (false :: false :: false :: false :: false :: xs.drop 173) k = false := by
    match k with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
    | k' + 5 => simp only [coeff_cons_succ, coeff_drop]; exact hxs _ (by omega)
  have h8 : coeff (false :: false :: false :: false :: false :: false :: false :: false :: xs.drop 173) k = false := by
    match k with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
    | k' + 8 => simp only [coeff_cons_succ, coeff_drop]; exact hxs _ (by omega)
  simp [h1, hxs (173 + k) (by omega), h2, h5, h8]

private theorem sqMod173_eq_gfSqRing (xs : List Bool) (hlen : xs.length ≤ 173) :
    have hf2 : 2 ≤ polyF173.val.length := by rw [polyF173_length]; decide
    have hlt : (ofRaw xs).val.length < polyF173.val.length := by
      have htr : (ofRaw xs).val.length ≤ xs.length := trim_length_le xs
      rw [polyF173_length]; omega
    have hlt2 : (ofRaw (sqMod173 xs)).val.length < polyF173.val.length := by
      have htr : (ofRaw (sqMod173 xs)).val.length ≤ (sqMod173 xs).length := trim_length_le (sqMod173 xs)
      have htk : (sqMod173 xs).length ≤ 173 := List.length_take_le _ _
      rw [polyF173_length]; omega
    (⟨ofRaw (sqMod173 xs), hlt2⟩ : GF2Mod polyF173) =
      gfMul hf2 ⟨ofRaw xs, hlt⟩ ⟨ofRaw xs, hlt⟩ := by
  intro hf2 hlt hlt2
  apply GF2Mod.ext
  change ofRaw (sqMod173 xs) = pMod (pMul (ofRaw xs) (ofRaw xs)) polyF173 (f_ne_zero_of_len2 hf2)
  rw [pMul_self_eq_spread]
  have hf_nz : polyF173 ≠ pZero := f_ne_zero_of_len2 hf2
  have hsp_hi : ∀ k, 346 ≤ k → coeff (spreadList xs) k = false :=
    fun k hk => spreadList_coeff_hi xs k (by omega)
  have hr1_hi : ∀ k, 181 ≤ k → coeff (red173Once (spreadList xs)) k = false :=
    fun k hk => red173Once_coeff_hi (spreadList xs) 346 hsp_hi k (by omega)
  have hr2_hi : ∀ k, 173 ≤ k → coeff (red173Once (red173Once (spreadList xs))) k = false :=
    fun k hk => red173Once_coeff_hi _ 181 hr1_hi k (by omega)
  have htake_eq : ofRaw (sqMod173 xs) = ofRaw (red173Once (red173Once (spreadList xs))) := by
    apply F2Poly.ext; intro k
    unfold sqMod173
    rw [coeff_ofRaw, coeff_ofRaw, coeff_take]
    by_cases hk : k < 173
    · simp [hk]
    · simp [hk, hr2_hi k (by omega)]
  have hred2_lt : (ofRaw (red173Once (red173Once (spreadList xs)))).val.length < polyF173.val.length := by
    have hle := trim_length_le_of_coeff_false (ofRaw (red173Once (red173Once (spreadList xs)))).isTrim 173
      (fun k hk => by rw [coeff_ofRaw]; exact hr2_hi k hk)
    rw [polyF173_length]; omega
  rw [htake_eq, ← pMod_eq_self hf_nz hred2_lt, red173Once_mod_eq, red173Once_mod_eq]

private theorem iterSq_sqMod173_eq_frobPowRing :
    ∀ (k : Nat) (xs : List Bool) (hlen : xs.length ≤ 173),
      have hf2 : 2 ≤ polyF173.val.length := by rw [polyF173_length]; decide
      have hlt : (ofRaw xs).val.length < polyF173.val.length := by
        have htr : (ofRaw xs).val.length ≤ xs.length := trim_length_le xs
        rw [polyF173_length]; omega
      (gfFrobPowRing polyF173 hf2 k ⟨ofRaw xs, hlt⟩).poly = ofRaw (iterSq sqMod173 k xs)
  | 0, xs, _ => rfl
  | k + 1, xs, hlen => by
      intro hf2 hlt
      have hstep_len : (sqMod173 xs).length ≤ 173 := List.length_take_le _ _
      have hcomm : ∀ (n : Nat) (y : GF2Mod polyF173),
          gfFrobPowRing polyF173 hf2 (n + 1) y = gfFrobPowRing polyF173 hf2 n (gfMul hf2 y y) := by
        intro n y
        induction n with
        | zero => rfl
        | succ n' ihn =>
            change gfMul hf2 (gfFrobPowRing polyF173 hf2 (n' + 1) y) (gfFrobPowRing polyF173 hf2 (n' + 1) y) =
              gfMul hf2 (gfFrobPowRing polyF173 hf2 n' (gfMul hf2 y y)) (gfFrobPowRing polyF173 hf2 n' (gfMul hf2 y y))
            rw [ihn]
      rw [hcomm k ⟨ofRaw xs, hlt⟩, ← sqMod173_eq_gfSqRing xs hlen]
      exact iterSq_sqMod173_eq_frobPowRing k (sqMod173 xs) hstep_len

private theorem isPrimeNat_of_isPrimeBool {m : Nat} (h : isPrimeBool m = true) : IsPrimeNat m := by
  unfold isPrimeBool at h
  have h2 : 2 ≤ m := by
    cases hb : Nat.ble 2 m
    · rw [hb] at h; simp at h
    · exact Nat.le_of_ble_eq_true hb
  have hchk : checkNoDivisorsAux m 2 (m - 2) = true := by
    cases hb : Nat.ble 2 m
    · rw [hb] at h; simp at h
    · rw [hb] at h; simpa using h
  have haux : ∀ (k d : Nat), checkNoDivisorsAux m d k = true →
      ∀ x, d ≤ x → x < d + k → m % x ≠ 0 := by
    intro k
    induction k with
    | zero => intro d _ x h1 h2; omega
    | succ k' ih =>
        intro d hc x h1 h2
        unfold checkNoDivisorsAux at hc
        cases hne : (m % d != 0)
        · rw [hne] at hc; simp at hc
        · rw [hne] at hc
          by_cases hx : x = d
          · subst hx; simpa using hne
          · exact ih (d + 1) (by simpa using hc) x (by omega) (by omega)
  exact ⟨h2, fun d hd1 hd2 => haux (m - 2) 2 hchk d hd1 (by omega)⟩

private theorem ofRaw_polyX {m : Nat} : ofRaw (polyX m) = pX := by
  apply F2Poly.ext; intro k
  unfold polyX
  rw [coeff_ofRaw]
  match k with
  | 0 => rfl
  | 1 => rfl
  | k' + 2 =>
      rw [coeff_cons_succ, coeff_cons_succ, coeff_replicate_false,
          coeff_eq_false_of_ge pX.val (by simp [pX])]

private theorem eval1_pAdd (a b : F2Poly) : eval1 (pAdd a b) = xor (eval1 a) (eval1 b) := by
  unfold eval1 pAdd ofRaw
  rw [rawEval1_trim, rawEval1_xorList]

private theorem eval1_pPowX (n : Nat) : eval1 (pPowX n) = true := by
  unfold eval1 pPowX ofRaw
  rw [rawEval1_trim]
  induction n with
  | zero => rfl
  | succ n' ih => simp [List.replicate_succ, rawEval1, ih]

private theorem eval0_polyTrinomial0x9 {m : Nat} (hm : 4 ≤ m) : eval0 (polyTrinomial0x9 m) = true := by
  unfold eval0 polyTrinomial0x9
  rw [coeff_pAdd, coeff_pAdd, coeff_pPowX, coeff_pPowX]
  simp [show (0 : Nat) ≠ m by omega, pOne, coeff]

private theorem eval1_polyTrinomial0x9 (m : Nat) : eval1 (polyTrinomial0x9 m) = true := by
  unfold polyTrinomial0x9
  rw [eval1_pAdd, eval1_pAdd, eval1_pPowX, eval1_pPowX]
  rfl

private theorem eval0_polyF173 : eval0 polyF173 = true := by
  unfold eval0 polyF173
  rw [coeff_pAdd, coeff_pAdd, coeff_pAdd, coeff_pAdd,
      coeff_pPowX, coeff_pPowX, coeff_pPowX, coeff_pPowX]
  rfl

private theorem eval1_polyF173 : eval1 polyF173 = true := by
  unfold polyF173
  rw [eval1_pAdd, eval1_pAdd, eval1_pAdd, eval1_pAdd,
      eval1_pPowX, eval1_pPowX, eval1_pPowX, eval1_pPowX]
  rfl

private theorem polyF31_length : polyF31.val.length = 32 := polyTrinomial0x9_length (by decide)
private theorem polyF151_length : polyF151.val.length = 152 := polyTrinomial0x9_length (by decide)

/-- **Kernel-Certified Irreducibility of `X^{31} + X^3 + 1` (`0x9`, `GF(2^{31})`).** -/
theorem polyF31_irreducible : IsIrreducible polyF31 := by
  have hp31 : IsPrimeNat 31 := isPrimeNat_of_isPrimeBool (by decide)
  have hlen : polyF31.val.length = 32 := polyF31_length
  have he0 : eval0 polyF31 = true := eval0_polyTrinomial0x9 (by decide)
  have he1 : eval1 polyF31 = true := eval1_polyTrinomial0x9 31
  apply rabin_prime_deg_irreducible polyF31 31 hlen hp31 he0 he1
  apply GF2Mod.ext
  have hpx_len : (polyX 31).length ≤ 31 := by simp [polyX]
  have hX_eq : (⟨ofRaw (polyX 31), by rw [ofRaw_polyX, hlen]; decide⟩ : GF2Mod polyF31) =
      gfX polyF31 (by rw [hlen]; decide) := GF2Mod.ext ofRaw_polyX
  rw [← hX_eq]
  have hiter := iterSq_sqMod0x9_eq_frobPowRing (m := 31) (by decide) 31 (polyX 31) hpx_len
  change (gfFrobPowRing (polyTrinomial0x9 31) _ 31 ⟨ofRaw (polyX 31), _⟩).poly = ofRaw (polyX 31)
  rw [hiter, gf2_31_frobenius_order_verified.1]

/-- **Kernel-Certified Irreducibility of `X^{151} + X^3 + 1` (`0x9`, `GF(2^{151})`).** -/
theorem polyF151_irreducible : IsIrreducible polyF151 := by
  have hp151 : IsPrimeNat 151 := isPrimeNat_of_isPrimeBool (by decide)
  have hlen : polyF151.val.length = 152 := polyF151_length
  have he0 : eval0 polyF151 = true := eval0_polyTrinomial0x9 (by decide)
  have he1 : eval1 polyF151 = true := eval1_polyTrinomial0x9 151
  apply rabin_prime_deg_irreducible polyF151 151 hlen hp151 he0 he1
  apply GF2Mod.ext
  have hpx_len : (polyX 151).length ≤ 151 := by simp [polyX]
  have hX_eq : (⟨ofRaw (polyX 151), by rw [ofRaw_polyX, hlen]; decide⟩ : GF2Mod polyF151) =
      gfX polyF151 (by rw [hlen]; decide) := GF2Mod.ext ofRaw_polyX
  rw [← hX_eq]
  have hiter := iterSq_sqMod0x9_eq_frobPowRing (m := 151) (by decide) 151 (polyX 151) hpx_len
  change (gfFrobPowRing (polyTrinomial0x9 151) _ 151 ⟨ofRaw (polyX 151), _⟩).poly = ofRaw (polyX 151)
  rw [hiter, gf2_151_frobenius_order_verified.1]

/-- **Kernel-Certified Irreducibility of `X^{173} + X^8 + X^5 + X^2 + 1` (`0x125`, `GF(2^{173})`).** -/
theorem polyF173_irreducible : IsIrreducible polyF173 := by
  have hp173 : IsPrimeNat 173 := isPrimeNat_of_isPrimeBool (by decide)
  have hlen : polyF173.val.length = 174 := polyF173_length
  have he0 : eval0 polyF173 = true := eval0_polyF173
  have he1 : eval1 polyF173 = true := eval1_polyF173
  apply rabin_prime_deg_irreducible polyF173 173 hlen hp173 he0 he1
  apply GF2Mod.ext
  have hpx_len : (polyX 173).length ≤ 173 := by
    unfold polyX; simp only [List.length_cons, List.length_replicate]; decide
  have hX_eq : (⟨ofRaw (polyX 173), by rw [ofRaw_polyX, hlen]; decide⟩ : GF2Mod polyF173) =
      gfX polyF173 (by rw [hlen]; decide) := GF2Mod.ext ofRaw_polyX
  rw [← hX_eq]
  have hiter := iterSq_sqMod173_eq_frobPowRing 173 (polyX 173) hpx_len
  change (gfFrobPowRing polyF173 _ 173 ⟨ofRaw (polyX 173), _⟩).poly = ofRaw (polyX 173)
  rw [hiter, gf2_173_frobenius_order_verified.1]

/-- **Kernel-Certified Irreducibility of `X^5 + X^2 + 1` (`GF(2^5)` for computable stress testing).** -/
theorem polyF5_irreducible : IsIrreducible polyF5 := by
  have hp5 : IsPrimeNat 5 := isPrimeNat_of_isPrimeBool (by decide)
  have hlen : polyF5.val.length = 6 := by decide
  have he0 : eval0 polyF5 = true := by decide
  have he1 : eval1 polyF5 = true := by decide
  have hfrob : gfFrobPowRing polyF5 (by decide) 5 (gfX polyF5 (by decide)) =
      gfX polyF5 (by decide) := by decide
  exact rabin_prime_deg_irreducible polyF5 5 hlen hp5 he0 he1 hfrob

/-! ## Part 6: Concrete Production Field Types & End-to-End Instantiation of Bridge 4! -/

abbrev GF2_31 := GF2Mod polyF31
abbrev GF2_151 := GF2Mod polyF151
abbrev GF2_173 := GF2Mod polyF173
abbrev GF2_5 := GF2Mod polyF5

instance instIsCharTwoFieldGF2_31 : IsCharTwoField GF2_31 :=
  instIsCharTwoFieldGF2Mod polyF31 polyF31_irreducible

instance instIsCharTwoFieldGF2_151 : IsCharTwoField GF2_151 :=
  instIsCharTwoFieldGF2Mod polyF151 polyF151_irreducible

instance instIsCharTwoFieldGF2_173 : IsCharTwoField GF2_173 :=
  instIsCharTwoFieldGF2Mod polyF173 polyF173_irreducible

instance instIsCharTwoFieldGF2_5 : IsCharTwoField GF2_5 :=
  instIsCharTwoFieldGF2Mod polyF5 polyF5_irreducible

theorem gf2_31_frob_order : ∀ x : GF2_31, frobPow 31 x = x := by
  have h := gfMod_frobPow_deg_eq_self polyF31 polyF31_irreducible
  have hlen : polyF31.val.length - 1 = 31 := by rw [polyF31_length]
  rw [hlen] at h; exact h

theorem gf2_151_frob_order : ∀ x : GF2_151, frobPow 151 x = x := by
  have h := gfMod_frobPow_deg_eq_self polyF151 polyF151_irreducible
  have hlen : polyF151.val.length - 1 = 151 := by rw [polyF151_length]
  rw [hlen] at h; exact h

theorem gf2_173_frob_order : ∀ x : GF2_173, frobPow 173 x = x := by
  have h := gfMod_frobPow_deg_eq_self polyF173 polyF173_irreducible
  have hlen : polyF173.val.length - 1 = 173 := by rw [polyF173_length]
  rw [hlen] at h; exact h

theorem gf2_5_frob_order : ∀ x : GF2_5, frobPow 5 x = x := by
  have h := gfMod_frobPow_deg_eq_self polyF5 polyF5_irreducible
  have hlen : polyF5.val.length - 1 = 5 := by decide
  rw [hlen] at h; exact h

/-- Concrete canonical evaluation basis `g_i = X^i` for `[150, 2]` in `GF(2^{151})/0x9`. -/
def gBasis150 : Fin 150 → GF2_151 :=
  gfBasis polyF151 polyF151_irreducible.1 150 (by rw [polyF151_length]; decide)

/-- Concrete canonical evaluation basis `g_i = X^i` for `[168, 2]` in `GF(2^{173})/0x125`. -/
def gBasis168 : Fin 168 → GF2_173 :=
  gfBasis polyF173 polyF173_irreducible.1 168 (by rw [polyF173_length]; decide)

/-- Concrete canonical evaluation basis `g_i = X^i` for `[30, 9]` in `GF(2^{31})/0x9`. -/
def gBasis30 : Fin 30 → GF2_31 :=
  gfBasis polyF31 polyF31_irreducible.1 30 (by rw [polyF31_length]; decide)

/-- **CONCRETE PRODUCTION INSTANTIATION 1 (`GF(2^{151})/0x9`, `[150, 2], t = 74` + `Aliquot-v6-Dual-Cat1`):**
    Discharges EVERY abstract hypothesis of Bridge 4 directly on the actual concrete field
    `GF2_151 = 𝔽₂[X] / (X^{151} + X^3 + 1)` with canonical basis `g_i = X^i`:
    1. `GabidulinCode gBasis150 2` satisfies `AliquotZeroDFR.IsMRDCode 150 2`;
    2. BOTH the mathematical decoder `klDecode` AND the finite-window bit-sliced tracked-`u`
       decoder `klTruncDecode` recover ANY message `M` (`HasDegLe M 1`) under ANY rank-`≤ 74` error
       with **exact `DFR = 0`**;
    3. `Aliquot-v6-Dual-Cat1` `K = 1 ↪ [150, 2]` subcode decoding recovers `(m₀, 0)` identically! -/
theorem gf2_151_gabidulin_150_2_concrete_mrd_bridge
    (M : Nat → GF2_151) (hM : HasDegLe M 1)
    (e : Fin 150 → GF2_151) (he : HasRankAtMost 74 e) :
    IsMRDCode 150 2 (GabidulinCode gBasis150 2) ∧
    (∀ idx : Nat, klDecode 151 2 gBasis150 (fun i => gabidulinEncode gBasis150 2 M i + e i) idx = M idx) ∧
    (∀ idx : Nat, klTruncDecode 151 2 gBasis150 (fun i => gabidulinEncode gBasis150 2 M i + e i) idx = M idx) ∧
    (∀ (m₀ : GF2_151),
      let M1 : Nat → GF2_151 := fun k => if k = 0 then m₀ else 0;
      klTruncDecode 151 2 gBasis150 (fun i => gabidulinEncode gBasis150 2 M1 i + e i) 0 = m₀ ∧
      klTruncDecode 151 2 gBasis150 (fun i => gabidulinEncode gBasis150 2 M1 i + e i) 1 = 0) := by
  have hind : F2LinIndep gBasis150 :=
    gfBasis_f2LinIndep polyF151 polyF151_irreducible 150 (by rw [polyF151_length]; decide)
  have hmain := gabidulin_kl_decoder_mrd_bridge_zero_dfr (N := 150) (K := 2) (m := 151)
    (by decide) (by decide) (by decide) gf2_151_frob_order gBasis150 hind M hM e he
  have htr := (klTruncRun_win_eq_klRun_win (N := 150) (K := 2) (by decide) (by decide)
    gBasis150 (fun i => gabidulinEncode gBasis150 2 M i + e i)).2 151
  refine ⟨hmain.1, hmain.2.1, fun idx => (htr idx).trans (hmain.2.1 idx), ?_⟩
  intro m₀
  let M1 : Nat → GF2_151 := fun k => if k = 0 then m₀ else 0
  have hsub := (aliquot_v6_cat1_k1_in_150_2_subcode_bridge gf2_151_frob_order gBasis150 hind m₀ e he).2.2.2
  have htr1 := (klTruncRun_win_eq_klRun_win (N := 150) (K := 2) (by decide) (by decide)
    gBasis150 (fun i => gabidulinEncode gBasis150 2 M1 i + e i)).2 151
  exact ⟨(htr1 0).trans hsub.1, (htr1 1).trans hsub.2⟩

/-- **CONCRETE PRODUCTION INSTANTIATION 2 (`GF(2^{173})/0x125`, `[168, 2], t = 83`, `CompactPK` & `StdE2`):**
    Discharges EVERY abstract hypothesis of Bridge 4 directly on `GF2_173 = 𝔽₂[X] / (X^{173} + X^8 + X^5 + X^2 + 1)`! -/
theorem gf2_173_gabidulin_168_2_concrete_mrd_bridge
    (M : Nat → GF2_173) (hM : HasDegLe M 1)
    (e : Fin 168 → GF2_173) (he : HasRankAtMost 83 e) :
    IsMRDCode 168 2 (GabidulinCode gBasis168 2) ∧
    (∀ idx : Nat, klDecode 173 2 gBasis168 (fun i => gabidulinEncode gBasis168 2 M i + e i) idx = M idx) ∧
    (∀ idx : Nat, klTruncDecode 173 2 gBasis168 (fun i => gabidulinEncode gBasis168 2 M i + e i) idx = M idx) := by
  have hind : F2LinIndep gBasis168 :=
    gfBasis_f2LinIndep polyF173 polyF173_irreducible 168 (by rw [polyF173_length]; decide)
  have hmain := gabidulin_kl_decoder_mrd_bridge_zero_dfr (N := 168) (K := 2) (m := 173)
    (by decide) (by decide) (by decide) gf2_173_frob_order gBasis168 hind M hM e he
  have htr := (klTruncRun_win_eq_klRun_win (N := 168) (K := 2) (by decide) (by decide)
    gBasis168 (fun i => gabidulinEncode gBasis168 2 M i + e i)).2 173
  exact ⟨hmain.1, hmain.2.1, fun idx => (htr idx).trans (hmain.2.1 idx)⟩

/-- **CONCRETE PRODUCTION INSTANTIATION 3 (`GF(2^{31})/0x9`, `[30, 9], t = 10`, Toy Profile):** -/
theorem gf2_31_gabidulin_30_9_concrete_mrd_bridge
    (M : Nat → GF2_31) (hM : HasDegLe M 8)
    (e : Fin 30 → GF2_31) (he : HasRankAtMost 10 e) :
    IsMRDCode 30 9 (GabidulinCode gBasis30 9) ∧
    (∀ idx : Nat, klDecode 31 9 gBasis30 (fun i => gabidulinEncode gBasis30 9 M i + e i) idx = M idx) ∧
    (∀ idx : Nat, klTruncDecode 31 9 gBasis30 (fun i => gabidulinEncode gBasis30 9 M i + e i) idx = M idx) := by
  have hind : F2LinIndep gBasis30 :=
    gfBasis_f2LinIndep polyF31 polyF31_irreducible 30 (by rw [polyF31_length]; decide)
  have hmain := gabidulin_kl_decoder_mrd_bridge_zero_dfr (N := 30) (K := 9) (m := 31)
    (by decide) (by decide) (by decide) gf2_31_frob_order gBasis30 hind M hM e he
  have htr := (klTruncRun_win_eq_klRun_win (N := 30) (K := 9) (by decide) (by decide)
    gBasis30 (fun i => gabidulinEncode gBasis30 9 M i + e i)).2 31
  exact ⟨hmain.1, hmain.2.1, fun idx => (htr idx).trans (hmain.2.1 idx)⟩

/-! ### Live Non-Trivial Computable Execution Witness (`GF(2^5)`, `[5, 2], t = 1`, `e ≠ 0`, `elim = true`) -/

/-- Computable `[DecidableEq F]` mirror of `klTruncStep` for live kernel execution & stress-testing. -/
def klTruncStepExec {F : Type u} [IsCharTwoField F] [DecidableEq F] {N : Nat}
    (K t : Nat) (i : Fin N) (st : KLTruncState F N) : KLTruncState F N :=
  let vLen := t + 1
  let nLen := K + t
  let a0 := st.u0 i
  let a1 := st.u1 i
  let nz0 : Bool := decide (a0 ≠ 0)
  let nz1 : Bool := decide (a1 ≠ 0)
  let d0_le_d1 : Bool := decide (st.d0 ≤ st.d1)
  let shift0 : Bool := nz0 && ((!nz1) || d0_le_d1)
  let shift1 : Bool := nz1 && ((!nz0) || (!d0_le_d1))
  let any_shift : Bool := shift0 || shift1
  let elim : Bool := nz0 && nz1
  let u_src := if shift0 then a0 else a1
  let u_dst := if shift0 then a1 else a0
  let alpha := if elim then u_dst * u_src⁻¹ else 0
  let lv := min (i.val + 1) vLen
  let ln := min (i.val + 1) nLen
  let lvNext := min (i.val + 2) vLen
  let lnNext := min (i.val + 2) nLen
  let src0 := klMaskPair lv ln (if shift0 then st.P0 else st.P1)
  let dst0 := klMaskPair lvNext lnNext (if shift0 then st.P1 else st.P0)
  let uSrc0 := if shift0 then st.u0 else st.u1
  let uDst0 := if shift0 then st.u1 else st.u0
  let dst1 := klPairAddScale dst0 src0 alpha
  let uDst1 : Fin N → F := fun j => uDst0 j + alpha * uSrc0 j
  let srcSh := klMaskPair (lvNext - 1) (lnNext - 1) src0
  let srcNxt : KLPair F :=
    klMaskPair lvNext lnNext
      { V := fun a => linFrobShift srcSh.V a + u_src * src0.V a
        N := fun b => linFrobShift srcSh.N b + u_src * src0.N b }
  let src1 := if any_shift then srcNxt else src0
  let uSrc1 : Fin N → F :=
    if any_shift then fun j => frob (uSrc0 j) + u_src * uSrc0 j else uSrc0
  { P0 := if shift0 then src1 else dst1
    P1 := if shift0 then dst1 else src1
    u0 := if shift0 then uSrc1 else uDst1
    u1 := if shift0 then uDst1 else uSrc1
    d0 := st.d0 + if shift0 then 1 else 0
    d1 := st.d1 + if shift1 then 1 else 0 }

def klTruncRunExec {F : Type u} [IsCharTwoField F] [DecidableEq F] {N : Nat}
    (g r : Fin N → F) (K t : Nat) : (steps : Nat) → steps ≤ N → KLTruncState F N
  | 0, _ => klTruncInit g r K
  | s + 1, hs => klTruncStepExec K t ⟨s, by omega⟩ (klTruncRunExec g r K t s (by omega))

def frobNormStepExec {F : Type u} [IsCharTwoField F] [DecidableEq F] (t : Nat) (P : KLPair F) : KLPair F :=
  if P.V t = 0 then { V := linFrobShift P.V, N := linFrobShift P.N } else P

def frobNormalizeExec {F : Type u} [IsCharTwoField F] [DecidableEq F] (t : Nat) : Nat → KLPair F → KLPair F
  | 0, P => P
  | k + 1, P => frobNormalizeExec t k (frobNormStepExec t P)

def klTruncDecodeExec {F : Type u} [IsCharTwoField F] [DecidableEq F] {N : Nat}
    (m K : Nat) (g r : Fin N → F) : Nat → F :=
  let t := (N - K) / 2
  let rUsed := K + 2 * t
  if h : rUsed ≤ N then
    let st := klTruncRunExec g r K t rUsed h
    let win := klTruncSelectWin st
    let norm := frobNormalizeExec t t win
    oreQDivBacksub m K t norm.V norm.N
  else
    fun _ => 0

private theorem klTruncStepExec_eq {F : Type u} [IsCharTwoField F] [DecidableEq F] {N : Nat}
    (K t : Nat) (i : Fin N) (st : KLTruncState F N) :
    klTruncStepExec K t i st = klTruncStep K t i st := by
  by_cases h0 : st.u0 i = 0 <;> by_cases h1 : st.u1 i = 0 <;> by_cases h2 : st.d0 ≤ st.d1 <;>
    simp [klTruncStepExec, klTruncStep, h0, h1, h2]

private theorem klTruncRunExec_eq {F : Type u} [IsCharTwoField F] [DecidableEq F] {N : Nat}
    (g r : Fin N → F) (K t : Nat) :
    ∀ (steps : Nat) (hs : steps ≤ N), klTruncRunExec g r K t steps hs = klTruncRun g r K t steps hs
  | 0, _ => rfl
  | s + 1, hs => by
      simp only [klTruncRunExec, klTruncRun, klTruncStepExec_eq, klTruncRunExec_eq g r K t s (by omega)]

private theorem frobNormalizeExec_eq {F : Type u} [IsCharTwoField F] [DecidableEq F] (t : Nat) :
    ∀ (k : Nat) (P : KLPair F), frobNormalizeExec t k P = frobNormalize t k P
  | 0, _ => rfl
  | k + 1, P => by
      simp only [frobNormalizeExec, frobNormalize]
      have hstep : frobNormStepExec t P = frobNormStep t P := by
        unfold frobNormStepExec frobNormStep
        by_cases h : P.V t = 0
        · simp [h]
        · simp [h]
      rw [hstep, frobNormalizeExec_eq t k]

/-- The computable `[DecidableEq F]` executable decoder `klTruncDecodeExec` is mathematically
    identical to `klTruncDecode` (and hence to `klDecode` under `klTruncRun_win_eq_klRun_win`). -/
theorem klTruncDecodeExec_eq_klTruncDecode {F : Type u} [IsCharTwoField F] [DecidableEq F] {N : Nat}
    (m K : Nat) (g r : Fin N → F) :
    klTruncDecodeExec m K g r = klTruncDecode m K g r := by
  unfold klTruncDecodeExec klTruncDecode
  dsimp only
  split
  · simp only [klTruncRunExec_eq, frobNormalizeExec_eq]
  · rfl

/-- **Live Computable Non-Zero-Error Decoder Witness (`GF(2^5)/(X^5+X^2+1)`, `[5, 2], t = 1`):**
    Executes `klTruncDecodeExec` directly in the Lean kernel (`decide`, `0 native_decide`) on a
    nonzero message `M = (1 + X, X^2)` corrupted by a nonzero rank-1 error `e` (exercising
    `elim = true` in BOTH `d0 ≤ d1` and `d1 < d0` directions!), verifying exact recovery `M̂ = M`! -/
theorem gf2_5_nonzero_error_live_decode_verified :
    let g : Fin 5 → GF2_5 := gfBasis polyF5 polyF5_irreducible.1 5 (by decide)
    let m0 : GF2_5 := g ⟨0, by decide⟩ + g ⟨1, by decide⟩
    let m1 : GF2_5 := g ⟨2, by decide⟩
    let M : Nat → GF2_5 := fun k => if k = 0 then m0 else if k = 1 then m1 else 0
    let eVal : GF2_5 := g ⟨0, by decide⟩ + g ⟨3, by decide⟩
    let e : Fin 5 → GF2_5 := fun i => if i.val = 1 ∨ i.val = 3 then eVal else 0
    let r : Fin 5 → GF2_5 := fun i => gabidulinEncode g 2 M i + e i
    let mHat := klTruncDecodeExec 5 2 g r;
    e ⟨1, by decide⟩ ≠ 0 ∧ mHat 0 = m0 ∧ mHat 1 = m1 := by
  decide

end InkPoolProofs.Bridge4GF2Instances
