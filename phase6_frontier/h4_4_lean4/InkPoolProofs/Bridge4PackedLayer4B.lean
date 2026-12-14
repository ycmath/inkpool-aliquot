/-
  InkPool / Aliquot Phase 7 — Track 7B (Bridge-4 Packed 4-Word Bit-Sliced Decoder Refinement)
  Module: InkPoolProofs.Bridge4PackedLayer4B

  Layer 4B — Bit-Sliced Arithmetic & Exact `GF2Mod f` Homomorphisms:
  1. Bit-sliced polynomial multiplication (`bsPolyMulSchoolbook`, recursive `bsPolyMulKaratsuba`,
     zero-spill `karat10ZeroSpill` matching `gabidulin_bitsliced_ct.rs`, and padded multiplication
     `bsPadMul` for `151 → 160` and `173 → 192`), proven equal to `bsPolyMulSchoolbook` via
     `Bridge4GabidulinDecoder.karatsuba_split_general_exact_f2` & `karatsuba_split_exact_f2`,
     and proven to commute with `getSlot _ s ↦ pMul`.
  2. Generic sparse-tap bit-sliced reduction `bsReduce` parameterized by remainder polynomial
     `r` (`deg r < m`, covering `RED = 0x9` for `m = 31, 151`, `RED = 0x125` for `m = 173`,
     and `X^2 + 1` for `m = 5`), proving `getSlotMod f hf (bsReduce m r hm hr v) s` equals
     `pMod (getSlot v s) f hfnz` for every slot `s : Fin 256`.
  3. Bit-sliced field multiplication `bsMulMod`, scalar-broadcast multiplication `bsMulScalar`,
     bit-sliced Frobenius squaring `bsSq` (with `bsSpread`), and the `(m = 151, RED = 0x9)`
     closed-form fast squaring `bsSq151Fast` (`gabidulin_bitsliced_ct.rs:467-490`), all proven
     exact homomorphisms into `GF2Mod f` on every slot `s : Fin 256`.
  4. Slot insertion / extraction (`bsPackSlot`) and constant-time 3-word `GfWords`
     (`ctBarrierU64`, `ctBitToMaskU64`, `gfWordsCtEq`, `gfWordsCtNz`, `gfWordsCtSelect`,
     `gfWordsAndMask`) refined into `GF2Mod f` equality, non-zero test, select, and masking.

  Pure Lean 4.36.0 core (`0` Mathlib, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
-/

import InkPoolProofs.Bridge4PackedLayer4A

namespace InkPoolProofs.Bridge4Packed

open InkPoolProofs.NybergAndTensor
open InkPoolProofs.Bridge4GabidulinDecoder
open InkPoolProofs.Bridge4GF2Instances

/-! ## 1. `xorRange` & `lane4XorRange` Utilities -/

private theorem xorRange_zero_l4b (n : Nat) (f : Nat → Bool) (hf : ∀ i, i < n → f i = false) :
    xorRange n f = false := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [xorRange, hf m (Nat.lt_succ_self m), ih (fun i hi => hf i (by omega))]
      rfl

private theorem xorRange_congr_l4b (n : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [xorRange, h m (Nat.lt_succ_self m), ih (fun i hi => h i (by omega))]

private theorem xorRange_xor_l4b (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun i => xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [xorRange, ih]
      cases xorRange m f <;> cases xorRange m g <;> cases f m <;> cases g m <;> rfl

private theorem xorRange_add_l4b (m n : Nat) (f : Nat → Bool) :
    xorRange (m + n) f = xor (xorRange m f) (xorRange n (fun i => f (m + i))) := by
  induction n with
  | zero => simp [xorRange]
  | succ k ih =>
      have h : m + (k + 1) = (m + k) + 1 := by omega
      rw [h, xorRange, xorRange, ih]
      cases xorRange m f <;> cases xorRange k (fun i => f (m + i)) <;> cases f (m + k) <;> rfl

private theorem xorRange_pad_eq (n m : Nat) (f : Nat → Bool)
    (hn : ∀ i, n ≤ i → f i = false) (hm : ∀ i, m ≤ i → f i = false) :
    xorRange n f = xorRange m f := by
  have hL : xorRange (n + m) f = xorRange n f := by
    rw [xorRange_add_l4b, xorRange_zero_l4b m _ (fun i _ => hn (n + i) (by omega)), Bool.xor_false]
  have hR : xorRange (m + n) f = xorRange m f := by
    rw [xorRange_add_l4b, xorRange_zero_l4b n _ (fun i _ => hm (m + i) (by omega)), Bool.xor_false]
  have hnm : n + m = m + n := Nat.add_comm n m
  rw [← hL, hnm, hR]

/-- XOR over `{0, ..., n - 1}` of `Lane4` terms. -/
def lane4XorRange : Nat → (Nat → Lane4) → Lane4
  | 0, _ => lane4Zero
  | n + 1, g => lane4Xor (lane4XorRange n g) (g n)

theorem lane4GetBit_xorRange (n : Nat) (g : Nat → Lane4) (s : Fin 256) :
    lane4GetBit (lane4XorRange n g) s = xorRange n (fun i => lane4GetBit (g i) s) := by
  induction n with
  | zero => exact lane4GetBit_zero s
  | succ m ih =>
      simp only [lane4XorRange, xorRange, lane4GetBit_xor, ih]

/-! ## 2. Bit-Sliced Schoolbook & Karatsuba Polynomial Multiplication (`F2Poly`) -/

/-- Exact schoolbook bit-sliced `𝔽₂[X]` polynomial product on `BitSliceVec n → BitSliceVec (2 * n)`. -/
def bsPolyMulSchoolbook {n : Nat} (a b : BitSliceVec n) : BitSliceVec (2 * n) :=
  fun k =>
    lane4XorRange n (fun i =>
      if h : i < n ∧ i ≤ k.val ∧ k.val - i < n then
        lane4And (a ⟨i, h.1⟩) (b ⟨k.val - i, h.2.2⟩)
      else
        lane4Zero)

theorem lane4GetBit_bsPolyMulSchoolbook {n : Nat} (a b : BitSliceVec n)
    (k : Fin (2 * n)) (s : Fin 256) :
    lane4GetBit (bsPolyMulSchoolbook a b k) s =
      f2PolyMul
        (fun i => if hi : i < n then lane4GetBit (a ⟨i, hi⟩) s else false)
        (fun j => if hj : j < n then lane4GetBit (b ⟨j, hj⟩) s else false)
        n k.val := by
  unfold bsPolyMulSchoolbook f2PolyMul
  rw [lane4GetBit_xorRange]
  apply xorRange_congr_l4b
  intro i hi
  by_cases hle : i ≤ k.val <;> by_cases hkn : k.val - i < n <;>
    simp [hi, hle, hkn, lane4GetBit_and, lane4GetBit_zero]

/-- Exact `F2Poly` homomorphism: `getSlot (bsPolyMulSchoolbook a b) s = pMul (getSlot a s) (getSlot b s)`. -/
theorem getSlot_bsPolyMulSchoolbook {n : Nat} (a b : BitSliceVec n) (s : Fin 256) :
    getSlot (bsPolyMulSchoolbook a b) s = pMul (getSlot a s) (getSlot b s) := by
  apply F2Poly.ext
  intro k
  rw [coeff_getSlot, coeff_pMul]
  by_cases hk : k < 2 * n
  · simp only [hk, ↓reduceDIte, lane4GetBit_bsPolyMulSchoolbook a b ⟨k, hk⟩ s, f2PolyMul]
    let g : Nat → Bool := fun i =>
      if i ≤ k then coeff (getSlot a s).val i && coeff (getSlot b s).val (k - i) else false
    have hL : xorRange n (fun i => if i ≤ k ∧ k - i < n then
        (if hi : i < n then lane4GetBit (a ⟨i, hi⟩) s else false) &&
        (if hj : k - i < n then lane4GetBit (b ⟨k - i, hj⟩) s else false) else false) =
        xorRange n g := by
      apply xorRange_congr_l4b
      intro i hi
      by_cases hle : i ≤ k
      · by_cases hkn : k - i < n
        · simp [hle, hkn, g, coeff_getSlot, hi]
        · have hb0 : coeff (getSlot b s).val (k - i) = false := by
            rw [coeff_getSlot]; simp only [hkn, ↓reduceDIte]
          simp [hle, hkn, g, hb0]
      · simp [hle, g]
    have hR : xorRange (k + 1) (fun i => coeff (getSlot a s).val i && coeff (getSlot b s).val (k - i)) =
        xorRange (k + 1) g := by
      apply xorRange_congr_l4b
      intro i hi
      have hle : i ≤ k := by omega
      simp only [g, hle, ↓reduceIte]
    rw [hL, hR]
    apply xorRange_pad_eq n (k + 1) g
    · intro i hi
      have ha0 : coeff (getSlot a s).val i = false := by
        rw [coeff_getSlot]; simp only [show ¬ (i < n) by omega, ↓reduceDIte]
      by_cases hle : i ≤ k <;> simp [g, hle, ha0]
    · intro i hi
      have hnot : ¬ (i ≤ k) := by omega
      simp [g, hnot]
  · simp only [hk, ↓reduceDIte]
    symm
    apply xorRange_zero_l4b
    intro i hi
    by_cases hin : i < n
    · have hkn : ¬ (k - i < n) := by omega
      have hb0 : coeff (getSlot b s).val (k - i) = false := by
        rw [coeff_getSlot]; simp only [hkn, ↓reduceDIte]
      simp [hb0]
    · have ha0 : coeff (getSlot a s).val i = false := by
        rw [coeff_getSlot]; simp only [hin, ↓reduceDIte]
      simp [ha0]

private def loSlice {lo hi : Nat} (a : BitSliceVec (lo + hi)) : BitSliceVec lo :=
  fun i => a ⟨i.val, by omega⟩

private def hiSlice {lo hi : Nat} (a : BitSliceVec (lo + hi)) : BitSliceVec hi :=
  fun i => a ⟨lo + i.val, by omega⟩

private def xorSlice {lo hi : Nat} (a : BitSliceVec (lo + hi)) : BitSliceVec hi :=
  fun i => lane4Xor (if h : i.val < lo then a ⟨i.val, by omega⟩ else lane4Zero) (hiSlice a i)

/-- Single general `(lo, hi)` Karatsuba split step (`lo ≤ hi`) over `BitSliceVec`. -/
def bsKaratStep (lo hi : Nat) (_hle : lo ≤ hi)
    (mulLo : BitSliceVec lo → BitSliceVec lo → BitSliceVec (2 * lo))
    (mulHi : BitSliceVec hi → BitSliceVec hi → BitSliceVec (2 * hi))
    (a b : BitSliceVec (lo + hi)) : BitSliceVec (2 * (lo + hi)) :=
  let z0 := mulLo (loSlice a) (loSlice b)
  let z2 := mulHi (hiSlice a) (hiSlice b)
  let z1 := mulHi (xorSlice a) (xorSlice b)
  fun k =>
    let t0 := if h0 : k.val < 2 * lo then z0 ⟨k.val, h0⟩ else lane4Zero
    let t1 :=
      if h1 : lo ≤ k.val ∧ k.val < lo + 2 * hi then
        let m0 := if hm : k.val - lo < 2 * lo then z0 ⟨k.val - lo, hm⟩ else lane4Zero
        lane4Xor (lane4Xor (z1 ⟨k.val - lo, by omega⟩) (z2 ⟨k.val - lo, by omega⟩)) m0
      else
        lane4Zero
    let t2 :=
      if h2 : 2 * lo ≤ k.val then
        z2 ⟨k.val - 2 * lo, by omega⟩
      else
        lane4Zero
    lane4Xor (lane4Xor t0 t1) t2

theorem bsKaratStep_eq_schoolbook (lo hi : Nat) (hle : lo ≤ hi)
    (mulLo : BitSliceVec lo → BitSliceVec lo → BitSliceVec (2 * lo))
    (mulHi : BitSliceVec hi → BitSliceVec hi → BitSliceVec (2 * hi))
    (hLo : ∀ x y, mulLo x y = bsPolyMulSchoolbook x y)
    (hHi : ∀ x y, mulHi x y = bsPolyMulSchoolbook x y)
    (a b : BitSliceVec (lo + hi)) :
    bsKaratStep lo hi hle mulLo mulHi a b = bsPolyMulSchoolbook a b := by
  funext k
  apply lane4_ext_getBit
  intro s
  let af : Nat → Bool := fun i => if hi' : i < lo + hi then lane4GetBit (a ⟨i, hi'⟩) s else false
  let bf : Nat → Bool := fun j => if hj' : j < lo + hi then lane4GetBit (b ⟨j, hj'⟩) s else false
  have hkar := karatsuba_split_general_exact_f2 lo hi hle af bf k.val
  have hR : lane4GetBit (bsPolyMulSchoolbook a b k) s = f2PolyMul af bf (lo + hi) k.val :=
    lane4GetBit_bsPolyMulSchoolbook a b k s
  rw [hR, ← hkar]
  unfold bsKaratStep
  dsimp only [karatsubaCombineGeneral]
  simp only [lane4GetBit_xor]
  have ha0 : (fun i => if hi' : i < lo then lane4GetBit (loSlice a ⟨i, hi'⟩) s else false) =
      (fun i => if i < lo then af i else false) := by
    funext i
    by_cases hi' : i < lo
    · have hsum : i < lo + hi := by omega
      simp [loSlice, af, hi', hsum]
    · simp [hi']
  have hb0 : (fun j => if hj' : j < lo then lane4GetBit (loSlice b ⟨j, hj'⟩) s else false) =
      (fun j => if j < lo then bf j else false) := by
    funext j
    by_cases hj' : j < lo
    · have hsum : j < lo + hi := by omega
      simp [loSlice, bf, hj', hsum]
    · simp [hj']
  have ha1 : (fun i => if hi' : i < hi then lane4GetBit (hiSlice a ⟨i, hi'⟩) s else false) =
      (fun i => af (lo + i)) := by
    funext i
    by_cases hi' : i < hi
    · have hsum : lo + i < lo + hi := by omega
      simp [hiSlice, af, hi', hsum]
    · have hnot : ¬ (lo + i < lo + hi) := by omega
      simp [af, hi', hnot]
  have hb1 : (fun j => if hj' : j < hi then lane4GetBit (hiSlice b ⟨j, hj'⟩) s else false) =
      (fun j => bf (lo + j)) := by
    funext j
    by_cases hj' : j < hi
    · have hsum : lo + j < lo + hi := by omega
      simp [hiSlice, bf, hj', hsum]
    · have hnot : ¬ (lo + j < lo + hi) := by omega
      simp [bf, hj', hnot]
  have ha01 : (fun i => if hi' : i < hi then lane4GetBit (xorSlice a ⟨i, hi'⟩) s else false) =
      (fun i => xor (if i < lo then af i else false) (af (lo + i))) := by
    funext i
    by_cases hi' : i < hi
    · simp only [hi', ↓reduceDIte, xorSlice, hiSlice, lane4GetBit_xor]
      have hsum : lo + i < lo + hi := by omega
      by_cases hlt : i < lo
      · have hsum2 : i < lo + hi := by omega
        simp [af, hlt, hsum, hsum2]
      · simp [af, hlt, lane4GetBit_zero, hsum]
    · have hnot : ¬ (i < lo) := by omega
      have hnot2 : ¬ (lo + i < lo + hi) := by omega
      simp [af, hi', hnot, hnot2]
  have hb01 : (fun j => if hj' : j < hi then lane4GetBit (xorSlice b ⟨j, hj'⟩) s else false) =
      (fun j => xor (if j < lo then bf j else false) (bf (lo + j))) := by
    funext j
    by_cases hj' : j < hi
    · simp only [hj', ↓reduceDIte, xorSlice, hiSlice, lane4GetBit_xor]
      have hsum : lo + j < lo + hi := by omega
      by_cases hlt : j < lo
      · have hsum2 : j < lo + hi := by omega
        simp [bf, hlt, hsum, hsum2]
      · simp [bf, hlt, lane4GetBit_zero, hsum]
    · have hnot : ¬ (j < lo) := by omega
      have hnot2 : ¬ (lo + j < lo + hi) := by omega
      simp [bf, hj', hnot, hnot2]
  have hz0 : ∀ r (hr : r < 2 * lo),
      lane4GetBit (mulLo (loSlice a) (loSlice b) ⟨r, hr⟩) s =
        f2PolyMul (fun i => if i < lo then af i else false)
          (fun j => if j < lo then bf j else false) lo r := by
    intro r hr
    rw [hLo, lane4GetBit_bsPolyMulSchoolbook, ha0, hb0]
  have hz2 : ∀ r (hr : r < 2 * hi),
      lane4GetBit (mulHi (hiSlice a) (hiSlice b) ⟨r, hr⟩) s =
        f2PolyMul (fun i => af (lo + i)) (fun j => bf (lo + j)) hi r := by
    intro r hr
    rw [hHi, lane4GetBit_bsPolyMulSchoolbook, ha1, hb1]
  have hz1 : ∀ r (hr : r < 2 * hi),
      lane4GetBit (mulHi (xorSlice a) (xorSlice b) ⟨r, hr⟩) s =
        f2PolyMul (fun i => xor (if i < lo then af i else false) (af (lo + i)))
          (fun j => xor (if j < lo then bf j else false) (bf (lo + j))) hi r := by
    intro r hr
    rw [hHi, lane4GetBit_bsPolyMulSchoolbook, ha01, hb01]
  have ht0 : lane4GetBit (if h0 : k.val < 2 * lo then
      mulLo (loSlice a) (loSlice b) ⟨k.val, h0⟩ else lane4Zero) s =
      if k.val < 2 * lo then
        f2PolyMul (fun i => if i < lo then af i else false)
          (fun j => if j < lo then bf j else false) lo k.val
      else false := by
    by_cases h0 : k.val < 2 * lo
    · simp only [h0, ↓reduceDIte, ↓reduceIte]; exact hz0 k.val h0
    · simp only [h0, ↓reduceDIte, ↓reduceIte, lane4GetBit_zero]
  have ht1 : lane4GetBit (if h1 : lo ≤ k.val ∧ k.val < lo + 2 * hi then
      let m0 := if hm : k.val - lo < 2 * lo then
        mulLo (loSlice a) (loSlice b) ⟨k.val - lo, hm⟩ else lane4Zero
      lane4Xor (lane4Xor (mulHi (xorSlice a) (xorSlice b) ⟨k.val - lo, by omega⟩)
        (mulHi (hiSlice a) (hiSlice b) ⟨k.val - lo, by omega⟩)) m0
      else lane4Zero) s =
      if lo ≤ k.val ∧ k.val < lo + 2 * hi then
        let m0 := if k.val - lo < 2 * lo then
          f2PolyMul (fun i => if i < lo then af i else false)
            (fun j => if j < lo then bf j else false) lo (k.val - lo)
        else false
        xor (xor
          (f2PolyMul (fun i => xor (if i < lo then af i else false) (af (lo + i)))
            (fun j => xor (if j < lo then bf j else false) (bf (lo + j))) hi (k.val - lo))
          (f2PolyMul (fun i => af (lo + i)) (fun j => bf (lo + j)) hi (k.val - lo))) m0
      else false := by
    by_cases h1 : lo ≤ k.val ∧ k.val < lo + 2 * hi
    · rw [dite_eq_left h1, ite_eq_left h1]
      dsimp only
      rw [lane4GetBit_xor, lane4GetBit_xor, hz1 (k.val - lo) (by omega), hz2 (k.val - lo) (by omega)]
      by_cases hm : k.val - lo < 2 * lo
      · rw [dite_eq_left hm, ite_eq_left hm, hz0 (k.val - lo) hm]
      · rw [dite_eq_right hm, ite_eq_right hm, lane4GetBit_zero]
    · rw [dite_eq_right h1, ite_eq_right h1, lane4GetBit_zero]
  have ht2 : lane4GetBit (if h2 : 2 * lo ≤ k.val then
      mulHi (hiSlice a) (hiSlice b) ⟨k.val - 2 * lo, by omega⟩ else lane4Zero) s =
      if 2 * lo ≤ k.val then
        f2PolyMul (fun i => af (lo + i)) (fun j => bf (lo + j)) hi (k.val - 2 * lo)
      else false := by
    by_cases h2 : 2 * lo ≤ k.val
    · simp only [h2, ↓reduceDIte, ↓reduceIte]; exact hz2 (k.val - 2 * lo) (by omega)
    · simp only [h2, ↓reduceDIte, ↓reduceIte, lane4GetBit_zero]
  rw [ht0, ht1, ht2]

/-- Recursive multi-level Karatsuba bit-sliced multiplier (covers `M = 5, 31, 151, 160, 173, 192`). -/
def bsPolyMulKaratsuba : (n : Nat) → BitSliceVec n → BitSliceVec n → BitSliceVec (2 * n)
  | n, a, b =>
      if h : n ≤ 10 then
        bsPolyMulSchoolbook a b
      else
        let lo := n / 2
        let hi := n - lo
        let a' : BitSliceVec (lo + hi) := fun i => a ⟨i.val, by omega⟩
        let b' : BitSliceVec (lo + hi) := fun i => b ⟨i.val, by omega⟩
        let prod := bsKaratStep lo hi (by omega)
          (bsPolyMulKaratsuba lo) (bsPolyMulKaratsuba hi) a' b'
        fun k => prod ⟨k.val, by omega⟩
termination_by n => n

private theorem getSlot_finCast {n1 n2 : Nat} (heq : n1 = n2) (v : BitSliceVec n1) (s : Fin 256) :
    getSlot (fun k : Fin n2 => v ⟨k.val, by omega⟩) s = getSlot v s := by
  subst heq; rfl

theorem bsPolyMulKaratsuba_eq_schoolbook (n : Nat) (a b : BitSliceVec n) :
    bsPolyMulKaratsuba n a b = bsPolyMulSchoolbook a b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold bsPolyMulKaratsuba
      by_cases h : n ≤ 10
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        let lo := n / 2
        let hi := n - lo
        have hlo : lo < n := by omega
        have hhi : hi < n := by omega
        let a' : BitSliceVec (lo + hi) := fun i => a ⟨i.val, by omega⟩
        let b' : BitSliceVec (lo + hi) := fun i => b ⟨i.val, by omega⟩
        have hstep := bsKaratStep_eq_schoolbook lo hi (by omega)
          (bsPolyMulKaratsuba lo) (bsPolyMulKaratsuba hi)
          (fun x y => ih lo hlo x y) (fun x y => ih hi hhi x y) a' b'
        apply getSlot_ext
        intro s
        have ha' : getSlot a' s = getSlot a s := getSlot_finCast (by omega) a s
        have hb' : getSlot b' s = getSlot b s := getSlot_finCast (by omega) b s
        have hcast : getSlot (fun k : Fin (2 * n) =>
            bsKaratStep lo hi (by omega) (bsPolyMulKaratsuba lo) (bsPolyMulKaratsuba hi) a' b'
              ⟨k.val, by omega⟩) s =
            getSlot (bsPolyMulSchoolbook a' b') s := by
          rw [getSlot_finCast (by omega), hstep]
        rw [hcast, getSlot_bsPolyMulSchoolbook, getSlot_bsPolyMulSchoolbook, ha', hb']

private def lo5 (a : BitSliceVec 10) : BitSliceVec 5 := fun i => a ⟨i.val, by omega⟩
private def hi5 (a : BitSliceVec 10) : BitSliceVec 5 := fun i => a ⟨5 + i.val, by omega⟩
private def xor5 (a : BitSliceVec 10) : BitSliceVec 5 := fun i => lane4Xor (lo5 a i) (hi5 a i)

/-- Zero-spill `karat10_arr` schedule (`gabidulin_bitsliced_ct.rs:106-157`): folds `z0`, `z2`, `z1`
    using at most `9` live `Lane4` temporaries (`z0` `0..9`, `z2` `0..9`, `z1` `0..9`). -/
def karat10ZeroSpill (a b : BitSliceVec 10) : BitSliceVec 20 :=
  let z0 := bsPolyMulSchoolbook (lo5 a) (lo5 b)
  let z2 := bsPolyMulSchoolbook (hi5 a) (hi5 b)
  let z1 := bsPolyMulSchoolbook (xor5 a) (xor5 b)
  fun k =>
    if h1 : k.val < 5 then z0 ⟨k.val, by omega⟩
    else if h2 : k.val < 9 then
      let i := k.val - 5
      lane4Xor (lane4Xor (lane4Xor (z0 ⟨5 + i, by omega⟩) (z0 ⟨i, by omega⟩))
        (z2 ⟨i, by omega⟩)) (z1 ⟨i, by omega⟩)
    else if h3 : k.val = 9 then
      lane4Xor (lane4Xor (z0 ⟨4, by decide⟩) (z2 ⟨4, by decide⟩)) (z1 ⟨4, by decide⟩)
    else if h4 : k.val < 14 then
      let i := k.val - 5
      lane4Xor (lane4Xor (lane4Xor (z0 ⟨i, by omega⟩) (z2 ⟨i, by omega⟩))
        (z2 ⟨i - 5, by omega⟩)) (z1 ⟨i, by omega⟩)
    else if h5 : k.val < 19 then
      z2 ⟨k.val - 10, by omega⟩
    else
      lane4Zero

theorem karat10ZeroSpill_eq_schoolbook (a b : BitSliceVec 10) :
    karat10ZeroSpill a b = bsPolyMulSchoolbook a b := by
  funext k
  apply lane4_ext_getBit
  intro s
  let af : Nat → Bool := fun i => if hi : i < 10 then lane4GetBit (a ⟨i, hi⟩) s else false
  let bf : Nat → Bool := fun j => if hj : j < 10 then lane4GetBit (b ⟨j, hj⟩) s else false
  have hk_eq := karatsuba_split_exact_f2 5 af bf k.val
  have hS : lane4GetBit (bsPolyMulSchoolbook a b k) s = f2PolyMul af bf 10 k.val :=
    lane4GetBit_bsPolyMulSchoolbook a b k s
  rw [hS, ← hk_eq]
  unfold karat10ZeroSpill
  dsimp only [karatsubaCombine]
  have hz0_eq : ∀ r (hr : r < 10),
      lane4GetBit (bsPolyMulSchoolbook (lo5 a) (lo5 b) ⟨r, hr⟩) s = f2PolyMul af bf 5 r := by
    intro r hr
    rw [lane4GetBit_bsPolyMulSchoolbook]
    unfold f2PolyMul
    apply xorRange_congr_l4b
    intro i hi
    by_cases hc : i ≤ r ∧ r - i < 5
    · have h1 : i < 10 := by omega
      have h2 : r - i < 10 := by omega
      simp [hc, lo5, af, bf, hi, h1, h2]
    · simp [hc]
  have hz0_hi : ∀ r, 9 ≤ r → f2PolyMul af bf 5 r = false := by
    intro r hr
    unfold f2PolyMul
    apply xorRange_zero_l4b
    intro i hi
    have hno : ¬ (i ≤ r ∧ r - i < 5) := by omega
    simp [hno]
  have hz2_eq : ∀ r (hr : r < 10),
      lane4GetBit (bsPolyMulSchoolbook (hi5 a) (hi5 b) ⟨r, hr⟩) s =
        f2PolyMul (fun i => af (5 + i)) (fun i => bf (5 + i)) 5 r := by
    intro r hr
    rw [lane4GetBit_bsPolyMulSchoolbook]
    unfold f2PolyMul
    apply xorRange_congr_l4b
    intro i hi
    by_cases hc : i ≤ r ∧ r - i < 5
    · have h1 : 5 + i < 10 := by omega
      have h2 : 5 + (r - i) < 10 := by omega
      simp [hc, hi5, af, bf, hi, h1, h2]
    · simp [hc]
  have hz2_hi : ∀ r, 9 ≤ r → f2PolyMul (fun i => af (5 + i)) (fun i => bf (5 + i)) 5 r = false := by
    intro r hr
    unfold f2PolyMul
    apply xorRange_zero_l4b
    intro i hi
    have hno : ¬ (i ≤ r ∧ r - i < 5) := by omega
    simp [hno]
  have hz1_eq : ∀ r (hr : r < 10),
      lane4GetBit (bsPolyMulSchoolbook (xor5 a) (xor5 b) ⟨r, hr⟩) s =
        f2PolyMul (fun i => xor (af i) (af (5 + i))) (fun i => xor (bf i) (bf (5 + i))) 5 r := by
    intro r hr
    rw [lane4GetBit_bsPolyMulSchoolbook]
    unfold f2PolyMul
    apply xorRange_congr_l4b
    intro i hi
    by_cases hc : i ≤ r ∧ r - i < 5
    · have h1 : i < 10 := by omega
      have h2 : 5 + i < 10 := by omega
      have h3 : r - i < 10 := by omega
      have h4 : 5 + (r - i) < 10 := by omega
      simp [hc, xor5, lo5, hi5, lane4GetBit_xor, af, bf, hi, h1, h2, h3, h4]
    · simp [hc]
  have hk_lt := k.isLt
  by_cases c1 : k.val < 5
  · have c1b : k.val < 10 := by omega
    have c1c : ¬ (5 ≤ k.val ∧ k.val < 15) := by omega
    have c1d : ¬ (10 ≤ k.val) := by omega
    simp only [c1, c1b, c1c, c1d, ↓reduceDIte, ↓reduceIte, Bool.xor_false]
    exact hz0_eq k.val c1b
  · by_cases c2 : k.val < 9
    · have c2b : k.val < 10 := by omega
      have c2c : 5 ≤ k.val ∧ k.val < 15 := by omega
      have c2d : ¬ (10 ≤ k.val) := by omega
      have hz0_hi5 : lane4GetBit (bsPolyMulSchoolbook (lo5 a) (lo5 b) ⟨5 + (k.val - 5), by omega⟩) s =
          f2PolyMul af bf 5 k.val := by
        simpa [show 5 + (k.val - 5) = k.val by omega] using hz0_eq k.val c2b
      simp only [c1, c2, ↓reduceDIte]
      rw [lane4GetBit_xor, lane4GetBit_xor, lane4GetBit_xor, hz0_hi5, hz0_eq (k.val - 5) (by omega),
        hz2_eq (k.val - 5) (by omega), hz1_eq (k.val - 5) (by omega),
        ite_eq_left c2b, ite_eq_left c2c, ite_eq_right c2d, Bool.xor_false]
      cases f2PolyMul af bf 5 k.val <;>
        cases f2PolyMul (fun i => xor (af i) (af (5 + i))) (fun i => xor (bf i) (bf (5 + i))) 5 (k.val - 5) <;>
        cases f2PolyMul af bf 5 (k.val - 5) <;>
        cases f2PolyMul (fun i => af (5 + i)) (fun i => bf (5 + i)) 5 (k.val - 5) <;> rfl
    · by_cases c3 : k.val = 9
      · have hk9 : k = ⟨9, by decide⟩ := Fin.ext c3
        subst hk9
        simp only [show ¬ (9 < 5) by decide, show ¬ (9 < 9) by decide,
          show (9 : Nat) < 10 by decide, show 5 ≤ 9 ∧ 9 < 15 by decide, show ¬ (10 ≤ 9) by decide,
          ↓reduceDIte, ↓reduceIte, Bool.xor_false, lane4GetBit_xor, hz0_hi 9 (by decide),
          Bool.false_xor, hz0_eq 4 (by decide), hz2_eq 4 (by decide), hz1_eq 4 (by decide)]
        cases f2PolyMul (fun i => xor (af i) (af (5 + i))) (fun i => xor (bf i) (bf (5 + i))) 5 4 <;>
          cases f2PolyMul af bf 5 4 <;>
          cases f2PolyMul (fun i => af (5 + i)) (fun i => bf (5 + i)) 5 4 <;> rfl
      · by_cases c4 : k.val < 14
        · have c4b : ¬ (k.val < 10) := by omega
          have c4c : 5 ≤ k.val ∧ k.val < 15 := by omega
          have c4d : 10 ≤ k.val := by omega
          have hz2_sub : lane4GetBit (bsPolyMulSchoolbook (hi5 a) (hi5 b) ⟨k.val - 5 - 5, by omega⟩) s =
              f2PolyMul (fun i => af (5 + i)) (fun i => bf (5 + i)) 5 (k.val - 10) := by
            simpa [show k.val - 5 - 5 = k.val - 10 by omega] using hz2_eq (k.val - 10) (by omega)
          simp only [c1, c2, c3, c4, ↓reduceDIte]
          rw [lane4GetBit_xor, lane4GetBit_xor, lane4GetBit_xor, hz0_eq (k.val - 5) (by omega),
            hz2_eq (k.val - 5) (by omega), hz2_sub, hz1_eq (k.val - 5) (by omega),
            ite_eq_right c4b, ite_eq_left c4c, ite_eq_left c4d, Bool.false_xor]
          rw [show (2 * 5 : Nat) = 10 by decide]
          cases f2PolyMul (fun i => xor (af i) (af (5 + i))) (fun i => xor (bf i) (bf (5 + i))) 5 (k.val - 5) <;>
            cases f2PolyMul af bf 5 (k.val - 5) <;>
            cases f2PolyMul (fun i => af (5 + i)) (fun i => bf (5 + i)) 5 (k.val - 5) <;>
            cases f2PolyMul (fun i => af (5 + i)) (fun i => bf (5 + i)) 5 (k.val - 10) <;> rfl
        · by_cases c5 : k.val < 19
          · have c5a : ¬ (k.val < 10) := by omega
            have c5d : 10 ≤ k.val := by omega
            simp only [c1, c2, c3, c4, c5, ↓reduceDIte]
            rw [hz2_eq (k.val - 10) (by omega), ite_eq_right c5a, ite_eq_left c5d]
            by_cases h14 : k.val = 14
            · have hk14 : k = ⟨14, by decide⟩ := Fin.ext h14
              subst hk14
              have h514 : 5 ≤ 14 ∧ 14 < 15 := by decide
              rw [ite_eq_left h514]
              simp only [hz0_hi 9 (by decide), hz2_hi 9 (by decide), Bool.xor_false, Bool.false_xor]
              have hz1_9 : f2PolyMul (fun i => xor (af i) (af (5 + i))) (fun i => xor (bf i) (bf (5 + i))) 5 9 = false := by
                unfold f2PolyMul; apply xorRange_zero_l4b; intro i hi; simp [show ¬ (i ≤ 9 ∧ 9 - i < 5) by omega]
              rw [hz1_9]
              cases f2PolyMul (fun i => af (5 + i)) (fun i => bf (5 + i)) 5 4 <;> rfl
            · have hc : ¬ (5 ≤ k.val ∧ k.val < 15) := by omega
              simp [hc]
          · have hk_eq19 : k.val = 19 := by omega
            have hk19 : k = ⟨19, by decide⟩ := Fin.ext hk_eq19
            subst hk19
            simp only [show ¬ (19 < 5) by decide, show ¬ (19 < 9) by decide, show ¬ (19 = 9) by decide,
              show ¬ (19 < 14) by decide, show ¬ (19 < 19) by decide, ↓reduceDIte, ↓reduceIte,
              lane4GetBit_zero, show ¬ (19 < 10) by decide, show ¬ (5 ≤ 19 ∧ 19 < 15) by decide,
              show (10 : Nat) ≤ 19 by decide, Bool.xor_false, hz2_hi 9 (by decide)]

/-- Zero-pad `BitSliceVec m` to `BitSliceVec p` (`m ≤ p`). -/
def bsZeroPad {m p : Nat} (_hm : m ≤ p) (a : BitSliceVec m) : BitSliceVec p :=
  fun k => if h : k.val < m then a ⟨k.val, h⟩ else lane4Zero

theorem getSlot_bsZeroPad {m p : Nat} (_hm : m ≤ p) (a : BitSliceVec m) (s : Fin 256) :
    getSlot (bsZeroPad _hm a) s = getSlot a s := by
  apply F2Poly.ext
  intro k
  rw [coeff_getSlot, coeff_getSlot]
  by_cases hk : k < m
  · simp [bsZeroPad, hk, show k < p by omega]
  · by_cases hkp : k < p
    · simp [bsZeroPad, hk, hkp, lane4GetBit_zero]
    · simp [hk, hkp]

/-- Padded Karatsuba multiplication (`151 → 160`, `173 → 192`). -/
def bsPadMul {m p : Nat} (hm : m ≤ p)
    (mulP : BitSliceVec p → BitSliceVec p → BitSliceVec (2 * p))
    (a b : BitSliceVec m) : BitSliceVec (2 * m) :=
  let outP := mulP (bsZeroPad hm a) (bsZeroPad hm b)
  fun k => outP ⟨k.val, by omega⟩

theorem bsPadMul_eq_schoolbook {m p : Nat} (hm : m ≤ p)
    (mulP : BitSliceVec p → BitSliceVec p → BitSliceVec (2 * p))
    (hMul : ∀ x y, mulP x y = bsPolyMulSchoolbook x y)
    (a b : BitSliceVec m) :
    bsPadMul hm mulP a b = bsPolyMulSchoolbook a b := by
  apply getSlot_ext
  intro s
  have hlen : (pMul (getSlot a s) (getSlot b s)).val.length ≤ 2 * m := by
    apply trim_length_le_of_coeff_false (pMul (getSlot a s) (getSlot b s)).isTrim
    intro k hk
    rw [coeff_pMul]
    apply xorRange_zero_l4b
    intro i hi
    by_cases him : i < m
    · have hkm : ¬ (k - i < m) := by omega
      have hb0 : coeff (getSlot b s).val (k - i) = false := by
        rw [coeff_getSlot]; simp only [hkm, ↓reduceDIte]
      simp [hb0]
    · have ha0 : coeff (getSlot a s).val i = false := by
        rw [coeff_getSlot]; simp only [him, ↓reduceDIte]
      simp [ha0]
  have hp : getSlot (mulP (bsZeroPad hm a) (bsZeroPad hm b)) s = pMul (getSlot a s) (getSlot b s) := by
    rw [hMul, getSlot_bsPolyMulSchoolbook, getSlot_bsZeroPad, getSlot_bsZeroPad]
  apply F2Poly.ext
  intro k
  rw [coeff_getSlot, getSlot_bsPolyMulSchoolbook]
  by_cases hk : k < 2 * m
  · simp only [hk, ↓reduceDIte, bsPadMul]
    have hpk := congrArg (fun q => coeff q.val k) hp
    rw [coeff_getSlot] at hpk
    simpa [show k < 2 * p by omega] using hpk
  · simp only [hk, ↓reduceDIte]
    symm
    exact coeff_eq_false_of_ge _ (by omega)

/-! ## 3. Generic Sparse-Tap Bit-Sliced Modular Reduction `bsReduce` & Homomorphisms -/

/-- Truncate `BitSliceVec n` to low `m ≤ n` bit planes. -/
def bsTrunc {n : Nat} (m : Nat) (hm : m ≤ n) (v : BitSliceVec n) : BitSliceVec m :=
  fun k => v ⟨k.val, by omega⟩

/-- One reduction step eliminating bit-plane `d` (`m ≤ d < 2 * m`) modulo `f = X^m + r`. -/
def bsReduceStep (m : Nat) (r : F2Poly) (d : Nat) (hd : m ≤ d ∧ d < 2 * m)
    (v : BitSliceVec (2 * m)) : BitSliceVec (2 * m) :=
  let hi := v ⟨d, hd.2⟩
  fun p =>
    if p.val = d then lane4Zero
    else if d - m ≤ p.val ∧ p.val < d ∧ coeff r.val (p.val - (d - m)) then
      lane4Xor (v p) hi
    else
      v p

private theorem getSlot_bsReduceStep (m : Nat) (r : F2Poly) (hr : r.val.length ≤ m)
    (d : Nat) (hd : m ≤ d ∧ d < 2 * m) (v : BitSliceVec (2 * m)) (s : Fin 256) :
    getSlot (bsReduceStep m r d hd v) s =
      if lane4GetBit (v ⟨d, hd.2⟩) s then
        pAdd (getSlot v s) (pShiftX (d - m) (pAdd (pPowX m) r))
      else
        getSlot v s := by
  apply F2Poly.ext
  intro k
  rw [coeff_getSlot]
  by_cases hk : k < 2 * m
  · simp only [hk, ↓reduceDIte]
    unfold bsReduceStep
    dsimp only
    cases hhi : lane4GetBit (v ⟨d, hd.2⟩) s
    · simp only [Bool.false_eq_true, ↓reduceIte, coeff_getSlot, hk, ↓reduceDIte]
      by_cases hkd : k = d
      · simp only [hkd, ↓reduceIte, lane4GetBit_zero]; rw [← hkd] at *; exact hhi.symm
      · simp only [hkd, ↓reduceIte]
        by_cases hkt : d - m ≤ k ∧ k < d ∧ coeff r.val (k - (d - m)) = true
        · simp only [hkt, and_self, ↓reduceIte, lane4GetBit_xor, hhi, Bool.xor_false]
        · simp only [hkt, ↓reduceIte]
    · simp only [↓reduceIte, coeff_pAdd, coeff_pShiftX, coeff_pPowX, coeff_getSlot, hk, ↓reduceDIte]
      by_cases hkd : k = d
      · simp only [hkd, ↓reduceIte, lane4GetBit_zero]
        have hdm : d - m ≤ d := by omega
        have hsub : d - (d - m) = m := by omega
        have hrf : coeff r.val m = false := coeff_eq_false_of_ge r.val hr
        simp [hdm, hsub, hhi, hrf]
      · simp only [hkd, ↓reduceIte]
        by_cases hlt : d - m ≤ k
        · simp only [hlt, ↓reduceIte]
          by_cases hkgt : d < k
          · have hneqm : k - (d - m) ≠ m := by omega
            have hrge : r.val.length ≤ k - (d - m) := by omega
            have hrf : coeff r.val (k - (d - m)) = false := coeff_eq_false_of_ge r.val hrge
            simp [hneqm, hrf]
          · have hkdlt : k < d := by omega
            have hneqm : k - (d - m) ≠ m := by omega
            by_cases htap : coeff r.val (k - (d - m)) = true
            · have hcond : d - m ≤ k ∧ k < d ∧ coeff r.val (k - (d - m)) = true := ⟨hlt, hkdlt, htap⟩
              simp only [hcond, and_self, ↓reduceIte, lane4GetBit_xor, hhi, decide_eq_false hneqm,
                Bool.false_xor]
            · have htapf : coeff r.val (k - (d - m)) = false := by
                cases h : coeff r.val (k - (d - m)) <;> simp_all
              simp [hneqm, htapf]
        · simp [hlt]
  · simp only [hk, ↓reduceDIte]
    cases hhi : lane4GetBit (v ⟨d, hd.2⟩) s
    · simp only [Bool.false_eq_true, ↓reduceIte, coeff_getSlot, hk, ↓reduceDIte]
    · simp only [↓reduceIte, coeff_pAdd, coeff_pShiftX, coeff_pPowX, coeff_getSlot, hk, ↓reduceDIte]
      by_cases hlt : d - m ≤ k
      · have hneqm : k - (d - m) ≠ m := by omega
        have hrge : r.val.length ≤ k - (d - m) := by omega
        have hrf : coeff r.val (k - (d - m)) = false := coeff_eq_false_of_ge r.val hrge
        simp [hlt, hneqm, hrf]
      · simp [hlt]

private theorem pMod_self_eq_zero (f : F2Poly) (hf : f ≠ pZero) :
    pMod f f hf = pZero := by
  have hpz : pZero.val.length < f.val.length := by
    have hpos : 0 < f.val.length := by
      cases hfv : f.val with
      | nil => exact absurd (by cases f; subst hfv; rfl) hf
      | cons _ _ => simp
    simpa [pZero] using hpos
  exact pMod_unique hf (by rw [pMul_one, pAdd_zero]) hpz

private theorem pMod_bsReduceStep (m : Nat) (r : F2Poly) (hr : r.val.length ≤ m)
    (f : F2Poly) (hfDef : f = pAdd (pPowX m) r) (hf : f ≠ pZero)
    (d : Nat) (hd : m ≤ d ∧ d < 2 * m) (v : BitSliceVec (2 * m)) (s : Fin 256) :
    pMod (getSlot (bsReduceStep m r d hd v) s) f hf = pMod (getSlot v s) f hf := by
  rw [getSlot_bsReduceStep m r hr d hd v s]
  cases lane4GetBit (v ⟨d, hd.2⟩) s
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    rw [← hfDef, pShiftX_eq_pMul_pPowX, pMod_pAdd, pMul_comm, ← pMod_pMul_left,
      pMod_self_eq_zero f hf, zero_pMul]
    have hpz_mod : pMod pZero f hf = pZero := by
      apply pMod_eq_self hf
      have hpos : 0 < f.val.length := by
        cases hfv : f.val with
        | nil => exact absurd (by cases f; subst hfv; rfl) hf
        | cons _ _ => simp
      simpa [pZero] using hpos
    rw [hpz_mod, pAdd_zero]

private theorem bsReduceStep_zero_above (m : Nat) (r : F2Poly)
    (d : Nat) (hd : m ≤ d ∧ d < 2 * m) (v : BitSliceVec (2 * m))
    (hZero : ∀ p : Fin (2 * m), d + 1 ≤ p.val → v p = lane4Zero) :
    ∀ p : Fin (2 * m), d ≤ p.val → bsReduceStep m r d hd v p = lane4Zero := by
  intro p hp
  unfold bsReduceStep
  by_cases hpd : p.val = d
  · simp [hpd]
  · have hnot : ¬ (d - m ≤ p.val ∧ p.val < d ∧ coeff r.val (p.val - (d - m)) = true) := by omega
    simp only [hpd, ↓reduceIte, hnot]
    exact hZero p (by omega)

/-- Downward reduction loop over degrees `m + k - 1, ..., m`. -/
def bsReduceAux (m : Nat) (r : F2Poly) : (k : Nat) → k ≤ m → BitSliceVec (2 * m) → BitSliceVec (2 * m)
  | 0, _, v => v
  | k + 1, hk, v =>
      let v' := bsReduceStep m r (m + k) ⟨by omega, by omega⟩ v
      bsReduceAux m r k (by omega) v'

private theorem bsReduceAux_spec (m : Nat) (r : F2Poly) (hr : r.val.length ≤ m)
    (f : F2Poly) (hfDef : f = pAdd (pPowX m) r) (hf : f ≠ pZero) :
    ∀ (k : Nat) (hk : k ≤ m) (v : BitSliceVec (2 * m)),
      (∀ p : Fin (2 * m), m + k ≤ p.val → v p = lane4Zero) →
      (∀ s : Fin 256, pMod (getSlot (bsReduceAux m r k hk v) s) f hf = pMod (getSlot v s) f hf) ∧
      (∀ p : Fin (2 * m), m ≤ p.val → bsReduceAux m r k hk v p = lane4Zero)
  | 0, hk, v, hZero => by
      refine ⟨fun _ => rfl, fun p hp => hZero p (by omega)⟩
  | k + 1, hk, v, hZero => by
      let v' := bsReduceStep m r (m + k) ⟨by omega, by omega⟩ v
      have hZero' : ∀ p : Fin (2 * m), m + k ≤ p.val → v' p = lane4Zero :=
        bsReduceStep_zero_above m r (m + k) ⟨by omega, by omega⟩ v (fun p hp => hZero p (by omega))
      have ih := bsReduceAux_spec m r hr f hfDef hf k (by omega) v' hZero'
      refine ⟨fun s => ?_, ih.2⟩
      dsimp only [bsReduceAux]
      rw [ih.1 s, pMod_bsReduceStep m r hr f hfDef hf (m + k) ⟨by omega, by omega⟩ v s]

/-- Full generic sparse-tap modular reduction `BitSliceVec (2 * m) → BitSliceVec m`. -/
def bsReduce (m : Nat) (r : F2Poly) (v : BitSliceVec (2 * m)) : BitSliceVec m :=
  bsTrunc m (by omega) (bsReduceAux m r m (Nat.le_refl m) v)

theorem getSlotMod_bsReduce (m : Nat) (r : F2Poly) (hr : r.val.length ≤ m)
    (f : F2Poly) (hfLen : f.val.length = m + 1) (hfDef : f = pAdd (pPowX m) r)
    (v : BitSliceVec (2 * m)) (s : Fin 256) :
    let hfnz : f ≠ pZero := fun hz => by
      have h0 := congrArg (fun p => p.val.length) hz
      have hpz : pZero.val.length = 0 := rfl
      rw [hfLen, hpz] at h0
      omega
    (getSlotMod f hfLen (bsReduce m r v) s).poly = pMod (getSlot v s) f hfnz := by
  intro hfnz
  have hSpec := bsReduceAux_spec m r hr f hfDef hfnz m (Nat.le_refl m) v
    (fun p hp => absurd p.isLt (by omega))
  have hTruncEq : getSlot (bsReduce m r v) s =
      getSlot (bsReduceAux m r m (Nat.le_refl m) v) s := by
    apply F2Poly.ext
    intro k
    rw [coeff_getSlot, coeff_getSlot]
    by_cases hkm : k < m
    · have hk2 : k < 2 * m := by omega
      simp [bsReduce, bsTrunc, hkm, hk2]
    · by_cases hk2 : k < 2 * m
      · have hmk : m ≤ (⟨k, hk2⟩ : Fin (2 * m)).val := by dsimp; omega
        have hz := hSpec.2 ⟨k, hk2⟩ hmk
        simp [hkm, hk2, hz, lane4GetBit_zero]
      · simp [hkm, hk2]
  change getSlot (bsReduce m r v) s = pMod (getSlot v s) f hfnz
  rw [← hSpec.1 s, ← hTruncEq]
  symm
  apply pMod_eq_self hfnz
  have hlen := getSlot_length_le (bsReduce m r v) s
  rw [hfLen]
  omega

/-! ## 4. Bit-Sliced Field Multiplication, Scalar Multiplication, & Frobenius Squaring -/

/-- Bit-sliced `GF(2^m)` field multiplication via Karatsuba + generic sparse-tap reduction. -/
def bsMulMod (m : Nat) (r : F2Poly) (a b : BitSliceVec m) : BitSliceVec m :=
  bsReduce m r (bsPolyMulKaratsuba m a b)

theorem getSlotMod_bsMulMod (m : Nat) (r : F2Poly) (hr : r.val.length ≤ m)
    (f : F2Poly) (hfLen : f.val.length = m + 1) (hfDef : f = pAdd (pPowX m) r)
    (hirr : IsIrreducible f) (a b : BitSliceVec m) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hfLen (bsMulMod m r a b) s =
      getSlotMod f hfLen a s * getSlotMod f hfLen b s := by
  apply GF2Mod.ext
  unfold bsMulMod
  rw [getSlotMod_bsReduce m r hr f hfLen hfDef, bsPolyMulKaratsuba_eq_schoolbook,
    getSlot_bsPolyMulSchoolbook]
  rfl

/-- Constant-time scalar bitmask (`0` or `~~~0 : UInt64`, matching `ct_bit_to_mask_u64`). -/
def ctBarrierU64 (x : UInt64) : UInt64 := x

def ctBitToMaskU64 (bit : Bool) : UInt64 :=
  ctBarrierU64 (0 - if bit then 1 else 0)

private theorem u64_getLsbD_ctBitToMaskU64 (bit : Bool) (i : Nat) (hi : i < 64) :
    (ctBitToMaskU64 bit).toBitVec.getLsbD i = bit := by
  cases bit
  · simp [ctBitToMaskU64, ctBarrierU64]
  · have hall : ∀ k : Fin 64, (ctBitToMaskU64 true).toBitVec.getLsbD k.val = true := by decide
    exact hall ⟨i, hi⟩

/-- Broadcast a scalar `GF2Mod f` across all 256 slots (used in `bs_mul_scalar_const`). -/
def bsBroadcast {m : Nat} (c : F2Poly) : BitSliceVec m :=
  fun k => lane4Splat (ctBitToMaskU64 (coeff c.val k.val))

theorem getSlotMod_bsBroadcast (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (c : GF2Mod f) (s : Fin 256) :
    getSlotMod f hfLen (bsBroadcast c.poly) s = c := by
  apply GF2Mod.ext
  apply F2Poly.ext
  intro k
  change coeff (getSlot (bsBroadcast c.poly) s).val k = coeff c.poly.val k
  rw [coeff_getSlot]
  by_cases hk : k < m
  · simp only [hk, ↓reduceDIte, bsBroadcast, lane4GetBit_splat]
    exact u64_getLsbD_ctBitToMaskU64 _ _ (Nat.mod_lt _ (by decide))
  · simp only [hk, ↓reduceDIte]
    symm
    have hlen : c.poly.val.length ≤ m := by have h := c.lt; omega
    exact coeff_eq_false_of_ge c.poly.val (by omega)

/-- Bit-sliced scalar multiplication `a * c` across all 256 slots (`bs_mul_scalar_const`). -/
def bsMulScalar (m : Nat) (r : F2Poly) {f : F2Poly} (a : BitSliceVec m) (c : GF2Mod f) :
    BitSliceVec m :=
  bsMulMod m r a (bsBroadcast c.poly)

theorem getSlotMod_bsMulScalar (m : Nat) (r : F2Poly) (hr : r.val.length ≤ m)
    (f : F2Poly) (hfLen : f.val.length = m + 1) (hfDef : f = pAdd (pPowX m) r)
    (hirr : IsIrreducible f) (a : BitSliceVec m) (c : GF2Mod f) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hfLen (bsMulScalar m r a c) s = getSlotMod f hfLen a s * c := by
  unfold bsMulScalar
  rw [getSlotMod_bsMulMod m r hr f hfLen hfDef hirr, getSlotMod_bsBroadcast f hfLen c s]

/-- Frobenius spread (`X^b ↦ X^{2b}`) over bit planes (`0` at odd planes). -/
def bsSpread {m : Nat} (a : BitSliceVec m) : BitSliceVec (2 * m) :=
  fun k => if h : k.val % 2 = 0 then a ⟨k.val / 2, by omega⟩ else lane4Zero

private def xorSpan (g : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => false
  | lo, len + 1 => xor (xorSpan g lo len) (g (lo + len))

private theorem xorSpan_shift (g : Nat → Bool) (lo len : Nat) :
    xorSpan g lo (len + 1) = xor (g lo) (xorSpan g (lo + 1) len) := by
  induction len generalizing lo with
  | zero =>
      simp [xorSpan]
  | succ k ih =>
      have h1 : xorSpan g lo (k + 2) = xor (xorSpan g lo (k + 1)) (g (lo + (k + 1))) := rfl
      have h2 : xorSpan g (lo + 1) (k + 1) = xor (xorSpan g (lo + 1) k) (g (lo + 1 + k)) := rfl
      rw [h1, ih lo, h2]
      have hidx : lo + 1 + k = lo + (k + 1) := by omega
      rw [hidx]
      cases g lo <;> cases xorSpan g (lo + 1) k <;> cases g (lo + (k + 1)) <;> rfl

private theorem xorRange_eq_xorSpan (g : Nat → Bool) (n : Nat) :
    xorRange n g = xorSpan g 0 n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [xorRange, xorSpan, ih]

private theorem xorSpan_self_pair (c : Nat → Bool) (k lo len : Nat) (hsum : 2 * lo + len = k + 1) :
    xorSpan (fun i => c i && c (k - i)) lo len =
      if k % 2 = 0 ∧ lo ≤ k / 2 then c (k / 2) else false := by
  induction len using Nat.strongRecOn generalizing lo with
  | ind len ih =>
      match len with
      | 0 =>
          have hnot : ¬ (k % 2 = 0 ∧ lo ≤ k / 2) := by omega
          simp [xorSpan, hnot]
      | 1 =>
          have hk : k = 2 * lo := by omega
          have hev : k % 2 = 0 := by omega
          have hdiv : k / 2 = lo := by omega
          have hsub : k - lo = lo := by omega
          simp [xorSpan, hev, hdiv, hsub, Bool.and_self]
      | n + 2 =>
          rw [xorSpan_shift]
          have hsplit : xorSpan (fun i => c i && c (k - i)) (lo + 1) (n + 1) =
              xor (xorSpan (fun i => c i && c (k - i)) (lo + 1) n)
                  (c (lo + 1 + n) && c (k - (lo + 1 + n))) := rfl
          rw [hsplit]
          have hright : lo + 1 + n = k - lo := by omega
          have hright2 : k - (k - lo) = lo := by omega
          rw [hright, hright2]
          have ih' := ih n (by omega) (lo + 1) (by omega)
          rw [ih']
          have hpair : ∀ x : Bool, xor (c lo && c (k - lo)) (xor x (c (k - lo) && c lo)) = x := by
            intro x; cases c lo <;> cases c (k - lo) <;> cases x <;> rfl
          rw [hpair]
          by_cases hev : k % 2 = 0
          · have h1 : lo ≤ k / 2 := by omega
            have h2 : lo + 1 ≤ k / 2 := by omega
            simp [hev, h1, h2]
          · simp [hev]

theorem pMul_self_coeff (a : F2Poly) (k : Nat) :
    coeff (pMul a a).val k = if k % 2 = 0 then coeff a.val (k / 2) else false := by
  rw [coeff_pMul, xorRange_eq_xorSpan]
  have h := xorSpan_self_pair (fun i => coeff a.val i) k 0 (k + 1) (by omega)
  simpa using h

theorem getSlot_bsSpread {m : Nat} (a : BitSliceVec m) (s : Fin 256) :
    getSlot (bsSpread a) s = pMul (getSlot a s) (getSlot a s) := by
  apply F2Poly.ext
  intro k
  rw [coeff_getSlot, pMul_self_coeff]
  by_cases hkm : k < 2 * m
  · simp only [hkm, ↓reduceDIte, bsSpread]
    by_cases hp : k % 2 = 0
    · have hhalf : k / 2 < m := by omega
      simp [hp, coeff_getSlot, hhalf]
    · simp [hp, lane4GetBit_zero]
  · simp only [hkm, ↓reduceDIte]
    symm
    by_cases hp : k % 2 = 0
    · have hhalf : ¬ (k / 2 < m) := by omega
      have hfalse : coeff (getSlot a s).val (k / 2) = false := by
        rw [coeff_getSlot]; simp [hhalf]
      simp [hp, hfalse]
    · simp [hp]

/-- Generic bit-sliced Frobenius squaring (`BitSliceVec m → BitSliceVec m`). -/
def bsSq (m : Nat) (r : F2Poly) (a : BitSliceVec m) : BitSliceVec m :=
  bsReduce m r (bsSpread a)

theorem getSlotMod_bsSq (m : Nat) (r : F2Poly) (hr : r.val.length ≤ m)
    (f : F2Poly) (hfLen : f.val.length = m + 1) (hfDef : f = pAdd (pPowX m) r)
    (hirr : IsIrreducible f) (a : BitSliceVec m) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hfLen (bsSq m r a) s = frob (getSlotMod f hfLen a s) := by
  apply GF2Mod.ext
  unfold bsSq
  rw [getSlotMod_bsReduce m r hr f hfLen hfDef, getSlot_bsSpread]
  rfl

/-! ## 5. Concrete Production Field Profiles (`0x9` / `0x125` / `F5`) & `bsSq151Fast` -/

def r0x9 : F2Poly := pAdd (pPowX 3) pOne
def r173 : F2Poly := pAdd (pAdd (pAdd (pPowX 8) (pPowX 5)) (pPowX 2)) pOne
def r5 : F2Poly := pAdd (pPowX 2) pOne

theorem r0x9_len : r0x9.val.length ≤ 31 := by decide
theorem r0x9_len_151 : r0x9.val.length ≤ 151 := by decide
theorem r173_len : r173.val.length ≤ 173 := by decide
theorem r5_len : r5.val.length ≤ 5 := by decide

theorem polyF31_eq_tap : polyF31 = pAdd (pPowX 31) r0x9 := by
  unfold polyF31 polyTrinomial0x9 r0x9; rw [pAdd_assoc]

theorem polyF151_eq_tap : polyF151 = pAdd (pPowX 151) r0x9 := by
  unfold polyF151 polyTrinomial0x9 r0x9; rw [pAdd_assoc]

theorem polyF173_eq_tap : polyF173 = pAdd (pPowX 173) r173 := by
  unfold polyF173 r173; simp only [pAdd_assoc]

theorem polyF5_eq_tap : polyF5 = pAdd (pPowX 5) r5 := by
  unfold polyF5 r5; rw [pAdd_assoc]

private theorem polyTrinomial0x9_len_fast {m : Nat} (hm : 4 ≤ m) :
    (polyTrinomial0x9 m).val.length = m + 1 := by
  have hc : ∀ k, coeff (polyTrinomial0x9 m).val k =
      xor (xor (decide (k = m)) (decide (k = 3))) (decide (k = 0)) := by
    intro k
    unfold polyTrinomial0x9
    rw [coeff_pAdd, coeff_pAdd, coeff_pPowX, coeff_pPowX]
    congr 1
    cases k with | zero => rfl | succ _ => simp [pOne, coeff]
  have hle : (polyTrinomial0x9 m).val.length ≤ m + 1 := by
    apply trim_length_le_of_coeff_false (polyTrinomial0x9 m).isTrim (m + 1)
    intro k hk; rw [hc k]; simp [show k ≠ m by omega, show k ≠ 3 by omega, show k ≠ 0 by omega]
  have hge : m + 1 ≤ (polyTrinomial0x9 m).val.length := by
    by_cases h : m + 1 ≤ (polyTrinomial0x9 m).val.length
    · exact h
    · exfalso
      have hf := coeff_eq_false_of_ge (polyTrinomial0x9 m).val (k := m) (by omega)
      rw [hc m] at hf
      simp [show m ≠ 3 by omega, show m ≠ 0 by omega] at hf
  omega

theorem polyF31_len : polyF31.val.length = 32 := polyTrinomial0x9_len_fast (by decide)
theorem polyF151_len : polyF151.val.length = 152 := polyTrinomial0x9_len_fast (by decide)
theorem polyF173_len : polyF173.val.length = 174 := by
  have hc : ∀ k, coeff polyF173.val k =
      xor (xor (xor (xor (decide (k = 173)) (decide (k = 8))) (decide (k = 5))) (decide (k = 2))) (decide (k = 0)) := by
    intro k
    unfold polyF173
    rw [coeff_pAdd, coeff_pAdd, coeff_pAdd, coeff_pAdd, coeff_pPowX, coeff_pPowX, coeff_pPowX, coeff_pPowX]
    congr 1
    cases k with | zero => rfl | succ _ => simp [pOne, coeff]
  have hle : polyF173.val.length ≤ 174 := by
    apply trim_length_le_of_coeff_false polyF173.isTrim 174
    intro k hk; rw [hc k]
    simp [show k ≠ 173 by omega, show k ≠ 8 by omega, show k ≠ 5 by omega, show k ≠ 2 by omega, show k ≠ 0 by omega]
  have hge : 174 ≤ polyF173.val.length := by
    by_cases h : 174 ≤ polyF173.val.length
    · exact h
    · exfalso
      have hf := coeff_eq_false_of_ge polyF173.val (k := 173) (by omega)
      rw [hc 173] at hf
      simp at hf
  omega
theorem polyF5_len : polyF5.val.length = 6 := by decide

/-- Closed-form `(M = 151, RED = 0x9)` fast bit-sliced squaring (`gabidulin_bitsliced_ct.rs:467-490`). -/
def bsSq151Fast (a : BitSliceVec 151) : BitSliceVec 151 :=
  fun k =>
    if k.val = 0 then a ⟨0, by decide⟩
    else if k.val = 1 then lane4Xor (a ⟨76, by decide⟩) (a ⟨150, by decide⟩)
    else if k.val = 2 then a ⟨1, by decide⟩
    else if k.val = 4 then lane4Xor (lane4Xor (a ⟨2, by decide⟩) (a ⟨76, by decide⟩)) (a ⟨150, by decide⟩)
    else if k.val = 149 then a ⟨150, by decide⟩
    else if k.val % 2 = 1 then a ⟨(k.val + 151) / 2, by omega⟩
    else lane4Xor (a ⟨k.val / 2, by omega⟩) (a ⟨(k.val + 148) / 2, by omega⟩)

private theorem coeff_getSlot_bsSq151Fast (a : BitSliceVec 151) (s : Fin 256) (k : Nat) :
    coeff (getSlot (bsSq151Fast a) s).val k =
      if k < 151 then
        let cA : Nat → Bool := fun j => coeff (getSlot a s).val j
        if k = 0 then cA 0
        else if k = 1 then xor (cA 76) (cA 150)
        else if k = 2 then cA 1
        else if k = 4 then xor (xor (cA 2) (cA 76)) (cA 150)
        else if k = 149 then cA 150
        else if k % 2 = 1 then cA ((k + 151) / 2)
        else xor (cA (k / 2)) (cA ((k + 148) / 2))
      else false := by
  rw [coeff_getSlot]
  by_cases hk : k < 151
  · simp only [hk, ↓reduceDIte, ↓reduceIte]
    unfold bsSq151Fast
    dsimp only
    by_cases h0 : k = 0
    · subst h0; simp [coeff_getSlot]
    · by_cases h1 : k = 1
      · subst h1; simp [lane4GetBit_xor, coeff_getSlot]
      · by_cases h2 : k = 2
        · subst h2; simp [coeff_getSlot]
        · by_cases h4 : k = 4
          · subst h4; simp [lane4GetBit_xor, coeff_getSlot]
          · by_cases h149 : k = 149
            · subst h149; simp [coeff_getSlot]
            · by_cases hp : k % 2 = 1
              · have hlt : (k + 151) / 2 < 151 := by omega
                simp [h0, h1, h2, h4, h149, hp, coeff_getSlot, hlt]
              · have hlt1 : k / 2 < 151 := by omega
                have hlt2 : (k + 148) / 2 < 151 := by omega
                simp [h0, h1, h2, h4, h149, hp, lane4GetBit_xor, coeff_getSlot, hlt1, hlt2]
  · simp only [hk, ↓reduceDIte, ↓reduceIte]

private theorem f2_sq_151_identity (A R Q : F2Poly)
    (hA_hi : ∀ j, 151 ≤ j → coeff A.val j = false)
    (hQ_coeff : ∀ j, coeff Q.val j =
      if j = 1 then xor (coeff A.val 76) (coeff A.val 150)
      else if j = 149 then coeff A.val 150
      else if j % 2 = 1 ∧ j < 150 then coeff A.val ((j + 151) / 2)
      else false)
    (hR_coeff : ∀ k, coeff R.val k =
      if k < 151 then
        if k = 0 then coeff A.val 0
        else if k = 1 then xor (coeff A.val 76) (coeff A.val 150)
        else if k = 2 then coeff A.val 1
        else if k = 4 then xor (xor (coeff A.val 2) (coeff A.val 76)) (coeff A.val 150)
        else if k = 149 then coeff A.val 150
        else if k % 2 = 1 then coeff A.val ((k + 151) / 2)
        else xor (coeff A.val (k / 2)) (coeff A.val ((k + 148) / 2))
      else false) :
    pMul A A = pAdd (pMul polyF151 Q) R := by
  have hQ_even : ∀ j, j % 2 = 0 → coeff Q.val j = false := by
    intro j hj
    rw [hQ_coeff j]
    simp [show j ≠ 1 by omega, show j ≠ 149 by omega, hj]
  have hmul_f : pMul polyF151 Q = pAdd (pAdd (pShiftX 151 Q) (pShiftX 3 Q)) Q := by
    unfold polyF151 polyTrinomial0x9
    rw [pMul_right_distrib, pMul_right_distrib, one_pMul, ← pShiftX_eq_pMul_pPowX,
      ← pShiftX_eq_pMul_pPowX]
  apply F2Poly.ext
  intro k
  rw [pMul_self_coeff, coeff_pAdd, hmul_f, coeff_pAdd, coeff_pAdd, coeff_pShiftX, coeff_pShiftX,
    hR_coeff k]
  by_cases hk : k < 151
  · simp only [hk, ↓reduceIte, show ¬ (151 ≤ k) by omega, Bool.false_xor]
    by_cases hp : k % 2 = 0
    · rw [hQ_even k hp, Bool.xor_false]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk2 : k = 2
        · subst hk2; simp
        · by_cases hk4 : k = 4
          · subst hk4
            have hq1 : coeff Q.val 1 = xor (coeff A.val 76) (coeff A.val 150) := by
              rw [hQ_coeff]; simp
            simp only [show 3 ≤ 4 by decide, ↓reduceIte, hq1,
              show ¬ ((4 : Nat) = 0) by decide, show ¬ ((4 : Nat) = 1) by decide,
              show ¬ ((4 : Nat) = 2) by decide]
            cases coeff A.val 2 <;> cases coeff A.val 76 <;> cases coeff A.val 150 <;> rfl
          · have h3 : 3 ≤ k := by omega
            have hsub_odd : (k - 3) % 2 = 1 := by omega
            have hsub_lt : k - 3 < 150 := by omega
            have hsub_ne1 : k - 3 ≠ 1 := by omega
            have hsub_ne149 : k - 3 ≠ 149 := by omega
            have hqsub : coeff Q.val (k - 3) = coeff A.val ((k + 148) / 2) := by
              rw [hQ_coeff]
              simp [hsub_ne1, hsub_ne149, hsub_odd, hsub_lt,
                show (k - 3 + 151) / 2 = (k + 148) / 2 by omega]
            have hk1 : k ≠ 1 := by omega
            have hk149 : k ≠ 149 := by omega
            have hp1 : ¬ (k % 2 = 1) := by omega
            simp only [hp, ↓reduceIte, h3, hqsub, hk0, hk1, hk2, hk4, hk149]
            cases coeff A.val (k / 2) <;> cases coeff A.val ((k + 148) / 2) <;> rfl
    · have hp1 : k % 2 = 1 := by omega
      have hS3 : (if 3 ≤ k then coeff Q.val (k - 3) else false) = false := by
        by_cases h3 : 3 ≤ k
        · simp [h3, hQ_even (k - 3) (by omega)]
        · simp [h3]
      simp only [hp, ↓reduceIte, hS3, Bool.false_xor]
      by_cases hk1 : k = 1
      · subst hk1; rw [hQ_coeff]; simp
      · by_cases hk149 : k = 149
        · subst hk149; rw [hQ_coeff]; simp
        · have hk0 : k ≠ 0 := by omega
          have hk2 : k ≠ 2 := by omega
          have hk4 : k ≠ 4 := by omega
          have hk150 : k < 150 := by omega
          rw [hQ_coeff]
          simp [hk0, hk1, hk2, hk4, hk149, hp1, hk150]
  · simp only [hk, ↓reduceIte, Bool.xor_false]
    have hQk : coeff Q.val k = false := by
      rw [hQ_coeff]
      simp [show k ≠ 1 by omega, show k ≠ 149 by omega, show ¬ (k < 150) by omega]
    rw [hQk, Bool.xor_false]
    by_cases hk300 : k ≤ 300
    · have h151 : 151 ≤ k := by omega
      have h3 : 3 ≤ k := by omega
      simp only [h151, h3, ↓reduceIte]
      by_cases hp : k % 2 = 0
      · simp only [hp, ↓reduceIte]
        have hk3 : coeff Q.val (k - 3) = if k = 152 then coeff A.val 150 else false := by
          by_cases hk152 : k = 152
          · subst hk152; rw [hQ_coeff]; simp
          · rw [hQ_coeff]
            have hne1 : k - 3 ≠ 1 := by omega
            have hne149 : k - 3 ≠ 149 := by omega
            have hge150 : ¬ (k - 3 < 150) := by omega
            simp [hne1, hne149, hge150, hk152]
        by_cases hk152 : k = 152
        · subst hk152
          rw [hk3]
          have hq1 : coeff Q.val 1 = xor (coeff A.val 76) (coeff A.val 150) := by
            rw [hQ_coeff]; simp
          simp only [↓reduceIte, show (152 : Nat) - 151 = 1 by decide, hq1]
          cases coeff A.val 76 <;> cases coeff A.val 150 <;> rfl
        · simp only [hk3, hk152, ↓reduceIte, Bool.xor_false]
          by_cases hk300eq : k = 300
          · subst hk300eq; rw [hQ_coeff]; simp
          · have hsub1 : k - 151 ≠ 1 := by omega
            have hsub149 : k - 151 ≠ 149 := by omega
            have hsub_odd : (k - 151) % 2 = 1 := by omega
            have hsub_lt : k - 151 < 150 := by omega
            rw [hQ_coeff]
            simp [hsub1, hsub149, hsub_odd, hsub_lt, show (k - 151 + 151) / 2 = k / 2 by omega]
      · simp only [hp, ↓reduceIte, hQ_even (k - 151) (by omega), hQ_even (k - 3) (by omega)]
        rfl
    · have h151 : 151 ≤ k := by omega
      have h3 : 3 ≤ k := by omega
      have hge1 : ¬ (k - 151 < 150) := by omega
      have hge3 : ¬ (k - 3 < 150) := by omega
      have hne1_1 : k - 151 ≠ 1 := by omega
      have hne149_1 : k - 151 ≠ 149 := by omega
      have hne1_3 : k - 3 ≠ 1 := by omega
      have hne149_3 : k - 3 ≠ 149 := by omega
      have hq1 : coeff Q.val (k - 151) = false := by
        rw [hQ_coeff]; simp [hne1_1, hne149_1, hge1]
      have hq3 : coeff Q.val (k - 3) = false := by
        rw [hQ_coeff]; simp [hne1_3, hne149_3, hge3]
      simp only [h151, h3, hq1, hq3]
      by_cases hp : k % 2 = 0
      · simp [hp, hA_hi (k / 2) (by omega)]
      · simp [hp]

private theorem f2_sq_151_mod (A R Q : F2Poly)
    (hfnz : polyF151 ≠ pZero) (hR_len : R.val.length < polyF151.val.length)
    (hA_hi : ∀ j, 151 ≤ j → coeff A.val j = false)
    (hQ_coeff : ∀ j, coeff Q.val j =
      if j = 1 then xor (coeff A.val 76) (coeff A.val 150)
      else if j = 149 then coeff A.val 150
      else if j % 2 = 1 ∧ j < 150 then coeff A.val ((j + 151) / 2)
      else false)
    (hR_coeff : ∀ k, coeff R.val k =
      if k < 151 then
        if k = 0 then coeff A.val 0
        else if k = 1 then xor (coeff A.val 76) (coeff A.val 150)
        else if k = 2 then coeff A.val 1
        else if k = 4 then xor (xor (coeff A.val 2) (coeff A.val 76)) (coeff A.val 150)
        else if k = 149 then coeff A.val 150
        else if k % 2 = 1 then coeff A.val ((k + 151) / 2)
        else xor (coeff A.val (k / 2)) (coeff A.val ((k + 148) / 2))
      else false) :
    R = pMod (pMul A A) polyF151 hfnz :=
  (pMod_unique hfnz (f2_sq_151_identity A R Q hA_hi hQ_coeff hR_coeff) hR_len).symm

theorem getSlotMod_bsSq151Fast (a : BitSliceVec 151) (s : Fin 256) :
    letI : IsCharTwoField GF2_151 := instIsCharTwoFieldGF2Mod polyF151 polyF151_irreducible
    getSlotMod polyF151 polyF151_len (bsSq151Fast a) s =
      frob (getSlotMod polyF151 polyF151_len a s) := by
  apply GF2Mod.ext
  have hfnz : polyF151 ≠ pZero := fun hz => by
    have h0 := congrArg (fun p => p.val.length) hz
    have hpz : pZero.val.length = 0 := rfl
    rw [polyF151_len, hpz] at h0
    omega
  let qFn : Fin 150 → Bool := fun j =>
    if j.val = 1 then xor (coeff (getSlot a s).val 76) (coeff (getSlot a s).val 150)
    else if j.val = 149 then coeff (getSlot a s).val 150
    else if j.val % 2 = 1 then coeff (getSlot a s).val ((j.val + 151) / 2)
    else false
  let Q : F2Poly := ofRaw (List.ofFn qFn)
  have hQ_coeff : ∀ j, coeff Q.val j =
      if j = 1 then xor (coeff (getSlot a s).val 76) (coeff (getSlot a s).val 150)
      else if j = 149 then coeff (getSlot a s).val 150
      else if j % 2 = 1 ∧ j < 150 then coeff (getSlot a s).val ((j + 151) / 2)
      else false := by
    intro j
    dsimp only [Q]
    rw [coeff_ofRaw]
    by_cases hj : j < 150
    · change (List.ofFn qFn).getD j false = _
      have hlen : j < (List.ofFn qFn).length := by rw [List.length_ofFn]; exact hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, List.getElem_ofFn]
      dsimp only [qFn]
      by_cases h1 : j = 1
      · simp [h1]
      · by_cases h149 : j = 149
        · simp [h149]
        · simp [h1, h149, hj]
    · have hge : (List.ofFn qFn).length ≤ j := by rw [List.length_ofFn]; omega
      rw [coeff_eq_false_of_ge _ hge]
      simp [show j ≠ 1 by omega, show j ≠ 149 by omega, show ¬ (j % 2 = 1 ∧ j < 150) by omega]
  have hA_hi : ∀ j, 151 ≤ j → coeff (getSlot a s).val j = false := by
    intro j hj
    rw [coeff_getSlot]
    simp [show ¬ (j < 151) by omega]
  have hR_len : (getSlot (bsSq151Fast a) s).val.length < polyF151.val.length := by
    have hlen := getSlot_length_le (bsSq151Fast a) s
    rw [polyF151_len]; omega
  have hFrobPoly : ∀ (x : GF2_151),
      (letI : IsCharTwoField GF2_151 := instIsCharTwoFieldGF2Mod polyF151 polyF151_irreducible; frob x).poly =
        pMod (pMul x.poly x.poly) polyF151 hfnz := fun _ => rfl
  have hSlotPoly : ∀ (v : BitSliceVec 151),
      (getSlotMod polyF151 polyF151_len v s).poly = getSlot v s := fun _ => rfl
  rw [hFrobPoly, hSlotPoly, hSlotPoly]
  exact f2_sq_151_mod (getSlot a s) (getSlot (bsSq151Fast a) s) Q hfnz hR_len hA_hi hQ_coeff
    (coeff_getSlot_bsSq151Fast a s)

/-- Fast `(151, 0x9)` bit-sliced squaring is bit-for-bit identical to generic `bsSq 151 r0x9`. -/
theorem bsSq151Fast_eq_bsSq (a : BitSliceVec 151) :
    bsSq151Fast a = bsSq 151 r0x9 a := by
  apply getSlot_ext
  intro s
  have h1 := congrArg GF2Mod.poly (getSlotMod_bsSq151Fast a s)
  have h2 := congrArg GF2Mod.poly
    (getSlotMod_bsSq 151 r0x9 r0x9_len_151 polyF151 polyF151_len polyF151_eq_tap
      polyF151_irreducible a s)
  exact h1.trans h2.symm

/-! ## 6. Slot Insertion `bsPackSlot` & Constant-Time `GfWords` Operations -/

private def lane4SetBit (x : Lane4) (s : Fin 256) (b : Bool) : Lane4 :=
  let mask := lane4RangeMask s.val (s.val + 1)
  if b then lane4Or x mask else lane4And x (lane4Not mask)

private theorem lane4GetBit_setBit (x : Lane4) (s t : Fin 256) (b : Bool) :
    lane4GetBit (lane4SetBit x s b) t =
      if t = s then b else lane4GetBit x t := by
  unfold lane4SetBit
  by_cases hts : t = s
  · subst hts
    have hm : lane4GetBit (lane4RangeMask t.val (t.val + 1)) t = true := by
      rw [lane4GetBit_rangeMask]; simp
    cases b <;> simp [lane4GetBit_or, lane4GetBit_and, lane4GetBit_not, hm]
  · have hm : lane4GetBit (lane4RangeMask s.val (s.val + 1)) t = false := by
      rw [lane4GetBit_rangeMask]
      have hno : ¬ (s.val ≤ t.val ∧ t.val < s.val + 1) := by
        intro h; apply hts; exact Fin.ext (by omega)
      simp [hno]
    cases b <;> simp [hts, lane4GetBit_or, lane4GetBit_and, lane4GetBit_not, hm]

/-- Insert one `GF2Mod f` scalar element into slot `s : Fin 256` (`bs_pack_slot`). -/
def bsPackSlot {m : Nat} (v : BitSliceVec m) (s : Fin 256) (c : F2Poly) : BitSliceVec m :=
  fun k => lane4SetBit (v k) s (coeff c.val k.val)

theorem getSlotMod_bsPackSlot (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (v : BitSliceVec m) (s t : Fin 256) (c : GF2Mod f) :
    getSlotMod f hfLen (bsPackSlot v s c.poly) t =
      if t = s then c else getSlotMod f hfLen v t := by
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte]
    apply GF2Mod.ext
    apply F2Poly.ext
    intro k
    change coeff (getSlot (bsPackSlot v t c.poly) t).val k = coeff c.poly.val k
    rw [coeff_getSlot]
    by_cases hk : k < m
    · simp [hk, bsPackSlot, lane4GetBit_setBit]
    · have hc : c.poly.val.length ≤ m := by have h := c.lt; omega
      simp only [hk, ↓reduceDIte]
      exact (coeff_eq_false_of_ge c.poly.val (by omega)).symm
  · simp only [hts, ↓reduceIte]
    apply GF2Mod.ext
    apply F2Poly.ext
    intro k
    change coeff (getSlot (bsPackSlot v s c.poly) t).val k = coeff (getSlot v t).val k
    rw [coeff_getSlot, coeff_getSlot]
    by_cases hk : k < m
    · simp [hk, bsPackSlot, lane4GetBit_setBit, hts]
    · simp [hk]

/-- Packed 3-word `GfElem = [u64; 3]` representation (`h4_4_noise_xx_rs/src/gf_ct.rs:13-42`). -/
structure GfWords (m : Nat) where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  deriving DecidableEq, Repr

def gfWordsCoeff {m : Nat} (g : GfWords m) (k : Nat) : Bool :=
  if k < m then
    if k < 64 then g.w0.toBitVec.getLsbD k
    else if k < 128 then g.w1.toBitVec.getLsbD (k - 64)
    else if k < 192 then g.w2.toBitVec.getLsbD (k - 128)
    else false
  else false

def gfWordsToPoly {m : Nat} (g : GfWords m) : F2Poly :=
  ofRaw (List.ofFn (fun k : Fin m => gfWordsCoeff g k.val))

theorem coeff_gfWordsToPoly {m : Nat} (g : GfWords m) (k : Nat) :
    coeff (gfWordsToPoly g).val k = if k < m then gfWordsCoeff g k else false := by
  unfold gfWordsToPoly
  rw [coeff_ofRaw]
  by_cases hk : k < m
  · unfold coeff
    have hlen : k < (List.ofFn (fun j : Fin m => gfWordsCoeff g j.val)).length := by
      simpa [List.length_ofFn] using hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, List.getElem_ofFn]
    simp [hk]
  · have hge : (List.ofFn (fun j : Fin m => gfWordsCoeff g j.val)).length ≤ k := by
      simp [List.length_ofFn]; omega
    rw [coeff_eq_false_of_ge _ hge]
    simp [hk]

def gfWordsToMod (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1) (g : GfWords m) :
    GF2Mod f :=
  ⟨gfWordsToPoly g, by
    have hle : (gfWordsToPoly g).val.length ≤ m := by
      unfold gfWordsToPoly ofRaw
      have h := trim_length_le (List.ofFn (fun k : Fin m => gfWordsCoeff g k.val))
      rw [List.length_ofFn] at h
      exact h
    omega⟩

def gfWordsMask (_m : Nat) (bit : Bool) : UInt64 := ctBitToMaskU64 bit

def gfWordsCtNz {m : Nat} (g : GfWords m) : Bool :=
  (g.w0 ||| g.w1 ||| g.w2) != 0

def gfWordsCtEq {m : Nat} (a b : GfWords m) : Bool :=
  ((a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2)) == 0

def gfWordsCtSelect {m : Nat} (cond : Bool) (a b : GfWords m) : GfWords m :=
  let mask := ctBitToMaskU64 cond
  ⟨b.w0 ^^^ (mask &&& (a.w0 ^^^ b.w0)),
   b.w1 ^^^ (mask &&& (a.w1 ^^^ b.w1)),
   b.w2 ^^^ (mask &&& (a.w2 ^^^ b.w2))⟩

def gfWordsAndMask {m : Nat} (cond : Bool) (a : GfWords m) : GfWords m :=
  let mask := ctBitToMaskU64 cond
  ⟨a.w0 &&& mask, a.w1 &&& mask, a.w2 &&& mask⟩

/-- Bounded canonical invariant matching `GfElem` (`m ≤ 192` and unused high bits masked zero). -/
def GfWordsCanonical {m : Nat} (g : GfWords m) : Prop :=
  m ≤ 192 ∧
  (∀ k, m ≤ k ∧ k < 64 → g.w0.toBitVec.getLsbD k = false) ∧
  (∀ k, max m 64 ≤ k ∧ k < 128 → g.w1.toBitVec.getLsbD (k - 64) = false) ∧
  (∀ k, max m 128 ≤ k ∧ k < 192 → g.w2.toBitVec.getLsbD (k - 128) = false)

private theorem u64_eq_zero_iff_bits (x : UInt64) :
    x = 0 ↔ ∀ i, i < 64 → x.toBitVec.getLsbD i = false := by
  constructor
  · intro h i hi; subst h; simp
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using h i hi

private theorem or3_eq_zero_iff (a b c : UInt64) :
    (a ||| b ||| c) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [u64_eq_zero_iff_bits, u64_eq_zero_iff_bits, u64_eq_zero_iff_bits, u64_eq_zero_iff_bits]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;> have h' := h i hi <;>
      simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_false_iff] at h'
    · exact h'.1.1
    · exact h'.1.2
    · exact h'.2
  · rintro ⟨ha, hb, hc⟩ i hi
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_false_iff]
    exact ⟨⟨ha i hi, hb i hi⟩, hc i hi⟩

theorem gfWordsCtNz_iff (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (g : GfWords m) (hg : GfWordsCanonical g) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    gfWordsCtNz g = true ↔ gfWordsToMod f hfLen g ≠ 0 := by
  letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
  have hFalse : gfWordsCtNz g = false ↔ gfWordsToMod f hfLen g = 0 := by
    unfold gfWordsCtNz
    simp only [bne_eq_false_iff_eq, or3_eq_zero_iff]
    constructor
    · rintro ⟨hw0, hw1, hw2⟩
      apply GF2Mod.ext
      apply F2Poly.ext
      intro k
      change coeff (gfWordsToPoly g).val k = coeff pZero.val k
      rw [coeff_gfWordsToPoly, pZero, coeff_nil]
      by_cases hk : k < m
      · simp only [hk, ↓reduceIte, gfWordsCoeff, hw0, hw1, hw2, UInt64.toBitVec_zero, BitVec.getLsbD_zero]
        by_cases h64 : k < 64
        · simp [h64]
        · by_cases h128 : k < 128
          · simp [h64, h128]
          · by_cases h192 : k < 192
            · simp [h64, h128, h192]
            · simp [h64, h128, h192]
      · simp [hk]
    · intro hmod
      have hpoly : gfWordsToPoly g = pZero := congrArg GF2Mod.poly hmod
      rcases hg with ⟨hm192, hz0, hz1, hz2⟩
      have hk0 : ∀ k, k < m → gfWordsCoeff g k = false := by
        intro k hk
        have hc := congrArg (fun p => coeff p.val k) hpoly
        rw [coeff_gfWordsToPoly] at hc
        simpa [hk, pZero, coeff_nil] using hc
      refine ⟨(u64_eq_zero_iff_bits _).2 ?_, (u64_eq_zero_iff_bits _).2 ?_, (u64_eq_zero_iff_bits _).2 ?_⟩
      · intro i hi
        by_cases him : i < m
        · have h := hk0 i him; simpa [gfWordsCoeff, him, hi] using h
        · exact hz0 i ⟨by omega, hi⟩
      · intro i hi
        by_cases him : 64 + i < m
        · have h := hk0 (64 + i) him
          have h64 : ¬ (64 + i < 64) := by omega
          have h128 : 64 + i < 128 := by omega
          simpa [gfWordsCoeff, him, h64, h128] using h
        · have h := hz1 (64 + i) ⟨by omega, by omega⟩
          simpa using h
      · intro i hi
        by_cases him : 128 + i < m
        · have h := hk0 (128 + i) him
          have h64 : ¬ (128 + i < 64) := by omega
          have h128 : ¬ (128 + i < 128) := by omega
          have h192 : 128 + i < 192 := by omega
          simpa [gfWordsCoeff, him, h64, h128, h192] using h
        · have h := hz2 (128 + i) ⟨by omega, by omega⟩
          simpa using h
  constructor
  · intro ht heq; rw [hFalse.2 heq] at ht; cases ht
  · intro hne
    cases hnz : gfWordsCtNz g
    · exact absurd (hFalse.1 hnz) hne
    · rfl

theorem gfWordsCtEq_iff (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (a b : GfWords m) (ha : GfWordsCanonical a) (hb : GfWordsCanonical b) :
    gfWordsCtEq a b = true ↔ gfWordsToMod f hfLen a = gfWordsToMod f hfLen b := by
  unfold gfWordsCtEq
  simp only [beq_iff_eq, or3_eq_zero_iff]
  have xor_zero : ∀ x y : UInt64, (x ^^^ y) = 0 ↔ x = y := by
    intro x y
    rw [u64_eq_zero_iff_bits]
    constructor
    · intro h
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h' := h i hi
      rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor] at h'
      cases hx : x.toBitVec.getLsbD i <;> cases hy : y.toBitVec.getLsbD i <;> simp_all
    · intro h i hi; subst h; simp
  rw [xor_zero, xor_zero, xor_zero]
  constructor
  · rintro ⟨h0, h1, h2⟩
    apply GF2Mod.ext
    apply F2Poly.ext
    intro k
    change coeff (gfWordsToPoly a).val k = coeff (gfWordsToPoly b).val k
    rw [coeff_gfWordsToPoly, coeff_gfWordsToPoly]
    by_cases hk : k < m <;> simp [hk, gfWordsCoeff, h0, h1, h2]
  · intro heq
    have hpoly : gfWordsToPoly a = gfWordsToPoly b := congrArg GF2Mod.poly heq
    rcases ha with ⟨hm192, ha0, ha1, ha2⟩
    rcases hb with ⟨_, hb0, hb1, hb2⟩
    have hcoeff : ∀ k, k < m → gfWordsCoeff a k = gfWordsCoeff b k := by
      intro k hk
      have hc := congrArg (fun p => coeff p.val k) hpoly
      rw [coeff_gfWordsToPoly, coeff_gfWordsToPoly] at hc
      simpa [hk] using hc
    refine ⟨UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq ?_),
            UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq ?_),
            UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq ?_)⟩
    · intro i hi
      by_cases him : i < m
      · have h := hcoeff i him; simpa [gfWordsCoeff, him, hi] using h
      · rw [ha0 i ⟨by omega, hi⟩, hb0 i ⟨by omega, hi⟩]
    · intro i hi
      by_cases him : 64 + i < m
      · have h := hcoeff (64 + i) him
        simpa [gfWordsCoeff, him, show ¬ (64 + i < 64) by omega, show 64 + i < 128 by omega] using h
      · have ha' := ha1 (64 + i) ⟨by omega, by omega⟩
        have hb' := hb1 (64 + i) ⟨by omega, by omega⟩
        simpa using ha'.trans hb'.symm
    · intro i hi
      by_cases him : 128 + i < m
      · have h := hcoeff (128 + i) him
        simpa [gfWordsCoeff, him, show ¬ (128 + i < 64) by omega,
          show ¬ (128 + i < 128) by omega, show 128 + i < 192 by omega] using h
      · have ha' := ha2 (128 + i) ⟨by omega, by omega⟩
        have hb' := hb2 (128 + i) ⟨by omega, by omega⟩
        simpa using ha'.trans hb'.symm

private theorem u64_select_false (a b : UInt64) : b ^^^ (0 &&& (a ^^^ b)) = b := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp

private theorem u64_select_true (a b : UInt64) :
    b ^^^ (~~~(0 : UInt64) &&& (a ^^^ b)) = a := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_zero,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
    decide_true, Bool.not_false, Bool.true_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

theorem gfWordsCtSelect_eq (cond : Bool) {m : Nat} (a b : GfWords m) :
    gfWordsCtSelect cond a b = if cond then a else b := by
  unfold gfWordsCtSelect
  cases cond
  · have hm : ctBitToMaskU64 false = 0 := rfl
    simp only [hm, u64_select_false]; rfl
  · have hm : ctBitToMaskU64 true = ~~~(0 : UInt64) := by decide
    simp only [hm, u64_select_true]; rfl

theorem gfWordsToMod_ctSelect (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (cond : Bool) (a b : GfWords m) :
    gfWordsToMod f hfLen (gfWordsCtSelect cond a b) =
      if cond then gfWordsToMod f hfLen a else gfWordsToMod f hfLen b := by
  rw [gfWordsCtSelect_eq]
  cases cond <;> rfl

theorem gfWordsToMod_andMask (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (cond : Bool) (a : GfWords m) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    gfWordsToMod f hfLen (gfWordsAndMask cond a) =
      if cond then gfWordsToMod f hfLen a else 0 := by
  apply GF2Mod.ext
  apply F2Poly.ext
  intro k
  unfold gfWordsAndMask
  cases cond
  · have hm : ctBitToMaskU64 false = 0 := rfl
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    change coeff (gfWordsToPoly ⟨a.w0 &&& 0, a.w1 &&& 0, a.w2 &&& 0⟩).val k = coeff pZero.val k
    rw [coeff_gfWordsToPoly, pZero, coeff_nil]
    by_cases hk : k < m
    · simp only [hk, ↓reduceIte, gfWordsCoeff]
      by_cases h64 : k < 64
      · simp [h64]
      · by_cases h128 : k < 128
        · simp [h64, h128]
        · by_cases h192 : k < 192
          · simp [h64, h128, h192]
          · simp [h64, h128, h192]
    · simp [hk]
  · have hm : ctBitToMaskU64 true = ~~~(0 : UInt64) := by decide
    simp only [hm, ↓reduceIte]
    change coeff (gfWordsToPoly ⟨a.w0 &&& ~~~0, a.w1 &&& ~~~0, a.w2 &&& ~~~0⟩).val k =
      coeff (gfWordsToPoly a).val k
    rw [coeff_gfWordsToPoly, coeff_gfWordsToPoly]
    by_cases hk : k < m
    · simp only [hk, ↓reduceIte, gfWordsCoeff]
      by_cases h64 : k < 64
      · simp [h64]
      · by_cases h128 : k < 128
        · simp [h64, h128, show k - 64 < 64 by omega]
        · by_cases h192 : k < 192
          · simp [h64, h128, h192, show k - 128 < 64 by omega]
          · simp [h64, h128, h192]
    · simp [hk]

end InkPoolProofs.Bridge4Packed
