/-
  InkPool / Aliquot Phase 7 — Track 7B (Bridge-4 Packed 4-Word Bit-Sliced Decoder Refinement)
  Module: InkPoolProofs.Bridge4PackedLayer4A

  Layer 4A — 256-Way `Lane4` Bit-Plane Abstraction & Exact Slot Commutation:
  1. Reuses `InkPoolProofs.Bridge4GabidulinDecoder.Lane4` (with explicit isomorphism to
     `UInt64 × UInt64 × UInt64 × UInt64`) and defines `BitSliceVec m := Fin m → Lane4`.
  2. Defines slot-wise `F2Poly` extraction `getSlot` (`0..m-1` little-endian bit planes)
     and quotient-field extraction `getSlotMod` into `GF2Mod f` (matching `bs_unpack_slot`
     in `gabidulin_bitsliced_ct.rs:493-502`).
  3. Defines `bsZero`, `bsXor`, `bsAndMask`, `bsMaskSelect` (`(a &&& mask) ||| (b &&& ~~~mask)`),
     `bsSelectVec` (Rust `if_false ^ (mask & (if_true ^ if_false))`), `bsShl2`, `lane4RangeMask`,
     and `lane4VnMask`, proving exact slot-wise commutation with `getSlot` / `getSlotMod`,
     exact equality `bsSelectVec = bsMaskSelect`, and exact `lane4GetBit` specifications for
     `lane4RangeMask` and `lane4VnMask`.

  Pure Lean 4.36.0 core (`0` Mathlib, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
-/

import InkPoolProofs.Bridge4GF2Instances

namespace InkPoolProofs.Bridge4Packed

open InkPoolProofs.NybergAndTensor
open InkPoolProofs.Bridge4GabidulinDecoder
open InkPoolProofs.Bridge4GF2Instances

/-! ## 1. `Lane4` Quad-Word (`UInt64 × UInt64 × UInt64 × UInt64`) Primitives -/

abbrev Lane4Prod := UInt64 × UInt64 × UInt64 × UInt64

def lane4ToProd (x : Lane4) : Lane4Prod := (x.w0, x.w1, x.w2, x.w3)
def lane4OfProd (p : Lane4Prod) : Lane4 := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

theorem lane4_ofProd_toProd (x : Lane4) : lane4OfProd (lane4ToProd x) = x := by
  cases x; rfl

theorem lane4_toProd_ofProd (p : Lane4Prod) : lane4ToProd (lane4OfProd p) = p := by
  rcases p with ⟨a, b, c, d⟩; rfl

theorem lane4Ext {x y : Lane4}
    (h0 : x.w0 = y.w0) (h1 : x.w1 = y.w1) (h2 : x.w2 = y.w2) (h3 : x.w3 = y.w3) :
    x = y := by
  cases x; cases y; simp_all

def lane4Zero : Lane4 := ⟨0, 0, 0, 0⟩

def lane4Ones : Lane4 :=
  let all1 : UInt64 := ~~~(0 : UInt64)
  ⟨all1, all1, all1, all1⟩

def lane4Splat (v : UInt64) : Lane4 := ⟨v, v, v, v⟩

def lane4Xor (a b : Lane4) : Lane4 :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3⟩

def lane4And (a b : Lane4) : Lane4 :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3⟩

def lane4Or (a b : Lane4) : Lane4 :=
  ⟨a.w0 ||| b.w0, a.w1 ||| b.w1, a.w2 ||| b.w2, a.w3 ||| b.w3⟩

def lane4Not (a : Lane4) : Lane4 :=
  ⟨~~~a.w0, ~~~a.w1, ~~~a.w2, ~~~a.w3⟩

/-- Canonical bitwise constant-time select: `(a &&& mask) ||| (b &&& ~~~mask)`. -/
def lane4MaskSelect (mask a b : Lane4) : Lane4 :=
  lane4Or (lane4And a mask) (lane4And b (lane4Not mask))

/-- Rust `lane4_select_vec(mask, a, b) = b.xor(mask.and(a.xor(b)))` (`gabidulin_bitsliced_ct.rs:44-46`). -/
def lane4SelectVec (mask a b : Lane4) : Lane4 :=
  lane4Xor b (lane4And mask (lane4Xor a b))

private theorem u64_selectVec_eq_maskSelect (m a b : UInt64) :
    b ^^^ (m &&& (a ^^^ b)) = (a &&& m) ||| (b &&& ~~~m) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases m.toBitVec.getLsbD i <;> cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

/-- Rust's `b ^^^ (mask &&& (a ^^^ b))` is bit-for-bit equal to `(a &&& mask) ||| (b &&& ~~~mask)`. -/
theorem lane4SelectVec_eq_maskSelect (mask a b : Lane4) :
    lane4SelectVec mask a b = lane4MaskSelect mask a b := by
  unfold lane4SelectVec lane4MaskSelect lane4Xor lane4And lane4Or lane4Not
  exact lane4Ext
    (u64_selectVec_eq_maskSelect mask.w0 a.w0 b.w0)
    (u64_selectVec_eq_maskSelect mask.w1 a.w1 b.w1)
    (u64_selectVec_eq_maskSelect mask.w2 a.w2 b.w2)
    (u64_selectVec_eq_maskSelect mask.w3 a.w3 b.w3)

theorem lane4GetBit_zero (s : Fin 256) : lane4GetBit lane4Zero s = false := by
  unfold lane4GetBit lane4Zero
  have hq : s.val / 64 = 0 ∨ s.val / 64 = 1 ∨ s.val / 64 = 2 ∨ s.val / 64 = 3 := by omega
  rcases hq with h | h | h | h <;> simp [h]

theorem lane4GetBit_splat (v : UInt64) (s : Fin 256) :
    lane4GetBit (lane4Splat v) s = v.toBitVec.getLsbD (s.val % 64) := by
  unfold lane4GetBit lane4Splat
  have hq : s.val / 64 = 0 ∨ s.val / 64 = 1 ∨ s.val / 64 = 2 ∨ s.val / 64 = 3 := by omega
  rcases hq with h | h | h | h <;> simp [h]

theorem lane4GetBit_xor (a b : Lane4) (s : Fin 256) :
    lane4GetBit (lane4Xor a b) s = xor (lane4GetBit a s) (lane4GetBit b s) := by
  unfold lane4GetBit lane4Xor
  have hq : s.val / 64 = 0 ∨ s.val / 64 = 1 ∨ s.val / 64 = 2 ∨ s.val / 64 = 3 := by omega
  rcases hq with h | h | h | h <;> simp [h]

theorem lane4GetBit_and (a b : Lane4) (s : Fin 256) :
    lane4GetBit (lane4And a b) s = (lane4GetBit a s && lane4GetBit b s) := by
  unfold lane4GetBit lane4And
  have hq : s.val / 64 = 0 ∨ s.val / 64 = 1 ∨ s.val / 64 = 2 ∨ s.val / 64 = 3 := by omega
  rcases hq with h | h | h | h <;> simp [h]

theorem lane4GetBit_or (a b : Lane4) (s : Fin 256) :
    lane4GetBit (lane4Or a b) s = (lane4GetBit a s || lane4GetBit b s) := by
  unfold lane4GetBit lane4Or
  have hq : s.val / 64 = 0 ∨ s.val / 64 = 1 ∨ s.val / 64 = 2 ∨ s.val / 64 = 3 := by omega
  rcases hq with h | h | h | h <;> simp [h]

theorem lane4GetBit_not (a : Lane4) (s : Fin 256) :
    lane4GetBit (lane4Not a) s = !(lane4GetBit a s) := by
  unfold lane4GetBit lane4Not
  have hlt : s.val % 64 < 64 := Nat.mod_lt _ (by decide)
  have hq : s.val / 64 = 0 ∨ s.val / 64 = 1 ∨ s.val / 64 = 2 ∨ s.val / 64 = 3 := by omega
  rcases hq with h | h | h | h <;> simp [h, hlt]

theorem lane4GetBit_maskSelect (mask a b : Lane4) (s : Fin 256) :
    lane4GetBit (lane4MaskSelect mask a b) s =
      if lane4GetBit mask s then lane4GetBit a s else lane4GetBit b s := by
  unfold lane4MaskSelect
  rw [lane4GetBit_or, lane4GetBit_and, lane4GetBit_and, lane4GetBit_not]
  cases lane4GetBit mask s <;> cases lane4GetBit a s <;> cases lane4GetBit b s <;> rfl

theorem lane4GetBit_selectVec (mask a b : Lane4) (s : Fin 256) :
    lane4GetBit (lane4SelectVec mask a b) s =
      if lane4GetBit mask s then lane4GetBit a s else lane4GetBit b s := by
  rw [lane4SelectVec_eq_maskSelect, lane4GetBit_maskSelect]

theorem lane4_ext_getBit {a b : Lane4} (h : ∀ s : Fin 256, lane4GetBit a s = lane4GetBit b s) :
    a = b := by
  have hw : ∀ (wIdx : Nat) (x y : UInt64),
      (wIdx < 4) →
      (∀ bit : Nat, bit < 64 →
        x.toBitVec.getLsbD bit = y.toBitVec.getLsbD bit) →
      x = y := by
    intro _ x y _ hbits
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact hbits i hi
  have hb : ∀ (q : Nat) (_ : q < 4) (bit : Nat) (_ : bit < 64),
      lane4GetBit a ⟨q * 64 + bit, by omega⟩ = lane4GetBit b ⟨q * 64 + bit, by omega⟩ :=
    fun q _ bit _ => h ⟨q * 64 + bit, by omega⟩
  apply lane4Ext
  · apply hw 0 _ _ (by decide)
    intro bit hbit
    simpa [lane4GetBit, Nat.div_eq_of_lt hbit, Nat.mod_eq_of_lt hbit] using hb 0 (by decide) bit hbit
  · apply hw 1 _ _ (by decide)
    intro bit hbit
    have hq : (1 * 64 + bit) / 64 = 1 := by omega
    have hr : (1 * 64 + bit) % 64 = bit := by omega
    simpa [lane4GetBit, hq, hr] using hb 1 (by decide) bit hbit
  · apply hw 2 _ _ (by decide)
    intro bit hbit
    have hq : (2 * 64 + bit) / 64 = 2 := by omega
    have hr : (2 * 64 + bit) % 64 = bit := by omega
    simpa [lane4GetBit, hq, hr] using hb 2 (by decide) bit hbit
  · apply hw 3 _ _ (by decide)
    intro bit hbit
    have hq : (3 * 64 + bit) / 64 = 3 := by omega
    have hr : (3 * 64 + bit) % 64 = bit := by omega
    simpa [lane4GetBit, hq, hr] using hb 3 (by decide) bit hbit

/-! ## 2. Exact `O(1)` Slot Range & Interleaved `(v, n)` Masks (`gabidulin_bitsliced_ct.rs:257-286`) -/

private def rangeWordAux (start len : Nat) : UInt64 :=
  if len == 0 then 0
  else if len == 64 then ~~~(0 : UInt64)
  else (((1 : UInt64) <<< UInt64.ofNat len) - 1) <<< UInt64.ofNat start

private def rangeWord (base lo hi : Nat) : UInt64 :=
  rangeWordAux (min (lo - base) 64) (min (hi - base) 64 - min (lo - base) 64)

/-- Exact `O(1)` 256-bit `Lane4` mask with slots `lo..hi` set (`gabidulin_bitsliced_ct.rs:257-273`). -/
def lane4RangeMask (lo hi : Nat) : Lane4 :=
  ⟨rangeWord 0 lo hi, rangeWord 64 lo hi, rangeWord 128 lo hi, rangeWord 192 lo hi⟩

/-- Exact `O(1)` interleaved `(v, n)` mask (`gabidulin_bitsliced_ct.rs:277-286`). -/
def lane4VnMask (vCnt nCnt : Nat) : Lane4 :=
  let ev := lane4RangeMask 0 (2 * vCnt)
  let od := lane4RangeMask 0 (2 * nCnt)
  let evBits : UInt64 := 0x5555555555555555
  let odBits : UInt64 := 0xAAAAAAAAAAAAAAAA
  ⟨(ev.w0 &&& evBits) ||| (od.w0 &&& odBits),
   (ev.w1 &&& evBits) ||| (od.w1 &&& odBits),
   (ev.w2 &&& evBits) ||| (od.w2 &&& odBits),
   (ev.w3 &&& evBits) ||| (od.w3 &&& odBits)⟩

private theorem rangeWordAux_getLsbD (start len bit : Nat)
    (hstart : start ≤ 64) (hl : start + len ≤ 64) (hbit : bit < 64) :
    (rangeWordAux start len).toBitVec.getLsbD bit = decide (start ≤ bit ∧ bit < start + len) := by
  unfold rangeWordAux
  by_cases h0 : len = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, UInt64.toBitVec_zero, BitVec.getLsbD_zero]
    symm; apply decide_eq_false; omega
  · have hneq0 : (len == 0) = false := beq_false_of_ne h0
    simp only [hneq0, Bool.false_eq_true, ↓reduceIte]
    by_cases h64 : len = 64
    · have hstart0 : start = 0 := by omega
      simp only [h64, beq_self_eq_true, ↓reduceIte, UInt64.toBitVec_not, UInt64.toBitVec_zero,
        BitVec.getLsbD_not, BitVec.getLsbD_zero, hbit, decide_true, Bool.true_and, Bool.not_false]
      symm; apply decide_eq_true; omega
    · have hlen_lt : len < 64 := by omega
      have hneq64 : (len == 64) = false := beq_false_of_ne h64
      simp only [hneq64, Bool.false_eq_true, ↓reduceIte]
      have hstart_lt : start < 64 := by omega
      have hlen_m64 : len % 2 ^ 64 = len := Nat.mod_eq_of_lt (by omega)
      have hstart_m64 : start % 2 ^ 64 = start := Nat.mod_eq_of_lt (by omega)
      have hof_len : (UInt64.ofNat len).toNat % 64 = len := by
        change (len % 2 ^ 64) % 64 = len
        rw [hlen_m64, Nat.mod_eq_of_lt hlen_lt]
      have hof_start : (UInt64.ofNat start).toNat % 64 = start := by
        change (start % 2 ^ 64) % 64 = start
        rw [hstart_m64, Nat.mod_eq_of_lt hstart_lt]
      have hmask_val : ((((1 : UInt64) <<< UInt64.ofNat len) - 1)).toNat = 2 ^ len - 1 := by
        rw [UInt64.toNat_sub, UInt64.toNat_shiftLeft, hof_len]
        have h1_nat : (1 : UInt64).toNat = 1 := rfl
        rw [h1_nat, Nat.shiftLeft_eq, Nat.one_mul]
        have hpow_lt : 2 ^ len < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hlen_lt
        have hpow_pos : 0 < 2 ^ len := Nat.two_pow_pos len
        rw [Nat.mod_eq_of_lt hpow_lt]
        omega
      have hshift_lt : (2 ^ len - 1) <<< start < 2 ^ 64 := by
        rw [Nat.shiftLeft_eq]
        have h1 : 2 ^ len - 1 < 2 ^ len := Nat.sub_lt (Nat.two_pow_pos len) (by decide)
        have h2 : (2 ^ len - 1) * 2 ^ start < 2 ^ len * 2 ^ start :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos start)
        have h3 : 2 ^ len * 2 ^ start = 2 ^ (len + start) := (Nat.pow_add 2 len start).symm
        have h4 : 2 ^ (len + start) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hshift_val : ((((1 : UInt64) <<< UInt64.ofNat len) - 1) <<< UInt64.ofNat start).toNat =
          (2 ^ len - 1) <<< start := by
        rw [UInt64.toNat_shiftLeft, hmask_val, hof_start, Nat.mod_eq_of_lt hshift_lt]
      rw [BitVec.getLsbD, UInt64.toNat_toBitVec, hshift_val, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      by_cases hbs : bit < start
      · have hnot : ¬ (bit ≥ start) := by omega
        simp [hnot]
      · have hge : bit ≥ start := by omega
        by_cases hbl : bit - start < len
        · have hok : start ≤ bit ∧ bit < start + len := by omega
          simp [hge, hbl, hok]
        · have hno2 : ¬ (bit < start + len) := by omega
          simp [hge, hbl, hno2]

private theorem rangeWord_getLsbD (base lo hi bit : Nat) (hbit : bit < 64) :
    (rangeWord base lo hi).toBitVec.getLsbD bit = decide (lo ≤ base + bit ∧ base + bit < hi) := by
  unfold rangeWord
  rw [rangeWordAux_getLsbD _ _ bit (Nat.min_le_right _ 64) (by omega) hbit]
  by_cases h : lo ≤ base + bit ∧ base + bit < hi
  · have h' : min (lo - base) 64 ≤ bit ∧ bit < min (lo - base) 64 + (min (hi - base) 64 - min (lo - base) 64) := by
      omega
    simp [h, h']
  · have h' : ¬ (min (lo - base) 64 ≤ bit ∧ bit < min (lo - base) 64 + (min (hi - base) 64 - min (lo - base) 64)) := by
      omega
    simp [h, h']

theorem lane4GetBit_rangeMask (lo hi : Nat) (s : Fin 256) :
    lane4GetBit (lane4RangeMask lo hi) s = decide (lo ≤ s.val ∧ s.val < hi) := by
  unfold lane4GetBit lane4RangeMask
  have hbit : s.val % 64 < 64 := Nat.mod_lt _ (by decide)
  have hq : s.val / 64 = 0 ∨ s.val / 64 = 1 ∨ s.val / 64 = 2 ∨ s.val / 64 = 3 := by omega
  rcases hq with hq | hq | hq | hq
  · have hadd : 0 + s.val % 64 = s.val := by omega
    simp only [hq]; rw [rangeWord_getLsbD _ lo hi (s.val % 64) hbit, hadd]
  · have hadd : 64 + s.val % 64 = s.val := by omega
    simp only [hq]; rw [rangeWord_getLsbD _ lo hi (s.val % 64) hbit, hadd]
  · have hadd : 128 + s.val % 64 = s.val := by omega
    simp only [hq]; rw [rangeWord_getLsbD _ lo hi (s.val % 64) hbit, hadd]
  · have hadd : 192 + s.val % 64 = s.val := by omega
    simp only [hq]; rw [rangeWord_getLsbD _ lo hi (s.val % 64) hbit, hadd]

private theorem evBits_getLsbD (b : Nat) (hb : b < 64) :
    (0x5555555555555555 : UInt64).toBitVec.getLsbD b = decide (b % 2 = 0) := by
  have hall : ∀ k : Fin 64, (0x5555555555555555 : UInt64).toBitVec.getLsbD k.val = decide (k.val % 2 = 0) := by
    decide
  exact hall ⟨b, hb⟩

private theorem odBits_getLsbD (b : Nat) (hb : b < 64) :
    (0xAAAAAAAAAAAAAAAA : UInt64).toBitVec.getLsbD b = decide (b % 2 = 1) := by
  have hall : ∀ k : Fin 64, (0xAAAAAAAAAAAAAAAA : UInt64).toBitVec.getLsbD k.val = decide (k.val % 2 = 1) := by
    decide
  exact hall ⟨b, hb⟩

theorem lane4GetBit_vnMask (vCnt nCnt : Nat) (s : Fin 256) :
    lane4GetBit (lane4VnMask vCnt nCnt) s =
      if s.val % 2 = 0 then decide (s.val / 2 < vCnt) else decide (s.val / 2 < nCnt) := by
  unfold lane4VnMask lane4GetBit
  have hbit : s.val % 64 < 64 := Nat.mod_lt _ (by decide)
  have hev_b := lane4GetBit_rangeMask 0 (2 * vCnt) s
  have hod_b := lane4GetBit_rangeMask 0 (2 * nCnt) s
  unfold lane4GetBit at hev_b hod_b
  have hmod2 : (s.val % 64) % 2 = s.val % 2 := by omega
  have hq : s.val / 64 = 0 ∨ s.val / 64 = 1 ∨ s.val / 64 = 2 ∨ s.val / 64 = 3 := by omega
  rcases hq with hq | hq | hq | hq <;>
    · simp only [hq, UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and] at hev_b hod_b ⊢
      rw [hev_b, hod_b, evBits_getLsbD _ hbit, odBits_getLsbD _ hbit, hmod2]
      by_cases hp : s.val % 2 = 0
      · have hpe : decide (s.val % 2 = 1) = false := decide_eq_false (by omega)
        rw [hpe, Bool.and_false, Bool.or_false]
        simp only [hp, ↓reduceIte]
        by_cases ha : s.val / 2 < vCnt
        · have h2 : 0 ≤ s.val ∧ s.val < 2 * vCnt := by omega
          simp [ha, h2]
        · have hlt : ¬ (s.val < 2 * vCnt) := by omega
          simp [ha, hlt]
      · have hpe : decide (s.val % 2 = 0) = false := decide_eq_false hp
        have hp1 : s.val % 2 = 1 := by omega
        rw [hpe, Bool.and_false, Bool.false_or]
        simp only [hp1, decide_true, Bool.and_true]
        have h10 : ¬ (1 = 0) := by decide
        simp only [h10, ↓reduceIte]
        by_cases hb : s.val / 2 < nCnt
        · have h2 : 0 ≤ s.val ∧ s.val < 2 * nCnt := by omega
          simp [hb, h2]
        · have hlt : ¬ (s.val < 2 * nCnt) := by omega
          simp [hb, hlt]

/-! ## 3. `BitSliceVec m` Bit-Plane Container & Exact `getSlot` / `getSlotMod` Homomorphisms -/

/-- `m` bit-planes packed across `256` independent `Lane4` SIMD slots (`[Lane4; M]`). -/
def BitSliceVec (m : Nat) : Type := Fin m → Lane4

def bsZero (m : Nat) : BitSliceVec m := fun _ => lane4Zero

def bsXor {m : Nat} (a b : BitSliceVec m) : BitSliceVec m :=
  fun k => lane4Xor (a k) (b k)

def bsAndMask {m : Nat} (a : BitSliceVec m) (mask : Lane4) : BitSliceVec m :=
  fun k => lane4And (a k) mask

def bsMaskSelect {m : Nat} (mask : Lane4) (a b : BitSliceVec m) : BitSliceVec m :=
  fun k => lane4MaskSelect mask (a k) (b k)

def bsSelectVec {m : Nat} (mask : Lane4) (a b : BitSliceVec m) : BitSliceVec m :=
  fun k => lane4SelectVec mask (a k) (b k)

def bsShl2 {m : Nat} (a : BitSliceVec m) : BitSliceVec m :=
  fun k => lane4Shl2 (a k)

theorem bsSelectVec_eq_maskSelect {m : Nat} (mask : Lane4) (a b : BitSliceVec m) :
    bsSelectVec mask a b = bsMaskSelect mask a b := by
  funext k; exact lane4SelectVec_eq_maskSelect mask (a k) (b k)

/-- Exact little-endian bit-plane extraction at slot `s : Fin 256` (`bs_unpack_slot`,
    `gabidulin_bitsliced_ct.rs:493-502`), returning canonical `F2Poly`. -/
def getSlot {m : Nat} (v : BitSliceVec m) (s : Fin 256) : F2Poly :=
  ofRaw (List.ofFn (fun b : Fin m => lane4GetBit (v b) s))

private theorem coeff_ofFn {m : Nat} (g : Fin m → Bool) (k : Nat) :
    coeff (List.ofFn g) k = if h : k < m then g ⟨k, h⟩ else false := by
  by_cases h : k < m
  · simp only [h, ↓reduceDIte]
    unfold coeff
    have hlt : k < (List.ofFn g).length := by simpa [List.length_ofFn] using h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, List.getElem_ofFn]
    rfl
  · simp only [h, ↓reduceDIte]
    exact coeff_eq_false_of_ge (List.ofFn g) (by simp [List.length_ofFn]; omega)

theorem coeff_getSlot {m : Nat} (v : BitSliceVec m) (s : Fin 256) (k : Nat) :
    coeff (getSlot v s).val k = if h : k < m then lane4GetBit (v ⟨k, h⟩) s else false := by
  unfold getSlot
  rw [coeff_ofRaw, coeff_ofFn]

theorem getSlot_length_le {m : Nat} (v : BitSliceVec m) (s : Fin 256) :
    (getSlot v s).val.length ≤ m := by
  unfold getSlot ofRaw
  have h1 := trim_length_le (List.ofFn (fun b : Fin m => lane4GetBit (v b) s))
  rw [List.length_ofFn] at h1
  exact h1

theorem getSlot_ext {m : Nat} {a b : BitSliceVec m}
    (h : ∀ s : Fin 256, getSlot a s = getSlot b s) : a = b := by
  funext k
  apply lane4_ext_getBit
  intro s
  have hc := congrArg (fun p => coeff p.val k.val) (h s)
  rw [coeff_getSlot, coeff_getSlot] at hc
  simpa [k.isLt] using hc

theorem getSlot_bsZero (m : Nat) (s : Fin 256) :
    getSlot (bsZero m) s = pZero := by
  apply F2Poly.ext; intro k
  rw [coeff_getSlot]
  by_cases hk : k < m
  · simp [hk, bsZero, lane4GetBit_zero, pZero, coeff_nil]
  · simp [hk, pZero, coeff_nil]

theorem getSlot_bsXor {m : Nat} (a b : BitSliceVec m) (s : Fin 256) :
    getSlot (bsXor a b) s = pAdd (getSlot a s) (getSlot b s) := by
  apply F2Poly.ext; intro k
  rw [coeff_getSlot, coeff_pAdd, coeff_getSlot, coeff_getSlot]
  by_cases hk : k < m
  · simp only [hk, ↓reduceDIte, bsXor, lane4GetBit_xor]
  · simp [hk]

theorem getSlot_bsAndMask {m : Nat} (a : BitSliceVec m) (mask : Lane4) (s : Fin 256) :
    getSlot (bsAndMask a mask) s = if lane4GetBit mask s then getSlot a s else pZero := by
  apply F2Poly.ext; intro k
  rw [coeff_getSlot]
  cases hm : lane4GetBit mask s
  · simp only [Bool.false_eq_true, ↓reduceIte, pZero, coeff_nil]
    by_cases hk : k < m
    · simp [hk, bsAndMask, lane4GetBit_and, hm]
    · simp [hk]
  · simp only [↓reduceIte, coeff_getSlot]
    by_cases hk : k < m
    · simp [hk, bsAndMask, lane4GetBit_and, hm]
    · simp [hk]

theorem getSlot_bsMaskSelect {m : Nat} (mask : Lane4) (a b : BitSliceVec m) (s : Fin 256) :
    getSlot (bsMaskSelect mask a b) s =
      if lane4GetBit mask s then getSlot a s else getSlot b s := by
  apply F2Poly.ext; intro k
  rw [coeff_getSlot]
  cases hm : lane4GetBit mask s
  · simp only [Bool.false_eq_true, ↓reduceIte, coeff_getSlot]
    by_cases hk : k < m
    · simp [hk, bsMaskSelect, lane4GetBit_maskSelect, hm]
    · simp [hk]
  · simp only [↓reduceIte, coeff_getSlot]
    by_cases hk : k < m
    · simp [hk, bsMaskSelect, lane4GetBit_maskSelect, hm]
    · simp [hk]

theorem getSlot_bsSelectVec {m : Nat} (mask : Lane4) (a b : BitSliceVec m) (s : Fin 256) :
    getSlot (bsSelectVec mask a b) s =
      if lane4GetBit mask s then getSlot a s else getSlot b s := by
  rw [bsSelectVec_eq_maskSelect, getSlot_bsMaskSelect]

theorem getSlot_bsShl2 {m : Nat} (a : BitSliceVec m) (s : Fin 256) :
    getSlot (bsShl2 a) s =
      if h : s.val < 2 then pZero else getSlot a ⟨s.val - 2, by omega⟩ := by
  apply F2Poly.ext; intro k
  rw [coeff_getSlot]
  by_cases hs : s.val < 2
  · simp only [hs, ↓reduceDIte, pZero, coeff_nil]
    by_cases hk : k < m
    · simp [hk, bsShl2, lane4Shl2_getBit_spec, hs]
    · simp [hk]
  · simp only [hs, ↓reduceDIte, coeff_getSlot]
    by_cases hk : k < m
    · simp [hk, bsShl2, lane4Shl2_getBit_spec, hs]
    · simp [hk]

/-! ## 4. Quotient-Field Slot Projection `getSlotMod : BitSliceVec m → Fin 256 → GF2Mod f` -/

/-- Exact quotient-field `GF2Mod f` element at slot `s : Fin 256` whenever `deg f = m`. -/
def getSlotMod (f : F2Poly) {m : Nat} (hf : f.val.length = m + 1)
    (v : BitSliceVec m) (s : Fin 256) : GF2Mod f :=
  ⟨getSlot v s, Nat.lt_of_le_of_lt (getSlot_length_le v s) (by omega)⟩

theorem getSlotMod_bsZero (f : F2Poly) {m : Nat} (hf : f.val.length = m + 1)
    (hirr : IsIrreducible f) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hf (bsZero m) s = 0 := by
  apply GF2Mod.ext
  exact getSlot_bsZero m s

theorem getSlotMod_bsXor (f : F2Poly) {m : Nat} (hf : f.val.length = m + 1)
    (hirr : IsIrreducible f) (a b : BitSliceVec m) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hf (bsXor a b) s = getSlotMod f hf a s + getSlotMod f hf b s := by
  apply GF2Mod.ext
  exact getSlot_bsXor a b s

theorem getSlotMod_bsAndMask (f : F2Poly) {m : Nat} (hf : f.val.length = m + 1)
    (hirr : IsIrreducible f) (a : BitSliceVec m) (mask : Lane4) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hf (bsAndMask a mask) s =
      if lane4GetBit mask s then getSlotMod f hf a s else 0 := by
  apply GF2Mod.ext
  have h := getSlot_bsAndMask a mask s
  cases hm : lane4GetBit mask s
  · rw [hm] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact h
  · rw [hm] at h
    simp only [↓reduceIte]
    exact h

theorem getSlotMod_bsMaskSelect (f : F2Poly) {m : Nat} (hf : f.val.length = m + 1)
    (hirr : IsIrreducible f) (mask : Lane4) (a b : BitSliceVec m) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hf (bsMaskSelect mask a b) s =
      if lane4GetBit mask s then getSlotMod f hf a s else getSlotMod f hf b s := by
  apply GF2Mod.ext
  have h := getSlot_bsMaskSelect mask a b s
  cases hm : lane4GetBit mask s
  · rw [hm] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact h
  · rw [hm] at h
    simp only [↓reduceIte]
    exact h

theorem getSlotMod_bsSelectVec (f : F2Poly) {m : Nat} (hf : f.val.length = m + 1)
    (hirr : IsIrreducible f) (mask : Lane4) (a b : BitSliceVec m) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hf (bsSelectVec mask a b) s =
      if lane4GetBit mask s then getSlotMod f hf a s else getSlotMod f hf b s := by
  rw [bsSelectVec_eq_maskSelect]
  exact getSlotMod_bsMaskSelect f hf hirr mask a b s

theorem getSlotMod_bsShl2 (f : F2Poly) {m : Nat} (hf : f.val.length = m + 1)
    (hirr : IsIrreducible f) (a : BitSliceVec m) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hf (bsShl2 a) s =
      if h : s.val < 2 then 0 else getSlotMod f hf a ⟨s.val - 2, by omega⟩ := by
  apply GF2Mod.ext
  have h := getSlot_bsShl2 a s
  by_cases hs : s.val < 2
  · simp only [hs, ↓reduceDIte] at h ⊢
    exact h
  · simp only [hs, ↓reduceDIte] at h ⊢
    exact h

end InkPoolProofs.Bridge4Packed
