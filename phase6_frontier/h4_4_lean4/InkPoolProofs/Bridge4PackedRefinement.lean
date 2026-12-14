/-
  InkPool / Aliquot Phase 7 — Track 7B (Bridge-4 Packed 4-Word Bit-Sliced Decoder Refinement)
  Module: InkPoolProofs.Bridge4PackedRefinement

  Layer 4C — Packed 4-Word Loop Simulation Invariant → `klTruncDecode` → `DFR = 0`:
  1. Defines `PackedKLState m` (interleaved `(V, N, u)` across `256` `Lane4` slots), computable
     `packedInit`, `packedStep`, `packedRun`, `packedSelectWin`, bit-sliced normalization
     `packedFrobNormalize` (`gabidulin_bitsliced_ct.rs:702-710`), division-free `subModLoop`
     (`gabidulin_bitsliced_ct.rs:725-729`), minimal-unpacking `oreBacksubSumFrom`
     (`gabidulin_bitsliced_ct.rs:713-744`), `packedDecode`, and the `(m = 151, RED = 0x9)`
     fast-path decoder `packedDecode151Fast`.
  2. Proves strict slot disjointness `lane4_strict_slot_disjointness` (`max_vn_slot < uOff + i`
     whenever `1 ≤ K` and `2 * K + 3 * t < 255`, covering `[150,2]`, `[168,2]`, `[30,9]`, `[5,2]`),
     together with `lane4_rust_tight_slot_bound` (`2 * K + 3 * t < 256` disjointness for
     `act_prev_mask` vs `u_rem_mask`) and `lane4_keepMask_boundary_255_sharp` (explaining why
     `dst.and(keep_mask)` at `gabidulin_bitsliced_ct.rs:649` requires `< 255` at `2*K+3*t = 255`),
     cleanliness preservation `packedStep_clean_and_refines`, and single-step & multi-step simulation
     `packedRun_refines` (`unpackState` commutes with `klTruncStep` / `klTruncRun`).
  3. Proves bit-sliced normalization equivalence `packedFrobNormalize_refines` (proving `N[K+t-1] = 0`
     whenever `V[t] = 0` under the KL key equation so `lane4Shl2` + `vnFinalMask` drops zero terms),
     `subModLoop_eq_mod`, `oreBacksubSum_skip_lo`, and end-to-end `packedDecode_eq_klTruncDecode`.
  4. Delivers concrete `DFR = 0` theorems directly for the packed 4-word bit-sliced decoder on:
     - `GF2_151` `[150, 2], t = 74` (`packedDecode151_exact_zero_dfr`, `packedDecode151Fast_exact_zero_dfr`,
       and `K = 1` subcode `packedDecode151_cat1_k1_subcode_zero_dfr`),
     - `GF2_173` `[168, 2], t = 83` (`packedDecode173_exact_zero_dfr`, plus `Aliquot-Rank-v7-Bal-Lane4`
       end-to-end `DFR = 0` bridge `packedDecode173_rank_v7_bal_lane4_zero_dfr`),
     - `GF2_31` `[30, 9], t = 10` (`packedDecode31_exact_zero_dfr`),
     plus a live `GF2_5` `[5, 2], t = 1` verified decoding theorem (`packedDecode_gf2_5_live_verified`).

  Pure Lean 4.36.0 core (`0` Mathlib, `0` `sorry`, `0` custom axioms, `0` `native_decide`).
-/

import InkPoolProofs.Bridge4PackedLayer4B

namespace InkPoolProofs.Bridge4Packed

open InkPoolProofs.NybergAndTensor
open InkPoolProofs.AliquotZeroDFR
open InkPoolProofs.Bridge4GabidulinDecoder
open InkPoolProofs.Bridge4GF2Instances

/-! ## 1. Strict Slot Disjointness & Cleanliness Helpers -/

/-- Strict slot disjointness for `1 ≤ K` and `2 * K + 3 * t < 255`: at step `i < rUsed`,
    even slot `uOff + i` itself is strictly above every `(vSlot a, nSlot b)` for `a < lvNext, b < lnNext`. -/
theorem lane4_strict_slot_disjointness (K t : Nat) (hK : 1 ≤ K) (hBound : 2 * K + 3 * t < 255) :
    let rUsed := K + 2 * t
    let uOff := 256 - rUsed
    rUsed ≤ 256 ∧ 2 ≤ uOff ∧
      ∀ (i : Nat), i < rUsed →
        let lvNext := min (i + 2) (t + 1)
        let lnNext := min (i + 2) (K + t)
        let maxVn := max (2 * (lvNext - 1)) (2 * (lnNext - 1) + 1)
        maxVn < uOff + i ∧ uOff + i < 256 ∧
          (∀ a b j, a < lvNext → b < lnNext → i ≤ j → j < rUsed →
            vSlot a ≠ nSlot b ∧ vSlot a < uSlot rUsed j ∧ nSlot b < uSlot rUsed j ∧ uSlot rUsed j < 256) := by
  intro rUsed uOff
  have hr : rUsed ≤ 256 := by dsimp only [rUsed]; omega
  have hu : 2 ≤ uOff := by dsimp only [uOff, rUsed]; omega
  refine ⟨hr, hu, ?_⟩
  intro i hi lvNext lnNext maxVn
  have hmax : maxVn < uOff + i := by
    dsimp only [maxVn, lvNext, lnNext, uOff, rUsed]
    omega
  have hui : uOff + i < 256 := by dsimp only [uOff, rUsed]; omega
  refine ⟨hmax, hui, ?_⟩
  intro a b j ha hb hij hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vSlot nSlot; omega
  · unfold vSlot uSlot; dsimp only [maxVn] at hmax; omega
  · unfold nSlot uSlot; dsimp only [maxVn] at hmax; omega
  · unfold uSlot; dsimp only [rUsed] at *; omega

theorem lane4_all_profiles_strict_bound :
    (2 * 2 + 3 * 74 < 255) ∧
    (2 * 2 + 3 * 83 < 255) ∧
    (2 * 9 + 3 * 10 < 255) ∧
    (2 * 2 + 3 * 1 < 255) := by decide

/-- Tight Rust slot invariant under `1 ≤ K` and `2 * K + 3 * t < 256` (`gabidulin_bitsliced_ct.rs:539`):
    at every step `i < rUsed`, BOTH the previous active window `maxVn_prev` is strictly below `uOff + i`,
    AND the next window `maxVn_next` is strictly below `uOff + i + 1` (disjoint from `u_rem_mask`). -/
theorem lane4_rust_tight_slot_bound (K t : Nat) (hK : 1 ≤ K) (hBound : 2 * K + 3 * t < 256) :
    let rUsed := K + 2 * t
    let uOff := 256 - rUsed
    rUsed ≤ 256 ∧ 1 ≤ uOff ∧
      ∀ i : Nat, i < rUsed →
        let lv := min (i + 1) (t + 1)
        let ln := min (i + 1) (K + t)
        let lvNext := min (i + 2) (t + 1)
        let lnNext := min (i + 2) (K + t)
        let maxVnPrev := max (2 * (lv - 1)) (2 * (ln - 1) + 1)
        let maxVnNext := max (2 * (lvNext - 1)) (2 * (lnNext - 1) + 1)
        maxVnPrev < uOff + i ∧ maxVnNext < uOff + i + 1 ∧ uOff + i < 256 := by
  intro rUsed uOff
  refine ⟨by dsimp only [rUsed]; omega, by dsimp only [uOff, rUsed]; omega, ?_⟩
  intro i hi lv ln lvNext lnNext maxVnPrev maxVnNext
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [maxVnPrev, lv, ln, uOff, rUsed]; omega
  · dsimp only [maxVnNext, lvNext, lnNext, uOff, rUsed]; omega
  · dsimp only [uOff, rUsed]; omega

/-- Sharpness witness explaining `< 255` vs `< 256` for `dst.and(keep_mask)` (`gabidulin_bitsliced_ct.rs:649`):
    at `K = 3, t = 83` (`2 * K + 3 * t = 255 < 256`) and step `i = 84`, `uOff + i = 171 = nSlot 85`
    already lies inside `vnNextMask ⊆ keepMask`, whereas `actPrevMask` excludes `171`. Thus `< 255`
    is exact whenever `dst` is masked by `keepMask`, while `actPrevMask` suffices up to `< 256`. -/
theorem lane4_keepMask_boundary_255_sharp :
    let K := 3
    let t := 83
    let i := 84
    let rUsed := K + 2 * t
    let uOff := 256 - rUsed
    let lv := min (i + 1) (t + 1)
    let ln := min (i + 1) (K + t)
    let lvNext := min (i + 2) (t + 1)
    let lnNext := min (i + 2) (K + t)
    let actPrevMask := lane4Or (lane4VnMask lv ln) (lane4RangeMask (uOff + i + 1) 256)
    let keepMask := lane4Or (lane4VnMask lvNext lnNext) (lane4RangeMask (uOff + i + 1) 256)
    let slot : Fin 256 := ⟨171, by decide⟩
    2 * K + 3 * t = 255 ∧ uOff + i = 171 ∧ nSlot 85 = 171 ∧
      lane4GetBit actPrevMask slot = false ∧ lane4GetBit keepMask slot = true := by
  decide

/-- Tightened guard soundness (`2 * K + 3 * t < 255`, `gabidulin_bitsliced_ct.rs:539,649`):
    for every `i < K + 2 * t`, the maximum `V`/`N` slot index in `keep_mask` satisfies
    `maxVn ≤ 253` and `maxVn < uOff + i`, so `keep_mask` never retains the discrepancy slot
    `uOff + i` and `dst.and(keep_mask)` unconditionally zeroes slot `uOff + i`. -/
theorem lane4_keepMask_guard_255_sound (K t : Nat) (hK : 1 ≤ K) (hBound : 2 * K + 3 * t < 255) :
    let rUsed := K + 2 * t
    let uOff := 256 - rUsed
    ∀ (i : Nat) (hi : i < rUsed),
      let lvNext := min (i + 2) (t + 1)
      let lnNext := min (i + 2) (K + t)
      let maxVn := max (2 * (lvNext - 1)) (2 * (lnNext - 1) + 1)
      let keepMask := lane4Or (lane4VnMask lvNext lnNext) (lane4RangeMask (uOff + i + 1) 256)
      let hui : uOff + i < 256 := by dsimp only [uOff, rUsed] at *; omega
      let discSlot : Fin 256 := ⟨uOff + i, hui⟩
      maxVn ≤ 253 ∧ maxVn < uOff + i ∧
        lane4GetBit keepMask discSlot = false ∧
        ∀ {m : Nat} (dst : BitSliceVec m),
          getSlot (bsAndMask dst keepMask) discSlot = pZero := by
  intro rUsed uOff i hi lvNext lnNext maxVn keepMask hui discSlot
  have hDisj := (lane4_strict_slot_disjointness K t hK hBound).2.2 i hi
  have hMaxLt : maxVn < uOff + i := hDisj.1
  have hMax253 : maxVn ≤ 253 := by
    dsimp only [maxVn, lvNext, lnNext]
    omega
  have hKeepFalse : lane4GetBit keepMask discSlot = false := by
    dsimp only [keepMask, discSlot]
    rw [lane4GetBit_or, lane4GetBit_vnMask, lane4GetBit_rangeMask]
    have hRangeFalse : decide (uOff + i + 1 ≤ uOff + i ∧ uOff + i < 256) = false := by
      simp only [decide_eq_false_iff_not]; omega
    have hVnFalse :
        (if (uOff + i) % 2 = 0 then decide ((uOff + i) / 2 < lvNext)
         else decide ((uOff + i) / 2 < lnNext)) = false := by
      by_cases hEven : (uOff + i) % 2 = 0
      · simp only [hEven, ↓reduceIte, decide_eq_false_iff_not]
        dsimp only [maxVn, lvNext] at hMaxLt
        omega
      · simp only [hEven, ↓reduceIte, decide_eq_false_iff_not]
        dsimp only [maxVn, lnNext] at hMaxLt
        omega
    simp [hVnFalse, hRangeFalse]
  refine ⟨hMax253, hMaxLt, hKeepFalse, ?_⟩
  intro m dst
  rw [getSlot_bsAndMask]
  simp [hKeepFalse]

private theorem bsAndMask_eq_self_iff {m : Nat} (v : BitSliceVec m) (mask : Lane4) :
    v = bsAndMask v mask ↔ ∀ s : Fin 256, lane4GetBit mask s = false → getSlot v s = pZero := by
  constructor
  · intro h s hm
    have heq := congrArg (fun w => getSlot w s) h
    rw [getSlot_bsAndMask, hm] at heq
    exact heq
  · intro h
    apply getSlot_ext
    intro s
    rw [getSlot_bsAndMask]
    cases hm : lane4GetBit mask s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact h s hm
    · simp only [↓reduceIte]

private theorem getSlotMod_eq_zero_iff (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (v : BitSliceVec m) (s : Fin 256) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    getSlotMod f hfLen v s = 0 ↔ getSlot v s = pZero := by
  constructor
  · intro h; exact congrArg GF2Mod.poly h
  · intro h; apply GF2Mod.ext; exact h

/-! ## 2. Packed 4-Word State, Unpacking, Initialization, & Step Model -/

/-- Packed 4-word KL decoder state matching `GabidulinBitSlicedCt::decode_ct`. -/
structure PackedKLState (m : Nat) where
  p0 : BitSliceVec m
  p1 : BitSliceVec m
  d0 : Nat
  d1 : Nat

/-- Active slot mask at completed step `doneSteps`: `(V[0..lv), N[0..ln)) ∪ u[doneSteps..rUsed)`. -/
def activeMask (K t doneSteps : Nat) : Lane4 :=
  let lv := min (doneSteps + 1) (t + 1)
  let ln := min (doneSteps + 1) (K + t)
  let uOff := 256 - (K + 2 * t)
  lane4Or (lane4VnMask lv ln) (lane4RangeMask (uOff + doneSteps) 256)

theorem lane4GetBit_activeMask (K t doneSteps : Nat) (s : Fin 256) :
    lane4GetBit (activeMask K t doneSteps) s =
      ((if s.val % 2 = 0 then decide (s.val / 2 < min (doneSteps + 1) (t + 1))
        else decide (s.val / 2 < min (doneSteps + 1) (K + t))) ||
       decide (256 - (K + 2 * t) + doneSteps ≤ s.val)) := by
  unfold activeMask
  rw [lane4GetBit_or, lane4GetBit_vnMask, lane4GetBit_rangeMask]
  have hs : s.val < 256 := s.isLt
  simp [hs]

/-- Cleanliness invariant: every inactive slot in `st.p0` and `st.p1` is zero. -/
def PackedClean (K t doneSteps : Nat) {m : Nat} (st : PackedKLState m) : Prop :=
  st.p0 = bsAndMask st.p0 (activeMask K t doneSteps) ∧
  st.p1 = bsAndMask st.p1 (activeMask K t doneSteps)

/-- Unpack one packed `BitSliceVec m` into `(V, N)` (`KLPair (GF2Mod f)`). -/
def unpackPair (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1) (hirr : IsIrreducible f)
    (lv ln : Nat) (p : BitSliceVec m) : KLPair (GF2Mod f) :=
  { V := fun a =>
      if h : a < lv ∧ 2 * a < 256 then getSlotMod f hfLen p ⟨2 * a, h.2⟩
      else gfZero f hirr.1
    N := fun b =>
      if h : b < ln ∧ 2 * b + 1 < 256 then getSlotMod f hfLen p ⟨2 * b + 1, h.2⟩
      else gfZero f hirr.1 }

/-- Unpack the full `PackedKLState m` after `doneSteps` steps into `KLTruncState (GF2Mod f) N`. -/
def unpackState (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1) (hirr : IsIrreducible f)
    {N : Nat} (K t doneSteps : Nat) (st : PackedKLState m) : KLTruncState (GF2Mod f) N :=
  let lv := min (doneSteps + 1) (t + 1)
  let ln := min (doneSteps + 1) (K + t)
  let rUsed := K + 2 * t
  let uOff := 256 - rUsed
  { P0 := unpackPair f hfLen hirr lv ln st.p0
    P1 := unpackPair f hfLen hirr lv ln st.p1
    u0 := fun j =>
      if h : doneSteps ≤ j.val ∧ j.val < rUsed ∧ uOff + j.val < 256 then
        getSlotMod f hfLen st.p0 ⟨uOff + j.val, h.2.2⟩
      else gfZero f hirr.1
    u1 := fun j =>
      if h : doneSteps ≤ j.val ∧ j.val < rUsed ∧ uOff + j.val < 256 then
        getSlotMod f hfLen st.p1 ⟨uOff + j.val, h.2.2⟩
      else gfZero f hirr.1
    d0 := st.d0
    d1 := st.d1 }

/-- Pack `arr[0..cnt)` sequentially into slots `uOff + 0 .. uOff + cnt - 1`. -/
def packLoop {m : Nat} (f : F2Poly) (uOff : Nat) {N : Nat} (arr : Fin N → GF2Mod f) :
    (cnt : Nat) → cnt ≤ N → BitSliceVec m → BitSliceVec m
  | 0, _, acc => acc
  | j + 1, hj, acc =>
      let prev := packLoop f uOff arr j (by omega) acc
      if hu : uOff + j < 256 then
        bsPackSlot prev ⟨uOff + j, hu⟩ (arr ⟨j, by omega⟩).poly
      else prev

private theorem getSlotMod_packLoop (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (uOff : Nat) {N : Nat} (arr : Fin N → GF2Mod f) :
    ∀ (cnt : Nat) (hcnt : cnt ≤ N) (_hu : uOff + cnt ≤ 256) (acc : BitSliceVec m) (s : Fin 256),
      getSlotMod f hfLen (packLoop f uOff arr cnt hcnt acc) s =
        if h : uOff ≤ s.val ∧ s.val < uOff + cnt then
          arr ⟨s.val - uOff, by omega⟩
        else
          getSlotMod f hfLen acc s
  | 0, _, _, acc, s => by
      have hnot : ¬ (uOff ≤ s.val ∧ s.val < uOff + 0) := by omega
      dsimp only [packLoop]
      rw [dite_eq_right hnot]
  | j + 1, hj, hu, acc, s => by
      have huj : uOff + j < 256 := by omega
      have ih := getSlotMod_packLoop f hfLen uOff arr j (by omega) (by omega) acc s
      unfold packLoop
      simp only [huj, ↓reduceDIte]
      rw [getSlotMod_bsPackSlot]
      by_cases hseq : s = ⟨uOff + j, huj⟩
      · have hsval : s.val = uOff + j := congrArg Fin.val hseq
        have hcond : uOff ≤ s.val ∧ s.val < uOff + (j + 1) := by omega
        have hsub : s.val - uOff = j := by omega
        rw [ite_eq_left hseq, dite_eq_left hcond]
        exact congrArg arr (Fin.ext hsub.symm)
      · have hsne : s.val ≠ uOff + j := fun h => hseq (Fin.ext h)
        by_cases hcond : uOff ≤ s.val ∧ s.val < uOff + (j + 1)
        · have hprev : uOff ≤ s.val ∧ s.val < uOff + j := by omega
          simp [hseq, hcond, ih, hprev]
        · have hprev : ¬ (uOff ≤ s.val ∧ s.val < uOff + j) := by omega
          simp [hseq, hcond, ih, hprev]

/-- Computable packed KL initialization matching `decode_ct` (`gabidulin_bitsliced_ct.rs:595-604`). -/
def packedInit (m : Nat) (f : F2Poly) {N : Nat}
    (g rVec : Fin N → GF2Mod f) (K t : Nat) (hrUsed : K + 2 * t ≤ N) : PackedKLState m :=
  let rUsed := K + 2 * t
  let uOff := 256 - rUsed
  let p0Init := bsPackSlot (bsZero m) ⟨1, by decide⟩ pOne
  let p1Init := bsPackSlot (bsZero m) ⟨0, by decide⟩ pOne
  { p0 := packLoop f uOff g rUsed hrUsed p0Init
    p1 := packLoop f uOff rVec rUsed hrUsed p1Init
    d0 := 0
    d1 := K - 1 }

/-- One computable packed KL step matching `decode_ct` (`gabidulin_bitsliced_ct.rs:615-691`). -/
def packedStep (m : Nat) (r : F2Poly) (f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) {N : Nat} (K t : Nat) (i : Fin N) (st : PackedKLState m) :
    PackedKLState m :=
  let rUsed := K + 2 * t
  let uOff := 256 - rUsed
  let vLen := t + 1
  let nLen := K + t
  if hu : uOff + i.val < 256 then
    let uIdx : Fin 256 := ⟨uOff + i.val, hu⟩
    let a0 := getSlotMod f hfLen st.p0 uIdx
    let a1 := getSlotMod f hfLen st.p1 uIdx
    let z := gfZero f hirr.1
    let nz0 := decide (a0 ≠ z)
    let nz1 := decide (a1 ≠ z)
    let d0_le_d1 := decide (st.d0 ≤ st.d1)
    let shift0 := nz0 && (!nz1 || d0_le_d1)
    let shift1 := nz1 && (!nz0 || !d0_le_d1)
    let any_shift := shift0 || shift1
    let elim := nz0 && nz1
    let u_src := if shift0 then a0 else a1
    let u_dst := if shift0 then a1 else a0
    let alpha := if elim then gfMul hirr.1 u_dst (gfInv hirr.1 u_src) else z
    let lvNext := min (i.val + 2) vLen
    let lnNext := min (i.val + 2) nLen
    let vnNextMask := lane4VnMask lvNext lnNext
    let vnPrevMask := lane4VnMask (lvNext - 1) (lnNext - 1)
    let uRemMask := lane4RangeMask (uOff + i.val + 1) 256
    let keepMask := lane4Or vnNextMask uRemMask
    let src := if shift0 then st.p0 else st.p1
    let dst := if shift0 then st.p1 else st.p0
    let srcScaled := bsMulScalar m r src alpha
    let dst1 := bsAndMask (bsXor dst srcScaled) keepMask
    let srcSq := bsSq m r src
    let srcMulU := bsMulScalar m r src u_src
    let srcNxt :=
      bsXor
        (bsAndMask (bsXor (bsShl2 (bsAndMask srcSq vnPrevMask)) srcMulU) vnNextMask)
        (bsAndMask (bsXor srcSq srcMulU) uRemMask)
    let src1 := if any_shift then srcNxt else src
    { p0 := if shift0 then src1 else dst1
      p1 := if shift0 then dst1 else src1
      d0 := st.d0 + if shift0 then 1 else 0
      d1 := st.d1 + if shift1 then 1 else 0 }
  else st

/-- Packed `(m = 151, RED = 0x9)` step using `bsSq151Fast` (`gabidulin_bitsliced_ct.rs:467-490, 666`). -/
def packedStep151Fast {N : Nat} (K t : Nat) (i : Fin N) (st : PackedKLState 151) :
    PackedKLState 151 :=
  let rUsed := K + 2 * t
  let uOff := 256 - rUsed
  let vLen := t + 1
  let nLen := K + t
  if hu : uOff + i.val < 256 then
    let uIdx : Fin 256 := ⟨uOff + i.val, hu⟩
    let a0 := getSlotMod polyF151 polyF151_len st.p0 uIdx
    let a1 := getSlotMod polyF151 polyF151_len st.p1 uIdx
    let z := gfZero polyF151 polyF151_irreducible.1
    let nz0 := decide (a0 ≠ z)
    let nz1 := decide (a1 ≠ z)
    let d0_le_d1 := decide (st.d0 ≤ st.d1)
    let shift0 := nz0 && (!nz1 || d0_le_d1)
    let shift1 := nz1 && (!nz0 || !d0_le_d1)
    let any_shift := shift0 || shift1
    let elim := nz0 && nz1
    let u_src := if shift0 then a0 else a1
    let u_dst := if shift0 then a1 else a0
    let alpha := if elim then gfMul polyF151_irreducible.1 u_dst (gfInv polyF151_irreducible.1 u_src) else z
    let lvNext := min (i.val + 2) vLen
    let lnNext := min (i.val + 2) nLen
    let vnNextMask := lane4VnMask lvNext lnNext
    let vnPrevMask := lane4VnMask (lvNext - 1) (lnNext - 1)
    let uRemMask := lane4RangeMask (uOff + i.val + 1) 256
    let keepMask := lane4Or vnNextMask uRemMask
    let src := if shift0 then st.p0 else st.p1
    let dst := if shift0 then st.p1 else st.p0
    let srcScaled := bsMulScalar 151 r0x9 src alpha
    let dst1 := bsAndMask (bsXor dst srcScaled) keepMask
    let srcSq := bsSq151Fast src
    let srcMulU := bsMulScalar 151 r0x9 src u_src
    let srcNxt :=
      bsXor
        (bsAndMask (bsXor (bsShl2 (bsAndMask srcSq vnPrevMask)) srcMulU) vnNextMask)
        (bsAndMask (bsXor srcSq srcMulU) uRemMask)
    let src1 := if any_shift then srcNxt else src
    { p0 := if shift0 then src1 else dst1
      p1 := if shift0 then dst1 else src1
      d0 := st.d0 + if shift0 then 1 else 0
      d1 := st.d1 + if shift1 then 1 else 0 }
  else st

theorem packedStep151Fast_eq_packedStep {N : Nat} (K t : Nat) (i : Fin N) (st : PackedKLState 151) :
    packedStep151Fast K t i st =
      packedStep 151 r0x9 polyF151 polyF151_len polyF151_irreducible K t i st := by
  unfold packedStep151Fast packedStep
  by_cases hu : (256 - (K + 2 * t)) + i.val < 256
  · simp only [hu, ↓reduceDIte, bsSq151Fast_eq_bsSq]
  · simp only [hu, ↓reduceDIte]

/-- Computable `steps`-iteration packed KL runner. -/
def packedRun (m : Nat) (r : F2Poly) (f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) {N : Nat} (g rVec : Fin N → GF2Mod f)
    (K t : Nat) (hrUsed : K + 2 * t ≤ N) :
    (steps : Nat) → steps ≤ K + 2 * t → PackedKLState m
  | 0, _ => packedInit m f g rVec K t hrUsed
  | s + 1, hs =>
      packedStep m r f hfLen hirr K t ⟨s, Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hs) hrUsed⟩
        (packedRun m r f hfLen hirr g rVec K t hrUsed s (by omega))

def packedRun151Fast {N : Nat} (g rVec : Fin N → GF2_151)
    (K t : Nat) (hrUsed : K + 2 * t ≤ N) :
    (steps : Nat) → steps ≤ K + 2 * t → PackedKLState 151
  | 0, _ => packedInit 151 polyF151 g rVec K t hrUsed
  | s + 1, hs =>
      packedStep151Fast K t ⟨s, Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hs) hrUsed⟩
        (packedRun151Fast g rVec K t hrUsed s (by omega))

theorem packedRun151Fast_eq_packedRun {N : Nat} (g rVec : Fin N → GF2_151)
    (K t : Nat) (hrUsed : K + 2 * t ≤ N) :
    ∀ (steps : Nat) (hs : steps ≤ K + 2 * t),
      packedRun151Fast g rVec K t hrUsed steps hs =
        packedRun 151 r0x9 polyF151 polyF151_len polyF151_irreducible g rVec K t hrUsed steps hs
  | 0, _ => rfl
  | s + 1, hs => by
      have ih := packedRun151Fast_eq_packedRun g rVec K t hrUsed s (by omega)
      have hstep := packedStep151Fast_eq_packedStep K t
        (⟨s, Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hs) hrUsed⟩ : Fin N)
        (packedRun151Fast g rVec K t hrUsed s (by omega))
      unfold packedRun151Fast packedRun
      rw [hstep, ih]

def packedSelectWin {m : Nat} (st : PackedKLState m) : BitSliceVec m :=
  if st.d0 ≤ st.d1 then st.p0 else st.p1

/-! ## 3. Packed Init, Step, & Full-Loop Simulation Invariants -/

/-- State equivalence at completed step `doneSteps`: exact on `P0, P1, d0, d1`, and exact on
    `u0 j, u1 j` for `j < rUsed` (which is ALL `j : Fin N` when `rUsed = N`). -/
def StateRefinesUpTo {F : Type} {N : Nat} (rUsed : Nat) (stA stB : KLTruncState F N) : Prop :=
  stA.P0 = stB.P0 ∧ stA.P1 = stB.P1 ∧ stA.d0 = stB.d0 ∧ stA.d1 = stB.d1 ∧
  (∀ j : Fin N, j.val < rUsed → stA.u0 j = stB.u0 j ∧ stA.u1 j = stB.u1 j)

theorem stateRefinesUpTo_eq_of_eq {F : Type} {N : Nat} {stA stB : KLTruncState F N}
    (h : StateRefinesUpTo N stA stB) : stA = stB := by
  rcases h with ⟨hP0, hP1, hd0, hd1, hu⟩
  cases stA; cases stB
  simp only [KLTruncState.mk.injEq]
  refine ⟨hP0, hP1, ?_, ?_, hd0, hd1⟩
  · funext j; exact (hu j j.isLt).1
  · funext j; exact (hu j j.isLt).2

private theorem klPair_ext_fun {F : Type} {A B : KLPair F}
    (hV : ∀ a, A.V a = B.V a) (hN : ∀ b, A.N b = B.N b) : A = B := by
  cases A; cases B; simp only [KLPair.mk.injEq]; exact ⟨funext hV, funext hN⟩

theorem packedInit_clean_and_refines (m : Nat) (f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) {N : Nat} (g rVec : Fin N → GF2Mod f)
    (K t : Nat) (hK : 1 ≤ K) (hBound : 2 * K + 3 * t < 255) (hrUsed : K + 2 * t ≤ N) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    let st := packedInit m f g rVec K t hrUsed
    PackedClean K t 0 st ∧
      StateRefinesUpTo (K + 2 * t)
        (unpackState f hfLen hirr K t 0 st)
        (klTruncInit g rVec K) := by
  letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
  let rUsed := K + 2 * t
  let uOff := 256 - rUsed
  have hDisj := lane4_strict_slot_disjointness K t hK hBound
  rcases hDisj with ⟨hr256, hu2, _⟩
  have hClean : PackedClean K t 0 (packedInit m f g rVec K t hrUsed) := by
    unfold PackedClean packedInit
    refine ⟨(bsAndMask_eq_self_iff _ _).2 ?_, (bsAndMask_eq_self_iff _ _).2 ?_⟩
    · intro s hm
      have hmask := lane4GetBit_activeMask K t 0 s
      rw [hm] at hmask
      have hu_lt : ¬ (uOff ≤ s.val) := by
        intro hle
        dsimp only [uOff, rUsed] at hle
        have h' : 256 - (K + 2 * t) + 0 ≤ s.val := by omega
        simp only [h', decide_true, Bool.or_true] at hmask
        exact Bool.noConfusion hmask
      have hs1 : s ≠ ⟨1, by decide⟩ := by
        intro heq
        have hsval : s.val = 1 := congrArg Fin.val heq
        have hn : s.val / 2 < min (0 + 1) (K + t) := by omega
        have hodd : ¬ (s.val % 2 = 0) := by omega
        simp only [hodd, ↓reduceIte, hn, decide_true, Bool.true_or] at hmask
        exact Bool.noConfusion hmask
      have hpack := congrArg GF2Mod.poly
        (getSlotMod_packLoop f hfLen uOff g rUsed hrUsed (by omega)
          (bsPackSlot (bsZero m) ⟨1, by decide⟩ pOne) s)
      have hnot_u : ¬ (uOff ≤ s.val ∧ s.val < uOff + rUsed) := fun h => hu_lt h.1
      rw [dite_eq_right hnot_u] at hpack
      have hslot1 := getSlotMod_bsPackSlot f hfLen (bsZero m) ⟨1, by decide⟩ s (1 : GF2Mod f)
      have h1eq : (1 : GF2Mod f).poly = pOne := rfl
      rw [h1eq] at hslot1
      rw [hslot1, ite_eq_right (fun h => False.elim (hs1 h))] at hpack
      change getSlot _ s = pZero
      exact hpack.trans (getSlot_bsZero m s)
    · intro s hm
      have hmask := lane4GetBit_activeMask K t 0 s
      rw [hm] at hmask
      have hu_lt : ¬ (uOff ≤ s.val) := by
        intro hle
        dsimp only [uOff, rUsed] at hle
        have h' : 256 - (K + 2 * t) + 0 ≤ s.val := by omega
        simp only [h', decide_true, Bool.or_true] at hmask
        exact Bool.noConfusion hmask
      have hs0 : s ≠ ⟨0, by decide⟩ := by
        intro heq
        have hsval : s.val = 0 := congrArg Fin.val heq
        have hv : s.val / 2 < min (0 + 1) (t + 1) := by omega
        have heven : s.val % 2 = 0 := by omega
        simp only [heven, ↓reduceIte, hv, decide_true, Bool.true_or] at hmask
        exact Bool.noConfusion hmask
      have hpack := congrArg GF2Mod.poly
        (getSlotMod_packLoop f hfLen uOff rVec rUsed hrUsed (by omega)
          (bsPackSlot (bsZero m) ⟨0, by decide⟩ pOne) s)
      have hnot_u : ¬ (uOff ≤ s.val ∧ s.val < uOff + rUsed) := fun h => hu_lt h.1
      rw [dite_eq_right hnot_u] at hpack
      have hslot0 := getSlotMod_bsPackSlot f hfLen (bsZero m) ⟨0, by decide⟩ s (1 : GF2Mod f)
      have h1eq : (1 : GF2Mod f).poly = pOne := rfl
      rw [h1eq] at hslot0
      rw [hslot0, ite_eq_right (fun h => False.elim (hs0 h))] at hpack
      change getSlot _ s = pZero
      exact hpack.trans (getSlot_bsZero m s)
  refine ⟨hClean, ?_⟩
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · apply klPair_ext_fun
    · intro a
      unfold unpackState unpackPair klTruncInit packedInit
      dsimp only
      have hlv : min (0 + 1) (t + 1) = 1 := by omega
      rw [hlv]
      by_cases ha : a < 1 ∧ 2 * a < 256
      · have ha0 : a = 0 := by omega
        subst ha0
        simp only [ha, and_self, ↓reduceDIte]
        have huNot : ¬ (uOff ≤ (⟨0, by decide⟩ : Fin 256).val ∧ (⟨0, by decide⟩ : Fin 256).val < uOff + rUsed) := by
          dsimp only; omega
        rw [getSlotMod_packLoop f hfLen uOff g rUsed hrUsed (by omega), dite_eq_right huNot]
        have hbs := getSlotMod_bsPackSlot f hfLen (bsZero m) ⟨1, by decide⟩ ⟨0, by decide⟩ (1 : GF2Mod f)
        have hne : (⟨0, by decide⟩ : Fin 256) ≠ ⟨1, by decide⟩ := by decide
        have h1eq : (1 : GF2Mod f).poly = pOne := rfl
        rw [h1eq] at hbs
        rw [hbs, ite_eq_right (fun h => False.elim (hne h)), getSlotMod_bsZero f hfLen hirr]
      · rw [dite_eq_right ha]; rfl
    · intro b
      unfold unpackState unpackPair klTruncInit packedInit
      dsimp only
      have hln : min (0 + 1) (K + t) = 1 := by omega
      rw [hln]
      by_cases hb : b < 1 ∧ 2 * b + 1 < 256
      · have hb0 : b = 0 := by omega
        subst hb0
        simp only [hb, and_self, ↓reduceDIte]
        have huNot : ¬ (uOff ≤ (⟨1, by decide⟩ : Fin 256).val ∧ (⟨1, by decide⟩ : Fin 256).val < uOff + rUsed) := by
          dsimp only; omega
        rw [getSlotMod_packLoop f hfLen uOff g rUsed hrUsed (by omega), dite_eq_right huNot]
        have hbs := getSlotMod_bsPackSlot f hfLen (bsZero m) ⟨1, by decide⟩ ⟨1, by decide⟩ (1 : GF2Mod f)
        have h1eq : (1 : GF2Mod f).poly = pOne := rfl
        rw [h1eq] at hbs
        rw [hbs, ite_eq_left rfl]
        rfl
      · have hne0 : b ≠ 0 := by omega
        rw [dite_eq_right hb, ite_eq_right (fun h => False.elim (hne0 h))]; rfl
  · apply klPair_ext_fun
    · intro a
      unfold unpackState unpackPair klTruncInit packedInit
      dsimp only
      have hlv : min (0 + 1) (t + 1) = 1 := by omega
      rw [hlv]
      by_cases ha : a < 1 ∧ 2 * a < 256
      · have ha0 : a = 0 := by omega
        subst ha0
        simp only [ha, and_self, ↓reduceDIte]
        have huNot : ¬ (uOff ≤ (⟨0, by decide⟩ : Fin 256).val ∧ (⟨0, by decide⟩ : Fin 256).val < uOff + rUsed) := by
          dsimp only; omega
        rw [getSlotMod_packLoop f hfLen uOff rVec rUsed hrUsed (by omega), dite_eq_right huNot]
        have hbs := getSlotMod_bsPackSlot f hfLen (bsZero m) ⟨0, by decide⟩ ⟨0, by decide⟩ (1 : GF2Mod f)
        have h1eq : (1 : GF2Mod f).poly = pOne := rfl
        rw [h1eq] at hbs
        rw [hbs, ite_eq_left rfl]
        rfl
      · have hne0 : a ≠ 0 := by omega
        rw [dite_eq_right ha, ite_eq_right (fun h => False.elim (hne0 h))]; rfl
    · intro b
      unfold unpackState unpackPair klTruncInit packedInit
      dsimp only
      have hln : min (0 + 1) (K + t) = 1 := by omega
      rw [hln]
      by_cases hb : b < 1 ∧ 2 * b + 1 < 256
      · have hb0 : b = 0 := by omega
        subst hb0
        simp only [hb, and_self, ↓reduceDIte]
        have huNot : ¬ (uOff ≤ (⟨1, by decide⟩ : Fin 256).val ∧ (⟨1, by decide⟩ : Fin 256).val < uOff + rUsed) := by
          dsimp only; omega
        rw [getSlotMod_packLoop f hfLen uOff rVec rUsed hrUsed (by omega), dite_eq_right huNot]
        have hbs := getSlotMod_bsPackSlot f hfLen (bsZero m) ⟨0, by decide⟩ ⟨1, by decide⟩ (1 : GF2Mod f)
        have hne : (⟨1, by decide⟩ : Fin 256) ≠ ⟨0, by decide⟩ := by decide
        have h1eq : (1 : GF2Mod f).poly = pOne := rfl
        rw [h1eq] at hbs
        rw [hbs, ite_eq_right (fun h => False.elim (hne h)), getSlotMod_bsZero f hfLen hirr]
      · rw [dite_eq_right hb]; rfl
  · intro j hj
    unfold unpackState klTruncInit packedInit
    dsimp only
    have huj : uOff + j.val < 256 := by dsimp only [uOff, rUsed]; omega
    have hc : 0 ≤ j.val ∧ j.val < rUsed ∧ uOff + j.val < 256 := ⟨Nat.zero_le _, hj, huj⟩
    have huIn : uOff ≤ (⟨uOff + j.val, huj⟩ : Fin 256).val ∧
        (⟨uOff + j.val, huj⟩ : Fin 256).val < uOff + rUsed := by dsimp only; omega
    have hsub : (⟨uOff + j.val, huj⟩ : Fin 256).val - uOff = j.val := by dsimp only; omega
    refine ⟨?_, ?_⟩
    · rw [dite_eq_left hc, getSlotMod_packLoop f hfLen uOff g rUsed hrUsed (by omega), dite_eq_left huIn]
      exact congrArg g (Fin.ext hsub)
    · rw [dite_eq_left hc, getSlotMod_packLoop f hfLen uOff rVec rUsed hrUsed (by omega), dite_eq_left huIn]
      exact congrArg rVec (Fin.ext hsub)

private theorem char2_add_self {F : Type} [IsCharTwoField F] (x : F) : x + x = 0 :=
  IsCharTwoField.char_two x

private theorem char2_elim_zero {F : Type} [IsCharTwoField F] (u_dst u_src : F)
    (hs : u_src ≠ 0) : u_dst + (u_dst * u_src⁻¹) * u_src = 0 := by
  rw [IsField.mul_assoc, IsField.mul_comm u_src⁻¹ u_src, IsField.mul_inv_cancel u_src hs,
    IsField.mul_one]
  exact char2_add_self u_dst

private theorem char2_step_u_src_zero {F : Type} [IsCharTwoField F] (u_src : F) :
    frob u_src + u_src * u_src = 0 := by
  change u_src * u_src + u_src * u_src = 0
  exact char2_add_self _

private theorem unpackState_P0_V (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) {N : Nat} (K t doneSteps : Nat) (st : PackedKLState m) (a : Nat) :
    (unpackState (N := N) f hfLen hirr K t doneSteps st).P0.V a =
      if h : a < min (doneSteps + 1) (t + 1) ∧ 2 * a < 256 then
        getSlotMod f hfLen st.p0 ⟨2 * a, h.2⟩
      else gfZero f hirr.1 := rfl

private theorem unpackState_P0_N (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) {N : Nat} (K t doneSteps : Nat) (st : PackedKLState m) (b : Nat) :
    (unpackState (N := N) f hfLen hirr K t doneSteps st).P0.N b =
      if h : b < min (doneSteps + 1) (K + t) ∧ 2 * b + 1 < 256 then
        getSlotMod f hfLen st.p0 ⟨2 * b + 1, h.2⟩
      else gfZero f hirr.1 := rfl

private theorem unpackState_P1_V (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) {N : Nat} (K t doneSteps : Nat) (st : PackedKLState m) (a : Nat) :
    (unpackState (N := N) f hfLen hirr K t doneSteps st).P1.V a =
      if h : a < min (doneSteps + 1) (t + 1) ∧ 2 * a < 256 then
        getSlotMod f hfLen st.p1 ⟨2 * a, h.2⟩
      else gfZero f hirr.1 := rfl

private theorem unpackState_P1_N (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) {N : Nat} (K t doneSteps : Nat) (st : PackedKLState m) (b : Nat) :
    (unpackState (N := N) f hfLen hirr K t doneSteps st).P1.N b =
      if h : b < min (doneSteps + 1) (K + t) ∧ 2 * b + 1 < 256 then
        getSlotMod f hfLen st.p1 ⟨2 * b + 1, h.2⟩
      else gfZero f hirr.1 := rfl

private theorem unpackState_u0 (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) {N : Nat} (K t doneSteps : Nat) (st : PackedKLState m) (j : Fin N) :
    (unpackState (N := N) f hfLen hirr K t doneSteps st).u0 j =
      if h : doneSteps ≤ j.val ∧ j.val < K + 2 * t ∧ (256 - (K + 2 * t)) + j.val < 256 then
        getSlotMod f hfLen st.p0 ⟨(256 - (K + 2 * t)) + j.val, h.2.2⟩
      else gfZero f hirr.1 := rfl

private theorem unpackState_u1 (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) {N : Nat} (K t doneSteps : Nat) (st : PackedKLState m) (j : Fin N) :
    (unpackState (N := N) f hfLen hirr K t doneSteps st).u1 j =
      if h : doneSteps ≤ j.val ∧ j.val < K + 2 * t ∧ (256 - (K + 2 * t)) + j.val < 256 then
        getSlotMod f hfLen st.p1 ⟨(256 - (K + 2 * t)) + j.val, h.2.2⟩
      else gfZero f hirr.1 := rfl

theorem packedStep_clean_and_refines (m : Nat) (r f : F2Poly) (hr : r.val.length ≤ m)
    (hfLen : f.val.length = m + 1) (hfDef : f = pAdd (pPowX m) r) (hirr : IsIrreducible f)
    {N : Nat} (K t : Nat) (hK : 1 ≤ K) (hBound : 2 * K + 3 * t < 255)
    (i : Fin N) (hi : i.val < K + 2 * t) (st : PackedKLState m)
    (hClean : PackedClean K t i.val st) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    let st' := packedStep m r f hfLen hirr K t i st
    PackedClean K t (i.val + 1) st' ∧
      StateRefinesUpTo (K + 2 * t)
        (unpackState f hfLen hirr K t (i.val + 1) st')
        (klTruncStep K t i (unpackState f hfLen hirr K t i.val st)) := by
  letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
  let rUsed := K + 2 * t
  let uOff := 256 - rUsed
  let vLen := t + 1
  let nLen := K + t
  have hDisj := lane4_strict_slot_disjointness K t hK hBound
  rcases hDisj with ⟨hr256, hu2, hStepDisj⟩
  have hStepI := hStepDisj i.val hi
  rcases hStepI with ⟨hmax_vn, hu_lt, hAll⟩
  let lv := min (i.val + 1) vLen
  let ln := min (i.val + 1) nLen
  let lvNext := min (i.val + 2) vLen
  let lnNext := min (i.val + 2) nLen
  have h2a_lt_u : ∀ a, a < lvNext → ¬ (256 - (K + 2 * t) + i.val ≤ 2 * a) := fun a ha => by
    dsimp only [lvNext, vLen] at ha hmax_vn; omega
  have h2b_lt_u : ∀ b, b < lnNext → ¬ (256 - (K + 2 * t) + i.val ≤ 2 * b + 1) := fun b hb => by
    dsimp only [lnNext, nLen] at hb hmax_vn; omega
  have h2a_not_ur : ∀ a, a < lvNext → ¬ (uOff + i.val + 1 ≤ 2 * a) := fun a ha => by
    have := h2a_lt_u a ha; dsimp only [uOff, rUsed]; omega
  have h2b_not_ur : ∀ b, b < lnNext → ¬ (uOff + i.val + 1 ≤ 2 * b + 1) := fun b hb => by
    have := h2b_lt_u b hb; dsimp only [uOff, rUsed]; omega
  have h2a_256 : ∀ a, a < lvNext → 2 * a < 256 := fun a ha => by
    have := h2a_lt_u a ha; omega
  have h2b_256 : ∀ b, b < lnNext → 2 * b + 1 < 256 := fun b hb => by
    have := h2b_lt_u b hb; omega
  have huj_256 : ∀ j : Fin N, j.val < rUsed → uOff + j.val < 256 := fun j hj => by
    dsimp only [uOff, rUsed]; omega
  have huj_not_ev : ∀ j : Fin N, i.val + 1 ≤ j.val → j.val < rUsed →
      (uOff + j.val) % 2 = 0 → ¬ ((uOff + j.val) / 2 < lvNext) := fun j hj1 hj2 hp => by
    dsimp only [lvNext, vLen, uOff, rUsed] at hmax_vn ⊢; omega
  have huj_not_od : ∀ j : Fin N, i.val + 1 ≤ j.val → j.val < rUsed →
      (uOff + j.val) % 2 ≠ 0 → ¬ ((uOff + j.val) / 2 < lnNext) := fun j hj1 hj2 hp => by
    dsimp only [lnNext, nLen, uOff, rUsed] at hmax_vn ⊢; omega
  have huIdx_ok : uOff + i.val < 256 := hu_lt
  let uIdx : Fin 256 := ⟨uOff + i.val, huIdx_ok⟩
  have hu0_eq : (unpackState f hfLen hirr K t i.val st).u0 i = getSlotMod f hfLen st.p0 uIdx := by
    dsimp only [unpackState]
    have hcond : i.val ≤ i.val ∧ i.val < rUsed ∧ uOff + i.val < 256 := ⟨Nat.le_refl _, hi, huIdx_ok⟩
    rw [dite_eq_left hcond]
  have hu1_eq : (unpackState f hfLen hirr K t i.val st).u1 i = getSlotMod f hfLen st.p1 uIdx := by
    dsimp only [unpackState]
    have hcond : i.val ≤ i.val ∧ i.val < rUsed ∧ uOff + i.val < 256 := ⟨Nat.le_refl _, hi, huIdx_ok⟩
    rw [dite_eq_left hcond]
  let a0 := getSlotMod f hfLen st.p0 uIdx
  let a1 := getSlotMod f hfLen st.p1 uIdx
  let z := gfZero f hirr.1
  let nz0 := decide (a0 ≠ z)
  let nz1 := decide (a1 ≠ z)
  let d0_le_d1 := decide (st.d0 ≤ st.d1)
  let shift0 := nz0 && (!nz1 || d0_le_d1)
  let shift1 := nz1 && (!nz0 || !d0_le_d1)
  let any_shift := shift0 || shift1
  let elim := nz0 && nz1
  let u_src := if shift0 then a0 else a1
  let u_dst := if shift0 then a1 else a0
  let alpha := if elim then gfMul hirr.1 u_dst (gfInv hirr.1 u_src) else z
  let vnNextMask := lane4VnMask lvNext lnNext
  let vnPrevMask := lane4VnMask (lvNext - 1) (lnNext - 1)
  let uRemMask := lane4RangeMask (uOff + i.val + 1) 256
  let keepMask := lane4Or vnNextMask uRemMask
  let src := if shift0 then st.p0 else st.p1
  let dst := if shift0 then st.p1 else st.p0
  have hActive_eq : activeMask K t (i.val + 1) = keepMask := by
    unfold activeMask keepMask vnNextMask uRemMask lvNext lnNext vLen nLen
    dsimp only [uOff, rUsed]
    have hu_eq : 256 - (K + 2 * t) + (i.val + 1) = 256 - (K + 2 * t) + i.val + 1 := by omega
    rw [hu_eq]
  have hSrcClean : src = bsAndMask src (activeMask K t i.val) := by
    cases hsh : shift0
    · simp only [src, hsh, Bool.false_eq_true, ↓reduceIte]; exact hClean.2
    · simp only [src, hsh, ↓reduceIte]; exact hClean.1
  have hDstClean : dst = bsAndMask dst (activeMask K t i.val) := by
    cases hsh : shift0
    · simp only [dst, hsh, Bool.false_eq_true, ↓reduceIte]; exact hClean.1
    · simp only [dst, hsh, ↓reduceIte]; exact hClean.2
  have hKeepContainsOld : ∀ s : Fin 256,
      lane4GetBit keepMask s = false →
      lane4GetBit (activeMask K t i.val) s = true →
      s = uIdx := by
    intro s hkf hact
    rw [lane4GetBit_activeMask] at hact
    have hkm := lane4GetBit_or vnNextMask uRemMask s
    rw [hkf] at hkm
    have hk_vn : lane4GetBit vnNextMask s = false := by
      cases h1 : lane4GetBit vnNextMask s
      · rfl
      · rw [h1] at hkm; exact Bool.noConfusion hkm
    have hk_ur : lane4GetBit uRemMask s = false := by
      cases h2 : lane4GetBit uRemMask s
      · rfl
      · rw [h2] at hkm; simp at hkm
    rw [lane4GetBit_vnMask] at hk_vn
    rw [lane4GetBit_rangeMask] at hk_ur
    have hs_lt : s.val < 256 := s.isLt
    have hs_not_u : ¬ (uOff + i.val + 1 ≤ s.val) := by
      intro hle
      have h1 : uOff + i.val + 1 ≤ s.val := hle
      have h2 : s.val < 256 := hs_lt
      simp only [h1, h2] at hk_ur
      exact Bool.noConfusion hk_ur
    have hu_old : uOff + i.val ≤ s.val := by
      by_cases hp : s.val % 2 = 0
      · have hnotv : ¬ (s.val / 2 < lvNext) := by
          simp only [hp, ↓reduceIte, decide_eq_false_iff_not] at hk_vn; exact hk_vn
        have hnotv_old : ¬ (s.val / 2 < min (i.val + 1) (t + 1)) := by
          dsimp only [lvNext, vLen] at hnotv; omega
        simp only [hp, ↓reduceIte, hnotv_old, decide_false, Bool.false_or, decide_eq_true_eq] at hact
        exact hact
      · have hnotn : ¬ (s.val / 2 < lnNext) := by
          simp only [hp, ↓reduceIte, decide_eq_false_iff_not] at hk_vn; exact hk_vn
        have hnotn_old : ¬ (s.val / 2 < min (i.val + 1) (K + t)) := by
          dsimp only [lnNext, nLen] at hnotn; omega
        simp only [hp, ↓reduceIte, hnotn_old, decide_false, Bool.false_or, decide_eq_true_eq] at hact
        exact hact
    dsimp only [uOff, rUsed] at hs_not_u
    exact Fin.ext (by dsimp only [uIdx, uOff, rUsed]; omega)
  let srcScaled := bsMulScalar m r src alpha
  let dst1 := bsAndMask (bsXor dst srcScaled) keepMask
  let srcSq := bsSq m r src
  let srcMulU := bsMulScalar m r src u_src
  let srcNxt :=
    bsXor
      (bsAndMask (bsXor (bsShl2 (bsAndMask srcSq vnPrevMask)) srcMulU) vnNextMask)
      (bsAndMask (bsXor srcSq srcMulU) uRemMask)
  let src1 := if any_shift then srcNxt else src
  have hDst1Clean : dst1 = bsAndMask dst1 keepMask := by
    apply (bsAndMask_eq_self_iff dst1 keepMask).2
    intro s hm
    dsimp only [dst1]
    rw [getSlot_bsAndMask, hm]
    rfl
  have hSrcNxtClean : srcNxt = bsAndMask srcNxt keepMask := by
    apply (bsAndMask_eq_self_iff srcNxt keepMask).2
    intro s hm
    have hkm := lane4GetBit_or vnNextMask uRemMask s
    rw [hm] at hkm
    have hk_vn : lane4GetBit vnNextMask s = false := by
      cases h1 : lane4GetBit vnNextMask s
      · rfl
      · rw [h1] at hkm; exact Bool.noConfusion hkm
    have hk_ur : lane4GetBit uRemMask s = false := by
      cases h2 : lane4GetBit uRemMask s
      · rfl
      · rw [h2] at hkm; simp at hkm
    dsimp only [srcNxt]
    rw [getSlot_bsXor, getSlot_bsAndMask, hk_vn, getSlot_bsAndMask, hk_ur]
    simp [pAdd_zero]
  have hSrc1Clean : src1 = bsAndMask src1 keepMask := by
    by_cases hAny : any_shift = true
    · simp only [src1, hAny, ↓reduceIte]; exact hSrcNxtClean
    · have hAnyF : any_shift = false := by
        cases h : any_shift
        · rfl
        · exact False.elim (hAny h)
      simp only [src1, hAnyF, Bool.false_eq_true, ↓reduceIte]
      have ha0z : a0 = 0 := by
        by_cases hnz : a0 = 0
        · exact hnz
        · exfalso
          have h0 : nz0 = true := by
            change decide (a0 ≠ 0) = true; exact decide_eq_true hnz
          by_cases h1 : nz1 = true
          · by_cases hd : d0_le_d1 = true
            · have hs0 : shift0 = true := by dsimp only [shift0]; simp only [h0, hd, Bool.or_true, Bool.and_self]
              have hAf : (shift0 || shift1) = false := hAnyF
              rw [hs0] at hAf; exact Bool.noConfusion hAf
            · have hdf : d0_le_d1 = false := by
                cases h : d0_le_d1
                · rfl
                · exact False.elim (hd h)
              have hs1 : shift1 = true := by dsimp only [shift1]; simp only [h1, hdf, Bool.not_false, Bool.or_true, Bool.and_self]
              have hAf : (shift0 || shift1) = false := hAnyF
              rw [hs1, Bool.or_true] at hAf; exact Bool.noConfusion hAf
          · have h1f : nz1 = false := by
              cases h : nz1
              · rfl
              · exact False.elim (h1 h)
            have hs0 : shift0 = true := by dsimp only [shift0]; simp only [h0, h1f, Bool.not_false, Bool.true_or, Bool.and_self]
            have hAf : (shift0 || shift1) = false := hAnyF
            rw [hs0] at hAf; exact Bool.noConfusion hAf
      have ha1z : a1 = 0 := by
        by_cases hnz : a1 = 0
        · exact hnz
        · exfalso
          have h1 : nz1 = true := by
            change decide (a1 ≠ 0) = true; exact decide_eq_true hnz
          have h0f : nz0 = false := by
            change decide (a0 ≠ 0) = false; simp [ha0z]
          have hs1 : shift1 = true := by
            dsimp only [shift1]; rw [h1, h0f]; rfl
          have hAf : (shift0 || shift1) = false := hAnyF
          rw [hs1, Bool.or_true] at hAf; exact Bool.noConfusion hAf
      have hSrcZ : getSlot src uIdx = pZero := by
        cases hsh : shift0
        · have hsrc : src = st.p1 := by simp only [src, hsh, Bool.false_eq_true, ↓reduceIte]
          rw [hsrc]
          exact (getSlotMod_eq_zero_iff f hfLen hirr st.p1 uIdx).1 ha1z
        · have hsrc : src = st.p0 := by simp only [src, hsh, ↓reduceIte]
          rw [hsrc]
          exact (getSlotMod_eq_zero_iff f hfLen hirr st.p0 uIdx).1 ha0z
      apply (bsAndMask_eq_self_iff src keepMask).2
      intro s hm
      by_cases hact : lane4GetBit (activeMask K t i.val) s = false
      · exact ((bsAndMask_eq_self_iff src (activeMask K t i.val)).1 hSrcClean) s hact
      · have hactT : lane4GetBit (activeMask K t i.val) s = true := by
          cases h : lane4GetBit (activeMask K t i.val) s
          · exact False.elim (hact h)
          · rfl
        rw [hKeepContainsOld s hm hactT]
        exact hSrcZ
  have hpacked_unfold : packedStep m r f hfLen hirr K t i st =
      { p0 := if shift0 then src1 else dst1
        p1 := if shift0 then dst1 else src1
        d0 := st.d0 + if shift0 then 1 else 0
        d1 := st.d1 + if shift1 then 1 else 0 } := by
    unfold packedStep
    have hu256 : 256 - (K + 2 * t) + i.val < 256 := huIdx_ok
    rw [dite_eq_left hu256]
  have hStepClean : PackedClean K t (i.val + 1) (packedStep m r f hfLen hirr K t i st) := by
    unfold PackedClean
    rw [hpacked_unfold, hActive_eq]
    dsimp only
    refine ⟨?_, ?_⟩
    · cases hsh : shift0
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hDst1Clean
      · simp only [↓reduceIte]; exact hSrc1Clean
    · cases hsh : shift0
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hSrc1Clean
      · simp only [↓reduceIte]; exact hDst1Clean
  refine ⟨hStepClean, ?_⟩
  -- Slot lemmas for `V`, `N`, and remaining `u`:
  have hSrc_inactive_zero : ∀ s : Fin 256, lane4GetBit (activeMask K t i.val) s = false →
      getSlotMod f hfLen src s = 0 := fun s hm =>
    (getSlotMod_eq_zero_iff f hfLen hirr src s).2 (((bsAndMask_eq_self_iff _ _).1 hSrcClean) s hm)
  have hDst_inactive_zero : ∀ s : Fin 256, lane4GetBit (activeMask K t i.val) s = false →
      getSlotMod f hfLen dst s = 0 := fun s hm =>
    (getSlotMod_eq_zero_iff f hfLen hirr dst s).2 (((bsAndMask_eq_self_iff _ _).1 hDstClean) s hm)
  let stUn := unpackState (N := N) f hfLen hirr K t i.val st
  let src0 := klMaskPair lv ln (if shift0 = true then stUn.P0 else stUn.P1)
  let dst0 := klMaskPair lvNext lnNext (if shift0 = true then stUn.P1 else stUn.P0)
  have hSrc_V : ∀ (a : Nat) (ha : a < lvNext),
      getSlotMod f hfLen src ⟨2 * a, h2a_256 a ha⟩ = src0.V a := by
    intro a ha
    have ha256 := h2a_256 a ha
    by_cases hal : a < lv
    · cases hsh : shift0
      · have hL : src = st.p1 := by simp only [src, hsh, Bool.false_eq_true, ↓reduceIte]
        have hR : src0.V a = getSlotMod f hfLen st.p1 ⟨2 * a, ha256⟩ := by
          dsimp only [src0, klMaskPair]
          rw [ite_eq_left hal]
          simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          rw [unpackState_P1_V]
          exact dite_eq_left ⟨hal, ha256⟩
        rw [hL, hR]
      · have hL : src = st.p0 := by simp only [src, hsh, ↓reduceIte]
        have hR : src0.V a = getSlotMod f hfLen st.p0 ⟨2 * a, ha256⟩ := by
          dsimp only [src0, klMaskPair]
          rw [ite_eq_left hal]
          simp only [hsh, ↓reduceIte]
          rw [unpackState_P0_V]
          exact dite_eq_left ⟨hal, ha256⟩
        rw [hL, hR]
    · have hactF : lane4GetBit (activeMask K t i.val) ⟨2 * a, ha256⟩ = false := by
        rw [lane4GetBit_activeMask]
        have hmod : (2 * a) % 2 = 0 := Nat.mul_mod_right 2 a
        have hdiv : (2 * a) / 2 = a := Nat.mul_div_right a (by decide)
        have hnv : ¬ (a < min (i.val + 1) (t + 1)) := hal
        have hnu := h2a_lt_u a ha
        dsimp only
        rw [ite_eq_left hmod, hdiv, decide_eq_false hnv, decide_eq_false hnu]
        rfl
      rw [hSrc_inactive_zero ⟨2 * a, ha256⟩ hactF]
      dsimp only [src0, klMaskPair]
      rw [ite_eq_right (fun h => False.elim (hal h))]
  have hSrc_N : ∀ (b : Nat) (hb : b < lnNext),
      getSlotMod f hfLen src ⟨2 * b + 1, h2b_256 b hb⟩ = src0.N b := by
    intro b hb
    have hb256 := h2b_256 b hb
    by_cases hbl : b < ln
    · cases hsh : shift0
      · have hL : src = st.p1 := by simp only [src, hsh, Bool.false_eq_true, ↓reduceIte]
        have hR : src0.N b = getSlotMod f hfLen st.p1 ⟨2 * b + 1, hb256⟩ := by
          dsimp only [src0, klMaskPair]
          rw [ite_eq_left hbl]
          simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          rw [unpackState_P1_N]
          exact dite_eq_left ⟨hbl, hb256⟩
        rw [hL, hR]
      · have hL : src = st.p0 := by simp only [src, hsh, ↓reduceIte]
        have hR : src0.N b = getSlotMod f hfLen st.p0 ⟨2 * b + 1, hb256⟩ := by
          dsimp only [src0, klMaskPair]
          rw [ite_eq_left hbl]
          simp only [hsh, ↓reduceIte]
          rw [unpackState_P0_N]
          exact dite_eq_left ⟨hbl, hb256⟩
        rw [hL, hR]
    · have hactF : lane4GetBit (activeMask K t i.val) ⟨2 * b + 1, hb256⟩ = false := by
        rw [lane4GetBit_activeMask]
        have hmod : (2 * b + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * b + 1) / 2 = b := by omega
        have hnn : ¬ (b < min (i.val + 1) (K + t)) := hbl
        have hnu := h2b_lt_u b hb
        dsimp only
        rw [ite_eq_right (fun h => False.elim (hmod h)), hdiv, decide_eq_false hnn, decide_eq_false hnu]
        rfl
      rw [hSrc_inactive_zero ⟨2 * b + 1, hb256⟩ hactF]
      dsimp only [src0, klMaskPair]
      rw [ite_eq_right (fun h => False.elim (hbl h))]
  have hDst_V : ∀ (a : Nat) (ha : a < lvNext),
      getSlotMod f hfLen dst ⟨2 * a, h2a_256 a ha⟩ = dst0.V a := by
    intro a ha
    have ha256 := h2a_256 a ha
    by_cases hal : a < lv
    · cases hsh : shift0
      · have hL : dst = st.p0 := by simp only [dst, hsh, Bool.false_eq_true, ↓reduceIte]
        have hR : dst0.V a = getSlotMod f hfLen st.p0 ⟨2 * a, ha256⟩ := by
          dsimp only [dst0, klMaskPair]
          rw [ite_eq_left ha]
          simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          rw [unpackState_P0_V]
          exact dite_eq_left ⟨hal, ha256⟩
        rw [hL, hR]
      · have hL : dst = st.p1 := by simp only [dst, hsh, ↓reduceIte]
        have hR : dst0.V a = getSlotMod f hfLen st.p1 ⟨2 * a, ha256⟩ := by
          dsimp only [dst0, klMaskPair]
          rw [ite_eq_left ha]
          simp only [hsh, ↓reduceIte]
          rw [unpackState_P1_V]
          exact dite_eq_left ⟨hal, ha256⟩
        rw [hL, hR]
    · have hactF : lane4GetBit (activeMask K t i.val) ⟨2 * a, ha256⟩ = false := by
        rw [lane4GetBit_activeMask]
        have hmod : (2 * a) % 2 = 0 := Nat.mul_mod_right 2 a
        have hdiv : (2 * a) / 2 = a := Nat.mul_div_right a (by decide)
        have hnv : ¬ (a < min (i.val + 1) (t + 1)) := hal
        have hnu := h2a_lt_u a ha
        dsimp only
        rw [ite_eq_left hmod, hdiv, decide_eq_false hnv, decide_eq_false hnu]
        rfl
      rw [hDst_inactive_zero ⟨2 * a, ha256⟩ hactF]
      dsimp only [dst0, klMaskPair]
      rw [ite_eq_left ha]
      cases hsh : shift0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [unpackState_P0_V, dite_eq_right (fun h => hal h.1)]; rfl
      · simp only [↓reduceIte]
        rw [unpackState_P1_V, dite_eq_right (fun h => hal h.1)]; rfl
  have hDst_N : ∀ (b : Nat) (hb : b < lnNext),
      getSlotMod f hfLen dst ⟨2 * b + 1, h2b_256 b hb⟩ = dst0.N b := by
    intro b hb
    have hb256 := h2b_256 b hb
    by_cases hbl : b < ln
    · cases hsh : shift0
      · have hL : dst = st.p0 := by simp only [dst, hsh, Bool.false_eq_true, ↓reduceIte]
        have hR : dst0.N b = getSlotMod f hfLen st.p0 ⟨2 * b + 1, hb256⟩ := by
          dsimp only [dst0, klMaskPair]
          rw [ite_eq_left hb]
          simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          rw [unpackState_P0_N]
          exact dite_eq_left ⟨hbl, hb256⟩
        rw [hL, hR]
      · have hL : dst = st.p1 := by simp only [dst, hsh, ↓reduceIte]
        have hR : dst0.N b = getSlotMod f hfLen st.p1 ⟨2 * b + 1, hb256⟩ := by
          dsimp only [dst0, klMaskPair]
          rw [ite_eq_left hb]
          simp only [hsh, ↓reduceIte]
          rw [unpackState_P1_N]
          exact dite_eq_left ⟨hbl, hb256⟩
        rw [hL, hR]
    · have hactF : lane4GetBit (activeMask K t i.val) ⟨2 * b + 1, hb256⟩ = false := by
        rw [lane4GetBit_activeMask]
        have hmod : (2 * b + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * b + 1) / 2 = b := by omega
        have hnn : ¬ (b < min (i.val + 1) (K + t)) := hbl
        have hnu := h2b_lt_u b hb
        dsimp only
        rw [ite_eq_right (fun h => False.elim (hmod h)), hdiv, decide_eq_false hnn, decide_eq_false hnu]
        rfl
      rw [hDst_inactive_zero ⟨2 * b + 1, hb256⟩ hactF]
      dsimp only [dst0, klMaskPair]
      rw [ite_eq_left hb]
      cases hsh : shift0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [unpackState_P0_N, dite_eq_right (fun h => hbl h.1)]; rfl
      · simp only [↓reduceIte]
        rw [unpackState_P1_N, dite_eq_right (fun h => hbl h.1)]; rfl
  have hSrc_u : ∀ (j : Fin N) (hj1 : i.val ≤ j.val) (hj2 : j.val < rUsed),
      getSlotMod f hfLen src ⟨uOff + j.val, huj_256 j hj2⟩ =
        (if shift0 = true then stUn.u0 else stUn.u1) j := by
    intro j hj1 hj2
    have huj := huj_256 j hj2
    have hcond : i.val ≤ j.val ∧ j.val < K + 2 * t ∧ (256 - (K + 2 * t)) + j.val < 256 := ⟨hj1, hj2, huj⟩
    have hu_eq : (⟨uOff + j.val, huj⟩ : Fin 256) = ⟨(256 - (K + 2 * t)) + j.val, hcond.2.2⟩ := rfl
    cases hsh : shift0
    · simp only [src, hsh, Bool.false_eq_true, ↓reduceIte]
      change getSlotMod f hfLen st.p1 ⟨uOff + j.val, huj⟩ = stUn.u1 j
      rw [hu_eq, unpackState_u1, dite_eq_left hcond]
    · simp only [src, hsh, ↓reduceIte]
      change getSlotMod f hfLen st.p0 ⟨uOff + j.val, huj⟩ = stUn.u0 j
      rw [hu_eq, unpackState_u0, dite_eq_left hcond]
  have hDst_u : ∀ (j : Fin N) (hj1 : i.val ≤ j.val) (hj2 : j.val < rUsed),
      getSlotMod f hfLen dst ⟨uOff + j.val, huj_256 j hj2⟩ =
        (if shift0 = true then stUn.u1 else stUn.u0) j := by
    intro j hj1 hj2
    have huj := huj_256 j hj2
    have hcond : i.val ≤ j.val ∧ j.val < K + 2 * t ∧ (256 - (K + 2 * t)) + j.val < 256 := ⟨hj1, hj2, huj⟩
    have hu_eq : (⟨uOff + j.val, huj⟩ : Fin 256) = ⟨(256 - (K + 2 * t)) + j.val, hcond.2.2⟩ := rfl
    cases hsh : shift0
    · simp only [dst, hsh, Bool.false_eq_true, ↓reduceIte]
      change getSlotMod f hfLen st.p0 ⟨uOff + j.val, huj⟩ = stUn.u0 j
      rw [hu_eq, unpackState_u0, dite_eq_left hcond]
    · simp only [dst, hsh, ↓reduceIte]
      change getSlotMod f hfLen st.p1 ⟨uOff + j.val, huj⟩ = stUn.u1 j
      rw [hu_eq, unpackState_u1, dite_eq_left hcond]
  have hKeep_V : ∀ (a : Nat) (ha : a < lvNext),
      lane4GetBit keepMask ⟨2 * a, h2a_256 a ha⟩ = true := by
    intro a ha
    rw [lane4GetBit_or, lane4GetBit_vnMask]
    have hmod : (2 * a) % 2 = 0 := Nat.mul_mod_right 2 a
    have hdiv : (2 * a) / 2 = a := Nat.mul_div_right a (by decide)
    simp only [hmod, ↓reduceIte, hdiv, decide_eq_true ha, Bool.true_or]
  have hKeep_N : ∀ (b : Nat) (hb : b < lnNext),
      lane4GetBit keepMask ⟨2 * b + 1, h2b_256 b hb⟩ = true := by
    intro b hb
    rw [lane4GetBit_or, lane4GetBit_vnMask]
    have hmod : (2 * b + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * b + 1) / 2 = b := by omega
    simp only [hmod, ↓reduceIte, hdiv, decide_eq_true hb, Bool.true_or]
  have hKeep_u : ∀ (j : Fin N) (hj1 : i.val + 1 ≤ j.val) (hj2 : j.val < rUsed),
      lane4GetBit keepMask ⟨uOff + j.val, huj_256 j hj2⟩ = true := by
    intro j hj1 hj2
    rw [lane4GetBit_or, lane4GetBit_rangeMask]
    have hu12 : uOff + i.val + 1 ≤ (⟨uOff + j.val, huj_256 j hj2⟩ : Fin 256).val ∧
        (⟨uOff + j.val, huj_256 j hj2⟩ : Fin 256).val < 256 := ⟨by dsimp only; omega, huj_256 j hj2⟩
    rw [decide_eq_true hu12]
    exact Bool.or_true _
  have hDst1_V : ∀ (a : Nat) (ha : a < lvNext),
      getSlotMod f hfLen dst1 ⟨2 * a, h2a_256 a ha⟩ =
        dst0.V a + alpha * src0.V a := by
    intro a ha
    have ha256 := h2a_256 a ha
    dsimp only [dst1, srcScaled]
    rw [getSlotMod_bsAndMask f hfLen hirr _ keepMask ⟨2 * a, ha256⟩, hKeep_V a ha]
    simp only [↓reduceIte]
    rw [getSlotMod_bsXor f hfLen hirr, getSlotMod_bsMulScalar m r hr f hfLen hfDef hirr,
      hDst_V a ha, hSrc_V a ha, IsField.mul_comm (src0.V a) alpha]
  have hDst1_N : ∀ (b : Nat) (hb : b < lnNext),
      getSlotMod f hfLen dst1 ⟨2 * b + 1, h2b_256 b hb⟩ =
        dst0.N b + alpha * src0.N b := by
    intro b hb
    have hb256 := h2b_256 b hb
    dsimp only [dst1, srcScaled]
    rw [getSlotMod_bsAndMask f hfLen hirr _ keepMask ⟨2 * b + 1, hb256⟩, hKeep_N b hb]
    simp only [↓reduceIte]
    rw [getSlotMod_bsXor f hfLen hirr, getSlotMod_bsMulScalar m r hr f hfLen hfDef hirr,
      hDst_N b hb, hSrc_N b hb, IsField.mul_comm (src0.N b) alpha]
  have hDst1_u : ∀ (j : Fin N) (hj1 : i.val + 1 ≤ j.val) (hj2 : j.val < rUsed),
      getSlotMod f hfLen dst1 ⟨uOff + j.val, huj_256 j hj2⟩ =
        (if shift0 = true then stUn.u1 else stUn.u0) j +
          alpha * (if shift0 = true then stUn.u0 else stUn.u1) j := by
    intro j hj1 hj2
    have huj := huj_256 j hj2
    dsimp only [dst1, srcScaled]
    rw [getSlotMod_bsAndMask f hfLen hirr _ keepMask ⟨uOff + j.val, huj⟩, hKeep_u j hj1 hj2]
    simp only [↓reduceIte]
    rw [getSlotMod_bsXor f hfLen hirr, getSlotMod_bsMulScalar m r hr f hfLen hfDef hirr,
      hDst_u j (by omega) hj2, hSrc_u j (by omega) hj2, IsField.mul_comm _ alpha]
  let srcSh := klMaskPair (lvNext - 1) (lnNext - 1) src0
  have hSrcNxt_V : ∀ (a : Nat) (ha : a < lvNext),
      getSlotMod f hfLen srcNxt ⟨2 * a, h2a_256 a ha⟩ =
        linFrobShift srcSh.V a + u_src * src0.V a := by
    intro a ha
    have ha256 := h2a_256 a ha
    have hvnT : lane4GetBit vnNextMask ⟨2 * a, ha256⟩ = true := by
      rw [lane4GetBit_vnMask]
      have hmod : (2 * a) % 2 = 0 := Nat.mul_mod_right 2 a
      have hdiv : (2 * a) / 2 = a := Nat.mul_div_right a (by decide)
      simp only [hmod, ↓reduceIte, hdiv, decide_eq_true ha]
    have hurF : lane4GetBit uRemMask ⟨2 * a, ha256⟩ = false := by
      rw [lane4GetBit_rangeMask]
      have hnot1 : ¬ (uOff + i.val + 1 ≤ (⟨2 * a, ha256⟩ : Fin 256).val ∧
          (⟨2 * a, ha256⟩ : Fin 256).val < 256) := fun h => h2a_not_ur a ha h.1
      exact decide_eq_false hnot1
    dsimp only [srcNxt, srcSq, srcMulU]
    rw [getSlotMod_bsXor f hfLen hirr,
      getSlotMod_bsAndMask f hfLen hirr _ vnNextMask ⟨2 * a, ha256⟩, hvnT,
      getSlotMod_bsAndMask f hfLen hirr _ uRemMask ⟨2 * a, ha256⟩, hurF]
    simp only [↓reduceIte, Bool.false_eq_true, IsField.add_zero]
    rw [getSlotMod_bsXor f hfLen hirr,
      getSlotMod_bsMulScalar m r hr f hfLen hfDef hirr,
      hSrc_V a ha, IsField.mul_comm (src0.V a) u_src,
      getSlotMod_bsShl2 f hfLen hirr]
    cases a with
    | zero =>
        have hlt2 : (⟨2 * 0, ha256⟩ : Fin 256).val < 2 := by dsimp only; omega
        rw [dite_eq_left hlt2]; rfl
    | succ a' =>
        have hge2 : ¬ ((⟨2 * (a' + 1), ha256⟩ : Fin 256).val < 2) := by dsimp only; omega
        rw [dite_eq_right hge2]
        have hsub2 : (⟨2 * (a' + 1), ha256⟩ : Fin 256).val - 2 = 2 * a' := by dsimp only; omega
        have ha'256 := h2a_256 a' (by omega)
        have hfin : (⟨(⟨2 * (a' + 1), ha256⟩ : Fin 256).val - 2, by omega⟩ : Fin 256) = ⟨2 * a', ha'256⟩ :=
          Fin.ext hsub2
        rw [hfin, getSlotMod_bsAndMask f hfLen hirr _ vnPrevMask ⟨2 * a', ha'256⟩]
        have ha'lt : a' < lvNext - 1 := by omega
        have hprevT : lane4GetBit vnPrevMask ⟨2 * a', ha'256⟩ = true := by
          rw [lane4GetBit_vnMask]
          have hmod : (2 * a') % 2 = 0 := Nat.mul_mod_right 2 a'
          have hdiv : (2 * a') / 2 = a' := Nat.mul_div_right a' (by decide)
          simp only [hmod, ↓reduceIte, hdiv, decide_eq_true ha'lt]
        rw [hprevT]
        simp only [↓reduceIte]
        rw [getSlotMod_bsSq m r hr f hfLen hfDef hirr src ⟨2 * a', ha'256⟩, hSrc_V a' (by omega)]
        change frob (src0.V a') + u_src * src0.V (a' + 1) =
          frob (if a' < lvNext - 1 then src0.V a' else 0) + u_src * src0.V (a' + 1)
        rw [ite_eq_left ha'lt]
  have hSrcNxt_N : ∀ (b : Nat) (hb : b < lnNext),
      getSlotMod f hfLen srcNxt ⟨2 * b + 1, h2b_256 b hb⟩ =
        linFrobShift srcSh.N b + u_src * src0.N b := by
    intro b hb
    have hb256 := h2b_256 b hb
    have hvnT : lane4GetBit vnNextMask ⟨2 * b + 1, hb256⟩ = true := by
      rw [lane4GetBit_vnMask]
      have hmod : (2 * b + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * b + 1) / 2 = b := by omega
      simp only [hmod, ↓reduceIte, hdiv, decide_eq_true hb]
    have hurF : lane4GetBit uRemMask ⟨2 * b + 1, hb256⟩ = false := by
      rw [lane4GetBit_rangeMask]
      have hnot1 : ¬ (uOff + i.val + 1 ≤ (⟨2 * b + 1, hb256⟩ : Fin 256).val ∧
          (⟨2 * b + 1, hb256⟩ : Fin 256).val < 256) := fun h => h2b_not_ur b hb h.1
      exact decide_eq_false hnot1
    dsimp only [srcNxt, srcSq, srcMulU]
    rw [getSlotMod_bsXor f hfLen hirr,
      getSlotMod_bsAndMask f hfLen hirr _ vnNextMask ⟨2 * b + 1, hb256⟩, hvnT,
      getSlotMod_bsAndMask f hfLen hirr _ uRemMask ⟨2 * b + 1, hb256⟩, hurF]
    simp only [↓reduceIte, Bool.false_eq_true, IsField.add_zero]
    rw [getSlotMod_bsXor f hfLen hirr,
      getSlotMod_bsMulScalar m r hr f hfLen hfDef hirr,
      hSrc_N b hb, IsField.mul_comm (src0.N b) u_src,
      getSlotMod_bsShl2 f hfLen hirr]
    cases b with
    | zero =>
        have hlt2 : (⟨2 * 0 + 1, hb256⟩ : Fin 256).val < 2 := by dsimp only; omega
        rw [dite_eq_left hlt2]; rfl
    | succ b' =>
        have hge2 : ¬ ((⟨2 * (b' + 1) + 1, hb256⟩ : Fin 256).val < 2) := by dsimp only; omega
        rw [dite_eq_right hge2]
        have hsub2 : (⟨2 * (b' + 1) + 1, hb256⟩ : Fin 256).val - 2 = 2 * b' + 1 := by dsimp only; omega
        have hb'256 := h2b_256 b' (by omega)
        have hfin : (⟨(⟨2 * (b' + 1) + 1, hb256⟩ : Fin 256).val - 2, by omega⟩ : Fin 256) = ⟨2 * b' + 1, hb'256⟩ :=
          Fin.ext hsub2
        rw [hfin, getSlotMod_bsAndMask f hfLen hirr _ vnPrevMask ⟨2 * b' + 1, hb'256⟩]
        have hb'lt : b' < lnNext - 1 := by omega
        have hprevT : lane4GetBit vnPrevMask ⟨2 * b' + 1, hb'256⟩ = true := by
          rw [lane4GetBit_vnMask]
          have hmod : (2 * b' + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * b' + 1) / 2 = b' := by omega
          simp only [hmod, ↓reduceIte, hdiv, decide_eq_true hb'lt]
        rw [hprevT]
        simp only [↓reduceIte]
        rw [getSlotMod_bsSq m r hr f hfLen hfDef hirr src ⟨2 * b' + 1, hb'256⟩, hSrc_N b' (by omega)]
        change frob (src0.N b') + u_src * src0.N (b' + 1) =
          frob (if b' < lnNext - 1 then src0.N b' else 0) + u_src * src0.N (b' + 1)
        rw [ite_eq_left hb'lt]
  have hSrcNxt_u : ∀ (j : Fin N) (hj1 : i.val + 1 ≤ j.val) (hj2 : j.val < rUsed),
      getSlotMod f hfLen srcNxt ⟨uOff + j.val, huj_256 j hj2⟩ =
        frob ((if shift0 = true then stUn.u0 else stUn.u1) j) +
          u_src * ((if shift0 = true then stUn.u0 else stUn.u1) j) := by
    intro j hj1 hj2
    have huj := huj_256 j hj2
    have hvnF : lane4GetBit vnNextMask ⟨uOff + j.val, huj⟩ = false := by
      rw [lane4GetBit_vnMask]
      by_cases hp : (uOff + j.val) % 2 = 0
      · have hnot := huj_not_ev j hj1 hj2 hp
        simp only [hp, ↓reduceIte, decide_eq_false hnot]
      · have hnot := huj_not_od j hj1 hj2 hp
        simp only [hp, ↓reduceIte, decide_eq_false hnot]
    have hurT : lane4GetBit uRemMask ⟨uOff + j.val, huj⟩ = true := by
      rw [lane4GetBit_rangeMask]
      have hu12 : uOff + i.val + 1 ≤ (⟨uOff + j.val, huj⟩ : Fin 256).val ∧
          (⟨uOff + j.val, huj⟩ : Fin 256).val < 256 := ⟨by dsimp only; omega, huj⟩
      exact decide_eq_true hu12
    dsimp only [srcNxt, srcSq, srcMulU]
    rw [getSlotMod_bsXor f hfLen hirr,
      getSlotMod_bsAndMask f hfLen hirr _ vnNextMask ⟨uOff + j.val, huj⟩, hvnF,
      getSlotMod_bsAndMask f hfLen hirr _ uRemMask ⟨uOff + j.val, huj⟩, hurT]
    simp only [Bool.false_eq_true, ↓reduceIte, IsField.zero_add]
    rw [getSlotMod_bsXor f hfLen hirr,
      getSlotMod_bsSq m r hr f hfLen hfDef hirr src ⟨uOff + j.val, huj⟩,
      getSlotMod_bsMulScalar m r hr f hfLen hfDef hirr src u_src ⟨uOff + j.val, huj⟩,
      hSrc_u j (by omega) hj2, IsField.mul_comm _ u_src]
  have hSrc1_V : ∀ (a : Nat) (ha : a < lvNext),
      getSlotMod f hfLen src1 ⟨2 * a, h2a_256 a ha⟩ =
        if any_shift = true then linFrobShift srcSh.V a + u_src * src0.V a else src0.V a := by
    intro a ha
    by_cases hAny : any_shift = true
    · simp only [src1, hAny, ↓reduceIte]
      exact hSrcNxt_V a ha
    · dsimp only [src1]
      rw [ite_eq_right (fun h => False.elim (hAny h)), ite_eq_right (fun h => False.elim (hAny h))]
      exact hSrc_V a ha
  have hSrc1_N : ∀ (b : Nat) (hb : b < lnNext),
      getSlotMod f hfLen src1 ⟨2 * b + 1, h2b_256 b hb⟩ =
        if any_shift = true then linFrobShift srcSh.N b + u_src * src0.N b else src0.N b := by
    intro b hb
    by_cases hAny : any_shift = true
    · simp only [src1, hAny, ↓reduceIte]
      exact hSrcNxt_N b hb
    · dsimp only [src1]
      rw [ite_eq_right (fun h => False.elim (hAny h)), ite_eq_right (fun h => False.elim (hAny h))]
      exact hSrc_N b hb
  have hSrc1_u : ∀ (j : Fin N) (hj1 : i.val + 1 ≤ j.val) (hj2 : j.val < rUsed),
      getSlotMod f hfLen src1 ⟨uOff + j.val, huj_256 j hj2⟩ =
        if any_shift = true then
          frob ((if shift0 = true then stUn.u0 else stUn.u1) j) +
            u_src * ((if shift0 = true then stUn.u0 else stUn.u1) j)
        else (if shift0 = true then stUn.u0 else stUn.u1) j := by
    intro j hj1 hj2
    by_cases hAny : any_shift = true
    · simp only [src1, hAny, ↓reduceIte]
      exact hSrcNxt_u j hj1 hj2
    · dsimp only [src1]
      rw [ite_eq_right (fun h => False.elim (hAny h)), ite_eq_right (fun h => False.elim (hAny h))]
      exact hSrc_u j (by omega) hj2
  -- Align `decide` instances between `packedStep` (`DecidableEq`) and `klTruncStep` (`Classical.propDecidable`):
  have hNz0 : ∀ inst : Decidable (stUn.u0 i ≠ 0), @decide (stUn.u0 i ≠ 0) inst = nz0 := by
    intro inst
    by_cases h : stUn.u0 i = 0
    · have ha0 : a0 = 0 := hu0_eq.symm.trans h
      rw [@decide_eq_false (stUn.u0 i ≠ 0) inst (fun hn => hn h)]
      dsimp only [nz0]; rw [ha0, show z = 0 from rfl]; simp only [ne_eq, not_true_eq_false, decide_false]
    · have ha0 : a0 ≠ 0 := fun hz => h (hu0_eq.trans hz)
      rw [@decide_eq_true (stUn.u0 i ≠ 0) inst h]
      dsimp only [nz0]; rw [show z = 0 from rfl]; simp only [ne_eq, ha0, not_false_eq_true, decide_true]
  have hNz1 : ∀ inst : Decidable (stUn.u1 i ≠ 0), @decide (stUn.u1 i ≠ 0) inst = nz1 := by
    intro inst
    by_cases h : stUn.u1 i = 0
    · have ha1 : a1 = 0 := hu1_eq.symm.trans h
      rw [@decide_eq_false (stUn.u1 i ≠ 0) inst (fun hn => hn h)]
      dsimp only [nz1]; rw [ha1, show z = 0 from rfl]; simp only [ne_eq, not_true_eq_false, decide_false]
    · have ha1 : a1 ≠ 0 := fun hz => h (hu1_eq.trans hz)
      rw [@decide_eq_true (stUn.u1 i ≠ 0) inst h]
      dsimp only [nz1]; rw [show z = 0 from rfl]; simp only [ne_eq, ha1, not_false_eq_true, decide_true]
  have hDle : ∀ inst : Decidable (stUn.d0 ≤ stUn.d1), @decide (stUn.d0 ≤ stUn.d1) inst = d0_le_d1 := by
    intro inst
    change @decide (st.d0 ≤ st.d1) inst = @decide (st.d0 ≤ st.d1) _
    by_cases h : st.d0 ≤ st.d1
    · simp only [h, decide_true]
    · simp only [h, decide_false]
  unfold StateRefinesUpTo
  -- Unfold `klTruncStep` once cleanly using the aligned booleans:
  have hUnfold :
      let dstK := klPairAddScale dst0 src0 alpha
      let srcNK := klMaskPair lvNext lnNext
        { V := fun a => linFrobShift srcSh.V a + u_src * src0.V a
          N := fun b => linFrobShift srcSh.N b + u_src * src0.N b }
      let srcK := if any_shift then srcNK else src0
      let uDstK : Fin N → GF2Mod f := fun j =>
        (if shift0 then stUn.u1 else stUn.u0) j + alpha * (if shift0 then stUn.u0 else stUn.u1) j
      let uSrcK : Fin N → GF2Mod f :=
        if any_shift then
          fun j => frob ((if shift0 then stUn.u0 else stUn.u1) j) +
            u_src * ((if shift0 then stUn.u0 else stUn.u1) j)
        else (if shift0 then stUn.u0 else stUn.u1)
      klTruncStep K t i stUn =
        { P0 := if shift0 then srcK else dstK
          P1 := if shift0 then dstK else srcK
          u0 := if shift0 then uSrcK else uDstK
          u1 := if shift0 then uDstK else uSrcK
          d0 := st.d0 + if shift0 then 1 else 0
          d1 := st.d1 + if shift1 then 1 else 0 } := by
    dsimp only [klTruncStep]
    rw [hNz0 _, hNz1 _, hDle _]
    have hU0 : stUn.u0 i = a0 := hu0_eq
    have hU1 : stUn.u1 i = a1 := hu1_eq
    rw [hU0, hU1]
    rfl
  rw [hUnfold]
  have hz_eq : z = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `P0`:
    apply klPair_ext_fun
    · intro a
      by_cases ha : a < lvNext
      · have ha256 := h2a_256 a ha
        have hcond : a < min (i.val + 1 + 1) (t + 1) ∧ 2 * a < 256 := ⟨by dsimp only [lvNext, vLen] at ha; omega, ha256⟩
        rw [unpackState_P0_V, dite_eq_left hcond, hpacked_unfold]
        dsimp only
        cases hsh : shift0
        · simp only [Bool.false_eq_true, ↓reduceIte, klPairAddScale]
          exact hDst1_V a ha
        · simp only [↓reduceIte]
          rw [hSrc1_V a ha]
          by_cases hAny : any_shift = true
          · simp only [klMaskPair, hAny, ha, ↓reduceIte]
          · simp only [hAny, Bool.false_eq_true, ↓reduceIte]
      · have hnot : ¬ (a < min (i.val + 1 + 1) (t + 1) ∧ 2 * a < 256) := fun h => by
          apply ha; dsimp only [lvNext, vLen]; omega
        rw [unpackState_P0_V, dite_eq_right hnot, show gfZero f hirr.1 = (0 : GF2Mod f) from rfl]
        have hnv : ¬ (a < lv) := fun h => ha (Nat.lt_of_lt_of_le h (by dsimp only [lv, lvNext]; omega))
        cases hsh : shift0
        · simp only [Bool.false_eq_true, ↓reduceIte, klPairAddScale]
          have hdst0z : dst0.V a = 0 := by dsimp only [dst0, klMaskPair]; rw [ite_eq_right (fun h => ha h)]
          have hsrc0z : src0.V a = 0 := by dsimp only [src0, klMaskPair]; rw [ite_eq_right (fun h => hnv h)]
          rw [hdst0z, hsrc0z, mul_zero, IsField.add_zero]
        · simp only [↓reduceIte]
          by_cases hAny : any_shift = true
          · simp only [hAny, ↓reduceIte, klMaskPair, ite_eq_right (fun h => ha h)]
          · simp only [hAny, Bool.false_eq_true, ↓reduceIte]; dsimp only [src0, klMaskPair]; rw [ite_eq_right (fun h => hnv h)]
    · intro b
      by_cases hb : b < lnNext
      · have hb256 := h2b_256 b hb
        have hcond : b < min (i.val + 1 + 1) (K + t) ∧ 2 * b + 1 < 256 := ⟨by dsimp only [lnNext, nLen] at hb; omega, hb256⟩
        rw [unpackState_P0_N, dite_eq_left hcond, hpacked_unfold]
        dsimp only
        cases hsh : shift0
        · simp only [Bool.false_eq_true, ↓reduceIte, klPairAddScale]
          exact hDst1_N b hb
        · simp only [↓reduceIte]
          rw [hSrc1_N b hb]
          by_cases hAny : any_shift = true
          · simp only [klMaskPair, hAny, hb, ↓reduceIte]
          · simp only [hAny, Bool.false_eq_true, ↓reduceIte]
      · have hnot : ¬ (b < min (i.val + 1 + 1) (K + t) ∧ 2 * b + 1 < 256) := fun h => by
          apply hb; dsimp only [lnNext, nLen]; omega
        rw [unpackState_P0_N, dite_eq_right hnot, show gfZero f hirr.1 = (0 : GF2Mod f) from rfl]
        have hnn : ¬ (b < ln) := fun h => hb (Nat.lt_of_lt_of_le h (by dsimp only [ln, lnNext]; omega))
        cases hsh : shift0
        · simp only [Bool.false_eq_true, ↓reduceIte, klPairAddScale]
          have hdst0z : dst0.N b = 0 := by dsimp only [dst0, klMaskPair]; rw [ite_eq_right (fun h => hb h)]
          have hsrc0z : src0.N b = 0 := by dsimp only [src0, klMaskPair]; rw [ite_eq_right (fun h => hnn h)]
          rw [hdst0z, hsrc0z, mul_zero, IsField.add_zero]
        · simp only [↓reduceIte]
          by_cases hAny : any_shift = true
          · simp only [hAny, ↓reduceIte, klMaskPair, ite_eq_right (fun h => hb h)]
          · simp only [hAny, Bool.false_eq_true, ↓reduceIte]; dsimp only [src0, klMaskPair]; rw [ite_eq_right (fun h => hnn h)]
  · -- `P1`:
    apply klPair_ext_fun
    · intro a
      by_cases ha : a < lvNext
      · have ha256 := h2a_256 a ha
        have hcond : a < min (i.val + 1 + 1) (t + 1) ∧ 2 * a < 256 := ⟨by dsimp only [lvNext, vLen] at ha; omega, ha256⟩
        rw [unpackState_P1_V, dite_eq_left hcond, hpacked_unfold]
        dsimp only
        cases hsh : shift0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hSrc1_V a ha]
          by_cases hAny : any_shift = true
          · simp only [klMaskPair, hAny, ha, ↓reduceIte]
          · simp only [hAny, Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, klPairAddScale]
          exact hDst1_V a ha
      · have hnot : ¬ (a < min (i.val + 1 + 1) (t + 1) ∧ 2 * a < 256) := fun h => by
          apply ha; dsimp only [lvNext, vLen]; omega
        rw [unpackState_P1_V, dite_eq_right hnot, show gfZero f hirr.1 = (0 : GF2Mod f) from rfl]
        have hnv : ¬ (a < lv) := fun h => ha (Nat.lt_of_lt_of_le h (by dsimp only [lv, lvNext]; omega))
        cases hsh : shift0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hAny : any_shift = true
          · simp only [hAny, ↓reduceIte, klMaskPair, ite_eq_right (fun h => ha h)]
          · simp only [hAny, Bool.false_eq_true, ↓reduceIte]; dsimp only [src0, klMaskPair]; rw [ite_eq_right (fun h => hnv h)]
        · simp only [↓reduceIte, klPairAddScale]
          have hdst0z : dst0.V a = 0 := by dsimp only [dst0, klMaskPair]; rw [ite_eq_right (fun h => ha h)]
          have hsrc0z : src0.V a = 0 := by dsimp only [src0, klMaskPair]; rw [ite_eq_right (fun h => hnv h)]
          rw [hdst0z, hsrc0z, mul_zero, IsField.add_zero]
    · intro b
      by_cases hb : b < lnNext
      · have hb256 := h2b_256 b hb
        have hcond : b < min (i.val + 1 + 1) (K + t) ∧ 2 * b + 1 < 256 := ⟨by dsimp only [lnNext, nLen] at hb; omega, hb256⟩
        rw [unpackState_P1_N, dite_eq_left hcond, hpacked_unfold]
        dsimp only
        cases hsh : shift0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hSrc1_N b hb]
          by_cases hAny : any_shift = true
          · simp only [klMaskPair, hAny, hb, ↓reduceIte]
          · simp only [hAny, Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, klPairAddScale]
          exact hDst1_N b hb
      · have hnot : ¬ (b < min (i.val + 1 + 1) (K + t) ∧ 2 * b + 1 < 256) := fun h => by
          apply hb; dsimp only [lnNext, nLen]; omega
        rw [unpackState_P1_N, dite_eq_right hnot, show gfZero f hirr.1 = (0 : GF2Mod f) from rfl]
        have hnn : ¬ (b < ln) := fun h => hb (Nat.lt_of_lt_of_le h (by dsimp only [ln, lnNext]; omega))
        cases hsh : shift0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hAny : any_shift = true
          · simp only [hAny, ↓reduceIte, klMaskPair, ite_eq_right (fun h => hb h)]
          · simp only [hAny, Bool.false_eq_true, ↓reduceIte]; dsimp only [src0, klMaskPair]; rw [ite_eq_right (fun h => hnn h)]
        · simp only [↓reduceIte, klPairAddScale]
          have hdst0z : dst0.N b = 0 := by dsimp only [dst0, klMaskPair]; rw [ite_eq_right (fun h => hb h)]
          have hsrc0z : src0.N b = 0 := by dsimp only [src0, klMaskPair]; rw [ite_eq_right (fun h => hnn h)]
          rw [hdst0z, hsrc0z, mul_zero, IsField.add_zero]
  · -- `d0`:
    unfold unpackState; rw [hpacked_unfold]
  · -- `d1`:
    unfold unpackState; rw [hpacked_unfold]
  · -- `u0` and `u1` for `j < rUsed`:
    intro j hj
    by_cases hj_ge : i.val + 1 ≤ j.val
    · have huj := huj_256 j hj
      have hcond : i.val + 1 ≤ j.val ∧ j.val < K + 2 * t ∧ (256 - (K + 2 * t)) + j.val < 256 := ⟨hj_ge, hj, huj⟩
      have hD := hDst1_u j hj_ge hj
      have hS := hSrc1_u j hj_ge hj
      have hu_eq : (⟨uOff + j.val, huj⟩ : Fin 256) = ⟨(256 - (K + 2 * t)) + j.val, hcond.2.2⟩ := rfl
      have hD' : getSlotMod f hfLen dst1 ⟨(256 - (K + 2 * t)) + j.val, hcond.2.2⟩ =
          (if shift0 = true then stUn.u1 else stUn.u0) j + alpha * (if shift0 = true then stUn.u0 else stUn.u1) j := by
        rw [← hu_eq]; exact hD
      have hS' : getSlotMod f hfLen src1 ⟨(256 - (K + 2 * t)) + j.val, hcond.2.2⟩ =
          (if any_shift = true then
              fun k => frob ((if shift0 = true then stUn.u0 else stUn.u1) k) +
                u_src * ((if shift0 = true then stUn.u0 else stUn.u1) k)
            else if shift0 = true then stUn.u0 else stUn.u1) j := by
        rw [← hu_eq, hS]
        by_cases hAny : any_shift = true
        · simp only [hAny, ↓reduceIte]
        · rw [ite_eq_right (fun h => False.elim (hAny h)), ite_eq_right (fun h => False.elim (hAny h))]
      rw [unpackState_u0, unpackState_u1, dite_eq_left hcond, dite_eq_left hcond, hpacked_unfold]
      dsimp only
      cases hsh : shift0
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hD' hS' ⊢
        exact ⟨hD', hS'⟩
      · simp only [hsh, ↓reduceIte] at hD' hS' ⊢
        exact ⟨hS', hD'⟩
    · have hnot : ¬ (i.val + 1 ≤ j.val ∧ j.val < K + 2 * t ∧ (256 - (K + 2 * t)) + j.val < 256) := fun h => hj_ge h.1
      rw [unpackState_u0, unpackState_u1, dite_eq_right hnot, dite_eq_right hnot,
        show gfZero f hirr.1 = (0 : GF2Mod f) from rfl]
      by_cases hjeq : j.val = i.val
      · have hji : j = i := Fin.ext hjeq
        subst j
        have hDst1_zero : u_dst + alpha * u_src = 0 := by
          by_cases ha0z : a0 = 0 <;> by_cases ha1z : a1 = 0 <;> by_cases hdle : st.d0 ≤ st.d1 <;>
            simp only [nz0, nz1, d0_le_d1, shift0, elim, u_src, u_dst, alpha,
              hz_eq, ha0z, ha1z, hdle, ne_eq, not_true_eq_false, not_false_eq_true,
              decide_false, decide_true, Bool.false_and, Bool.and_false, Bool.and_true,
              Bool.not_false, Bool.or_false, Bool.true_or, ↓reduceIte,
              Bool.false_eq_true, zero_mul, IsField.add_zero]
          all_goals first | exact char2_elim_zero _ _ ha0z | exact char2_elim_zero _ _ ha1z | rfl
        have hSrc1_zero :
            (if any_shift then frob u_src + u_src * u_src else u_src) = 0 := by
          by_cases ha0z : a0 = 0 <;> by_cases ha1z : a1 = 0 <;> by_cases hdle : st.d0 ≤ st.d1 <;>
            simp only [nz0, nz1, d0_le_d1, shift0, shift1, any_shift, u_src, hz_eq, ha0z, ha1z, hdle,
              ne_eq, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
              Bool.false_and, Bool.and_true, Bool.not_false, Bool.or_false, Bool.or_true,
              Bool.true_or, ↓reduceIte, Bool.false_eq_true]
          all_goals first | exact char2_step_u_src_zero _ | rfl
        have hDstZero' : (if shift0 then stUn.u1 else stUn.u0) i + alpha * (if shift0 then stUn.u0 else stUn.u1) i = 0 := by
          have h1 : (if shift0 = true then stUn.u1 else stUn.u0) i = u_dst := by
            cases hsh : shift0 <;> simp only [hsh, Bool.false_eq_true, ↓reduceIte, u_dst]
            · exact hu0_eq
            · exact hu1_eq
          have h2 : (if shift0 = true then stUn.u0 else stUn.u1) i = u_src := by
            cases hsh : shift0 <;> simp only [hsh, Bool.false_eq_true, ↓reduceIte, u_src]
            · exact hu1_eq
            · exact hu0_eq
          rw [h1, h2]; exact hDst1_zero
        have hSrcZero' :
            (if any_shift = true then
                fun k => frob ((if shift0 = true then stUn.u0 else stUn.u1) k) +
                  u_src * ((if shift0 = true then stUn.u0 else stUn.u1) k)
              else if shift0 = true then stUn.u0 else stUn.u1) i = 0 := by
          by_cases hAny : any_shift = true
          · simp only [hAny, ↓reduceIte]
            have h2 : (if shift0 = true then stUn.u0 else stUn.u1) i = u_src := by
              cases hsh : shift0 <;> simp only [hsh, Bool.false_eq_true, ↓reduceIte, u_src]
              · exact hu1_eq
              · exact hu0_eq
            rw [h2]
            rw [ite_eq_left hAny] at hSrc1_zero
            exact hSrc1_zero
          · simp only [hAny, Bool.false_eq_true, ↓reduceIte]
            have h2 : (if shift0 = true then stUn.u0 else stUn.u1) i = u_src := by
              cases hsh : shift0 <;> simp only [hsh, Bool.false_eq_true, ↓reduceIte, u_src]
              · exact hu1_eq
              · exact hu0_eq
            rw [h2]
            rw [ite_eq_right (fun h => False.elim (hAny h))] at hSrc1_zero
            exact hSrc1_zero
        cases hsh : shift0 <;> by_cases hAny : any_shift = true
        · simp only [hsh, hAny, Bool.false_eq_true, ↓reduceIte] at hDstZero' hSrcZero' ⊢
          exact ⟨hDstZero'.symm, hSrcZero'.symm⟩
        · simp only [hsh, hAny, Bool.false_eq_true, ↓reduceIte] at hDstZero' hSrcZero' ⊢
          exact ⟨hDstZero'.symm, hSrcZero'.symm⟩
        · simp only [hsh, hAny, ↓reduceIte] at hDstZero' hSrcZero' ⊢
          exact ⟨hSrcZero'.symm, hDstZero'.symm⟩
        · simp only [hsh, hAny, Bool.false_eq_true, ↓reduceIte] at hDstZero' hSrcZero' ⊢
          exact ⟨hSrcZero'.symm, hDstZero'.symm⟩
      · have hj_lt : j.val < i.val := by omega
        have hnot_old : ¬ (i.val ≤ j.val ∧ j.val < K + 2 * t ∧ (256 - (K + 2 * t)) + j.val < 256) := by omega
        have hu0z : stUn.u0 j = 0 := by
          change (unpackState (N := N) f hfLen hirr K t i.val st).u0 j = 0
          rw [unpackState_u0, dite_eq_right hnot_old]; rfl
        have hu1z : stUn.u1 j = 0 := by
          change (unpackState (N := N) f hfLen hirr K t i.val st).u1 j = 0
          rw [unpackState_u1, dite_eq_right hnot_old]; rfl
        cases hsh : shift0 <;> by_cases hAny : any_shift = true <;>
          simp only [Bool.false_eq_true, ↓reduceIte, hAny, hu0z, hu1z, frob_zero, mul_zero, IsField.add_zero] <;>
          exact ⟨trivial, trivial⟩

/-! ## 4. Full-Loop `packedRun` & Winning Selection Simulation -/

private theorem StateRefinesUpTo_trans {F : Type} {N : Nat} {rUsed : Nat}
    {a b c : KLTruncState F N}
    (hab : StateRefinesUpTo rUsed a b) (hbc : StateRefinesUpTo rUsed b c) :
    StateRefinesUpTo rUsed a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.1.trans hbc.2.2.1,
    hab.2.2.2.1.trans hbc.2.2.2.1,
    fun j hj => ⟨(hab.2.2.2.2 j hj).1.trans (hbc.2.2.2.2 j hj).1,
      (hab.2.2.2.2 j hj).2.trans (hbc.2.2.2.2 j hj).2⟩⟩

open Classical in
theorem klTruncStep_congr_refinesUpTo {F : Type} [IsCharTwoField F] {N : Nat}
    (K t : Nat) (i : Fin N) (hi : i.val < K + 2 * t)
    {stA stB : KLTruncState F N}
    (hRef : StateRefinesUpTo (K + 2 * t) stA stB) :
    StateRefinesUpTo (K + 2 * t) (klTruncStep K t i stA) (klTruncStep K t i stB) := by
  rcases hRef with ⟨hP0, hP1, hd0, hd1, hu⟩
  have hui := hu i hi
  unfold klTruncStep StateRefinesUpTo
  dsimp only
  rw [hP0, hP1, hd0, hd1, hui.1, hui.2]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  have huj := hu j hj
  by_cases ha0 : stB.u0 i = 0 <;> by_cases ha1 : stB.u1 i = 0 <;> by_cases hd : stB.d0 ≤ stB.d1 <;>
    simp [ha0, ha1, hd, huj.1, huj.2]

theorem packedRun_clean_and_refines (m : Nat) (r f : F2Poly) (hr : r.val.length ≤ m)
    (hfLen : f.val.length = m + 1) (hfDef : f = pAdd (pPowX m) r) (hirr : IsIrreducible f)
    {N : Nat} (g rVec : Fin N → GF2Mod f)
    (K t : Nat) (hK : 1 ≤ K) (hBound : 2 * K + 3 * t < 255) (hrUsed : K + 2 * t ≤ N) :
    ∀ (steps : Nat) (hs : steps ≤ K + 2 * t),
      letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
      let stP := packedRun m r f hfLen hirr g rVec K t hrUsed steps hs
      PackedClean K t steps stP ∧
        StateRefinesUpTo (K + 2 * t)
          (unpackState f hfLen hirr K t steps stP)
          (klTruncRun g rVec K t steps (Nat.le_trans hs hrUsed))
  | 0, _ => packedInit_clean_and_refines m f hfLen hirr g rVec K t hK hBound hrUsed
  | s + 1, hs => by
      letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
      have hs' : s ≤ K + 2 * t := by omega
      have hsN : s < N := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hs) hrUsed
      have hsRU : s < K + 2 * t := Nat.lt_of_succ_le hs
      have ih := packedRun_clean_and_refines m r f hr hfLen hfDef hirr g rVec K t hK hBound hrUsed s hs'
      have hStep := packedStep_clean_and_refines m r f hr hfLen hfDef hirr K t hK hBound
        (⟨s, hsN⟩ : Fin N) hsRU _ ih.1
      have hCongr := klTruncStep_congr_refinesUpTo (F := GF2Mod f) (N := N) K t
        (⟨s, hsN⟩ : Fin N) hsRU ih.2
      exact ⟨hStep.1, StateRefinesUpTo_trans hStep.2 hCongr⟩

/-- Unpack/packed winning generator correspondence after `rUsed = K + 2 * t` steps. -/
theorem packedSelectWin_refines (m : Nat) (r f : F2Poly) (hr : r.val.length ≤ m)
    (hfLen : f.val.length = m + 1) (hfDef : f = pAdd (pPowX m) r) (hirr : IsIrreducible f)
    {N : Nat} (g rVec : Fin N → GF2Mod f)
    (K t : Nat) (hK : 1 ≤ K) (hBound : 2 * K + 3 * t < 255) (hrUsed : K + 2 * t ≤ N) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    let rUsed := K + 2 * t
    let stP := packedRun m r f hfLen hirr g rVec K t hrUsed rUsed (Nat.le_refl _)
    let winP := packedSelectWin stP
    let winT := klTruncSelectWin (klTruncRun g rVec K t rUsed hrUsed);
    winP = bsAndMask winP (lane4VnMask (t + 1) (K + t)) ∧
      unpackPair f hfLen hirr (t + 1) (K + t) winP = winT := by
  letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
  let rUsed := K + 2 * t
  have hRun := packedRun_clean_and_refines m r f hr hfLen hfDef hirr g rVec K t hK hBound hrUsed
    rUsed (Nat.le_refl _)
  rcases hRun with ⟨hClean, hRef⟩
  rcases hRef with ⟨hP0, hP1, hd0, hd1, _⟩
  have hMask_eq : activeMask K t rUsed = lane4VnMask (t + 1) (K + t) := by
    apply lane4_ext_getBit
    intro s
    rw [lane4GetBit_activeMask, lane4GetBit_vnMask]
    have hl1 : min (rUsed + 1) (t + 1) = t + 1 := by dsimp only [rUsed]; omega
    have hl2 : min (rUsed + 1) (K + t) = K + t := by dsimp only [rUsed]; omega
    have hr1 : ¬ (256 - (K + 2 * t) + rUsed ≤ s.val) := by
      have hs : s.val < 256 := s.isLt
      have hru : rUsed ≤ 256 := by dsimp only [rUsed]; omega
      dsimp only [rUsed] at *; omega
    rw [hl1, hl2]
    simp [hr1]
  have hWinClean : packedSelectWin (packedRun m r f hfLen hirr g rVec K t hrUsed rUsed (Nat.le_refl _)) =
      bsAndMask (packedSelectWin (packedRun m r f hfLen hirr g rVec K t hrUsed rUsed (Nat.le_refl _)))
        (lane4VnMask (t + 1) (K + t)) := by
    unfold packedSelectWin
    rw [← hMask_eq]
    by_cases hleP : (packedRun m r f hfLen hirr g rVec K t hrUsed rUsed (Nat.le_refl _)).d0 ≤
        (packedRun m r f hfLen hirr g rVec K t hrUsed rUsed (Nat.le_refl _)).d1
    · simp only [hleP, ↓reduceIte]; exact hClean.1
    · simp only [hleP, ↓reduceIte]; exact hClean.2
  refine ⟨hWinClean, ?_⟩
  unfold packedSelectWin klTruncSelectWin
  have hd0' : (unpackState (N := N) f hfLen hirr K t rUsed
      (packedRun m r f hfLen hirr g rVec K t hrUsed rUsed (Nat.le_refl _))).d0 =
      (packedRun m r f hfLen hirr g rVec K t hrUsed rUsed (Nat.le_refl _)).d0 := rfl
  have hd1' : (unpackState (N := N) f hfLen hirr K t rUsed
      (packedRun m r f hfLen hirr g rVec K t hrUsed rUsed (Nat.le_refl _))).d1 =
      (packedRun m r f hfLen hirr g rVec K t hrUsed rUsed (Nat.le_refl _)).d1 := rfl
  rw [← hd0', ← hd1', hd0, hd1]
  have hl1 : min (K + 2 * t + 1) (t + 1) = t + 1 := by omega
  have hl2 : min (K + 2 * t + 1) (K + t) = K + t := by omega
  dsimp only [rUsed] at hP0 hP1 ⊢
  by_cases hle : (klTruncRun g rVec K t (K + 2 * t) hrUsed).d0 ≤ (klTruncRun g rVec K t (K + 2 * t) hrUsed).d1
  · simp only [hle, ↓reduceIte]
    rw [← hP0]
    unfold unpackState
    rw [hl1, hl2]
  · simp only [hle, ↓reduceIte]
    rw [← hP1]
    unfold unpackState
    rw [hl1, hl2]

/-! ## 5. Bit-Sliced Frobenius Normalization (`gabidulin_bitsliced_ct.rs:702-710`) -/

/-- Under the KL key equation `N = linComp V t M` (`deg M ≤ K - 1`), `V t = 0` forces
    `N (K + t - 1) = 0` — explaining why Rust's `lane4_shl2(src_sq).and(vn_final_mask)` drops
    zero information! -/
theorem linComp_vanishes_top {F : Type} [IsCharTwoField F] (K t : Nat) (hK : 1 ≤ K)
    (V N M : Nat → F) (hM : HasDegLe M (K - 1))
    (hVt : V t = 0) (hKey : ∀ k, N k = linComp V t M k) :
    N (K + t - 1) = 0 := by
  have aux : ∀ a : Nat, a ≤ t → (a = t → V t = 0) →
      linComp V a M (K + t - 1) = 0 := by
    intro a ha hVt_hyp
    induction a with
    | zero =>
        change V 0 * M (K + t - 1) = 0
        by_cases ht0 : t = 0
        · subst ht0; rw [hVt_hyp rfl, zero_mul]
        · have hge : K - 1 < K + t - 1 := by omega
          rw [hM (K + t - 1) hge, mul_zero]
    | succ a' ih =>
        have hlt : a' < t := by omega
        have hprev : linComp V a' M (K + t - 1) = 0 := ih (by omega) (fun h => by omega)
        change linComp V a' M (K + t - 1) +
          V (a' + 1) * (if a' + 1 ≤ K + t - 1 then frobPow (a' + 1) (M (K + t - 1 - (a' + 1))) else 0) = 0
        rw [hprev, IsField.zero_add]
        by_cases heq : a' + 1 = t
        · rw [heq, hVt_hyp heq, zero_mul]
        · have hlt2 : a' + 1 < t := by omega
          by_cases hle : a' + 1 ≤ K + t - 1
          · simp only [hle, ↓reduceIte]
            have hmge : K - 1 < K + t - 1 - (a' + 1) := by omega
            rw [hM _ hmge, frobPow_zero, mul_zero]
          · simp only [hle, ↓reduceIte, mul_zero]
  rw [hKey (K + t - 1)]
  exact aux t (Nat.le_refl t) (fun _ => hVt)

/-- Computable bit-sliced single-pass Frobenius left-shift normalization (`gabidulin_bitsliced_ct.rs:702-710`). -/
def packedFrobNormStep (m : Nat) (r f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (K t : Nat) (win : BitSliceVec m) : BitSliceVec m :=
  if ht : 2 * t < 256 then
    let vnFinalMask := lane4VnMask (t + 1) (K + t)
    let vt := getSlotMod f hfLen win ⟨2 * t, ht⟩
    let z := gfZero f hirr.1
    if decide (vt = z) then
      bsAndMask (bsShl2 (bsSq m r win)) vnFinalMask
    else win
  else win

def packedFrobNormStep151Fast (K t : Nat) (win : BitSliceVec 151) : BitSliceVec 151 :=
  if ht : 2 * t < 256 then
    let vnFinalMask := lane4VnMask (t + 1) (K + t)
    let vt := getSlotMod polyF151 polyF151_len win ⟨2 * t, ht⟩
    let z := gfZero polyF151 polyF151_irreducible.1
    if decide (vt = z) then
      bsAndMask (bsShl2 (bsSq151Fast win)) vnFinalMask
    else win
  else win

theorem packedFrobNormStep151Fast_eq (K t : Nat) (win : BitSliceVec 151) :
    packedFrobNormStep151Fast K t win =
      packedFrobNormStep 151 r0x9 polyF151 polyF151_len polyF151_irreducible K t win := by
  unfold packedFrobNormStep151Fast packedFrobNormStep
  by_cases ht : 2 * t < 256
  · simp only [ht, ↓reduceDIte, bsSq151Fast_eq_bsSq]
  · simp only [ht, ↓reduceDIte]

def packedFrobNormalize (m : Nat) (r f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (K t : Nat) : Nat → BitSliceVec m → BitSliceVec m
  | 0, win => win
  | s + 1, win => packedFrobNormalize m r f hfLen hirr K t s
      (packedFrobNormStep m r f hfLen hirr K t win)

def packedFrobNormalize151Fast (K t : Nat) : Nat → BitSliceVec 151 → BitSliceVec 151
  | 0, win => win
  | s + 1, win => packedFrobNormalize151Fast K t s (packedFrobNormStep151Fast K t win)

theorem packedFrobNormalize151Fast_eq (K t : Nat) :
    ∀ (steps : Nat) (win : BitSliceVec 151),
      packedFrobNormalize151Fast K t steps win =
        packedFrobNormalize 151 r0x9 polyF151 polyF151_len polyF151_irreducible K t steps win
  | 0, _ => rfl
  | s + 1, win => by
      unfold packedFrobNormalize151Fast packedFrobNormalize
      rw [packedFrobNormStep151Fast_eq, packedFrobNormalize151Fast_eq K t s]

theorem packedFrobNormalize_refines (m : Nat) (r f : F2Poly) (hr : r.val.length ≤ m)
    (hfLen : f.val.length = m + 1) (hfDef : f = pAdd (pPowX m) r) (hirr : IsIrreducible f)
    {K t : Nat} (hK : 1 ≤ K) (hBound : 2 * K + 3 * t < 255) (M : Nat → GF2Mod f)
    (hM : letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
          HasDegLe M (K - 1)) :
    ∀ (steps : Nat) (win : BitSliceVec m),
      letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
      let P := unpackPair f hfLen hirr (t + 1) (K + t) win
      win = bsAndMask win (lane4VnMask (t + 1) (K + t)) →
      HasDegLe P.V t →
      HasDegLe P.N (K + t - 1) →
      (∀ k, P.N k = linComp P.V t M k) →
      let win' := packedFrobNormalize m r f hfLen hirr K t steps win
      win' = bsAndMask win' (lane4VnMask (t + 1) (K + t)) ∧
        unpackPair f hfLen hirr (t + 1) (K + t) win' = frobNormalize t steps P
  | 0, win, hClean, _, _, _ => ⟨hClean, rfl⟩
  | s + 1, win, hClean, hVt, hNt, hKey => by
      letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
      let vnFinalMask := lane4VnMask (t + 1) (K + t)
      have ht256 : 2 * t < 256 := by omega
      have hkt256 : 2 * (K + t - 1) + 1 < 256 := by omega
      let P := unpackPair f hfLen hirr (t + 1) (K + t) win
      have hVt_slot : P.V t = getSlotMod f hfLen win ⟨2 * t, ht256⟩ := by
        dsimp only [P, unpackPair]
        have hc : t < t + 1 ∧ 2 * t < 256 := ⟨Nat.lt_succ_self t, ht256⟩
        simp [hc]
      by_cases htop : P.V t = 0
      · have hStep_eq : packedFrobNormStep m r f hfLen hirr K t win =
            bsAndMask (bsShl2 (bsSq m r win)) vnFinalMask := by
          unfold packedFrobNormStep
          have hz : getSlotMod f hfLen win ⟨2 * t, ht256⟩ = gfZero f hirr.1 := by
            rw [← hVt_slot]; exact htop
          simp [ht256, hz, vnFinalMask]
        let win1 := packedFrobNormStep m r f hfLen hirr K t win
        have hClean1 : win1 = bsAndMask win1 vnFinalMask := by
          change packedFrobNormStep m r f hfLen hirr K t win =
            bsAndMask (packedFrobNormStep m r f hfLen hirr K t win) vnFinalMask
          rw [hStep_eq]
          apply (bsAndMask_eq_self_iff _ vnFinalMask).2
          intro slot hm
          rw [getSlot_bsAndMask, hm]; rfl
        have hP1 : unpackPair f hfLen hirr (t + 1) (K + t) win1 = frobNormStep t P := by
          have htop' : P.V t = 0 := htop
          have hFrobStep : frobNormStep t P = { V := linFrobShift P.V, N := linFrobShift P.N } := by
            unfold frobNormStep; simp [htop']
          rw [hFrobStep]
          apply klPair_ext_fun
          · intro a
            by_cases ha : a < t + 1
            · have ha256 : 2 * a < 256 := by omega
              have hc : a < t + 1 ∧ 2 * a < 256 := ⟨ha, ha256⟩
              dsimp only [unpackPair]
              rw [dite_eq_left hc]
              dsimp only [win1]
              rw [hStep_eq, getSlotMod_bsAndMask f hfLen hirr]
              have hmT : lane4GetBit vnFinalMask ⟨2 * a, ha256⟩ = true := by
                rw [lane4GetBit_vnMask]
                have hmod : (2 * a) % 2 = 0 := Nat.mul_mod_right 2 a
                have hdiv : (2 * a) / 2 = a := by omega
                simp [hmod, hdiv, ha]
              rw [hmT]
              simp only [↓reduceIte]
              rw [getSlotMod_bsShl2 f hfLen hirr]
              cases a with
              | zero =>
                  have h2 : (⟨2 * 0, ha256⟩ : Fin 256).val < 2 := by dsimp only; omega
                  simp [h2]; rfl
              | succ a' =>
                  have h2 : ¬ ((⟨2 * (a' + 1), ha256⟩ : Fin 256).val < 2) := by dsimp only; omega
                  simp only [h2, ↓reduceDIte]
                  have ha'256 : 2 * a' < 256 := by omega
                  have hfin : (⟨(⟨2 * (a' + 1), ha256⟩ : Fin 256).val - 2, by omega⟩ : Fin 256) = ⟨2 * a', ha'256⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hfin, getSlotMod_bsSq m r hr f hfLen hfDef hirr win ⟨2 * a', ha'256⟩]
                  have hc' : a' < t + 1 ∧ 2 * a' < 256 := ⟨by omega, ha'256⟩
                  change frob (getSlotMod f hfLen win ⟨2 * a', ha'256⟩) = frob (P.V a')
                  congr 1
                  dsimp only [P, unpackPair]
                  rw [dite_eq_left hc']
            · have hcNot : ¬ (a < t + 1 ∧ 2 * a < 256) := fun h => ha h.1
              change (if h : a < t + 1 ∧ 2 * a < 256 then getSlotMod f hfLen win1 ⟨2 * a, h.2⟩ else gfZero f hirr.1) =
                linFrobShift P.V a
              rw [dite_eq_right hcNot]
              cases a with
              | zero => omega
              | succ a' =>
                  change (0 : GF2Mod f) = frob (P.V a')
                  by_cases ha't : a' = t
                  · subst ha't; rw [htop, frob_zero]
                  · rw [hVt a' (by omega), frob_zero]
          · intro b
            by_cases hb : b < K + t
            · have hb256 : 2 * b + 1 < 256 := by omega
              have hc : b < K + t ∧ 2 * b + 1 < 256 := ⟨hb, hb256⟩
              dsimp only [unpackPair]
              rw [dite_eq_left hc]
              dsimp only [win1]
              rw [hStep_eq, getSlotMod_bsAndMask f hfLen hirr]
              have hmT : lane4GetBit vnFinalMask ⟨2 * b + 1, hb256⟩ = true := by
                rw [lane4GetBit_vnMask]
                have hmod : (2 * b + 1) % 2 = 1 := by omega
                have hdiv : (2 * b + 1) / 2 = b := by omega
                simp [hmod, hdiv, hb]
              rw [hmT]
              simp only [↓reduceIte]
              rw [getSlotMod_bsShl2 f hfLen hirr]
              cases b with
              | zero =>
                  have h2 : (⟨2 * 0 + 1, hb256⟩ : Fin 256).val < 2 := by dsimp only; omega
                  simp [h2]; rfl
              | succ b' =>
                  have h2 : ¬ ((⟨2 * (b' + 1) + 1, hb256⟩ : Fin 256).val < 2) := by dsimp only; omega
                  simp only [h2, ↓reduceDIte]
                  have hb'256 : 2 * b' + 1 < 256 := by omega
                  have hfin : (⟨(⟨2 * (b' + 1) + 1, hb256⟩ : Fin 256).val - 2, by omega⟩ : Fin 256) = ⟨2 * b' + 1, hb'256⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hfin, getSlotMod_bsSq m r hr f hfLen hfDef hirr win ⟨2 * b' + 1, hb'256⟩]
                  have hc' : b' < K + t ∧ 2 * b' + 1 < 256 := ⟨by omega, hb'256⟩
                  change frob (getSlotMod f hfLen win ⟨2 * b' + 1, hb'256⟩) = frob (P.N b')
                  congr 1
                  dsimp only [P, unpackPair]
                  rw [dite_eq_left hc']
            · have hcNot : ¬ (b < K + t ∧ 2 * b + 1 < 256) := fun h => hb h.1
              change (if h : b < K + t ∧ 2 * b + 1 < 256 then getSlotMod f hfLen win1 ⟨2 * b + 1, h.2⟩ else gfZero f hirr.1) =
                linFrobShift P.N b
              rw [dite_eq_right hcNot]
              cases b with
              | zero => omega
              | succ b' =>
                  change (0 : GF2Mod f) = frob (P.N b')
                  by_cases hb't : b' = K + t - 1
                  · subst hb't
                    rw [linComp_vanishes_top K t hK P.V P.N M hM htop hKey, frob_zero]
                  · rw [hNt b' (by omega), frob_zero]
        have hVt1 : HasDegLe (frobNormStep t P).V t := by
          have hFrobStep : frobNormStep t P = { V := linFrobShift P.V, N := linFrobShift P.N } := by
            unfold frobNormStep; simp [htop]
          rw [hFrobStep]
          intro k hk
          cases k with
          | zero => omega
          | succ k' =>
              change frob (P.V k') = 0
              by_cases hkt : k' = t
              · subst hkt; rw [htop, frob_zero]
              · rw [hVt k' (by omega), frob_zero]
        have hNt1 : HasDegLe (frobNormStep t P).N (K + t - 1) := by
          have hFrobStep : frobNormStep t P = { V := linFrobShift P.V, N := linFrobShift P.N } := by
            unfold frobNormStep; simp [htop]
          rw [hFrobStep]
          intro k hk
          cases k with
          | zero => omega
          | succ k' =>
              change frob (P.N k') = 0
              by_cases hkt : k' = K + t - 1
              · subst hkt; rw [linComp_vanishes_top K t hK P.V P.N M hM htop hKey, frob_zero]
              · rw [hNt k' (by omega), frob_zero]
        have hKey1 : ∀ k, (frobNormStep t P).N k = linComp (frobNormStep t P).V t M k := by
          have hFrobStep : frobNormStep t P = { V := linFrobShift P.V, N := linFrobShift P.N } := by
            unfold frobNormStep; simp [htop]
          rw [hFrobStep]
          intro k
          have hPN : P.N = linComp P.V t M := funext hKey
          change linFrobShift P.N k = linComp (linFrobShift P.V) t M k
          rw [hPN, linFrobShift_linComp P.V t M k]
          change linComp (linFrobShift P.V) t M k +
            linFrobShift P.V (t + 1) * (if t + 1 ≤ k then frobPow (t + 1) (M (k - (t + 1))) else 0) =
            linComp (linFrobShift P.V) t M k
          have h0 : linFrobShift P.V (t + 1) = 0 := by
            change frob (P.V t) = 0; rw [htop, frob_zero]
          rw [h0, zero_mul, IsField.add_zero]
        have ih := packedFrobNormalize_refines m r f hr hfLen hfDef hirr hK hBound M hM s win1
          hClean1 (by rw [hP1]; exact hVt1) (by rw [hP1]; exact hNt1) (by rw [hP1]; exact hKey1)
        unfold packedFrobNormalize frobNormalize
        rw [hP1] at ih
        exact ih
      · have hStep_eq : packedFrobNormStep m r f hfLen hirr K t win = win := by
          unfold packedFrobNormStep
          have hnz : getSlotMod f hfLen win ⟨2 * t, ht256⟩ ≠ gfZero f hirr.1 := by
            rw [← hVt_slot]; exact htop
          simp [ht256, hnz]
        have hP1 : frobNormStep t P = P := by
          unfold frobNormStep; simp [htop]
        unfold packedFrobNormalize frobNormalize
        rw [hStep_eq, hP1]
        exact packedFrobNormalize_refines m r f hr hfLen hfDef hirr hK hBound M hM s win hClean hVt hNt hKey

/-! ## 6. Minimal-Unpacking Ore Back-Substitution & Full Packed Decoder (`gabidulin_bitsliced_ct.rs:713-744`) -/

/-- Division-free modular subtraction loop `while t_mod_m >= m { t_mod_m -= m }` (`gabidulin_bitsliced_ct.rs:725-729`). -/
def subModLoop (m t : Nat) (hm : 1 ≤ m) : Nat :=
  if _h : t < m then t else subModLoop m (t - m) hm
termination_by t

theorem subModLoop_eq_mod (m t : Nat) (hm : 1 ≤ m) :
    subModLoop m t hm = t % m := by
  unfold subModLoop
  by_cases h : t < m
  · simp only [h, ↓reduceDIte]
    exact (Nat.mod_eq_of_lt h).symm
  · simp only [h, ↓reduceDIte]
    have hge : m ≤ t := by omega
    exact (subModLoop_eq_mod m (t - m) hm).trans (Nat.mod_eq_sub_mod hge).symm
termination_by t

/-- Minimal-unpacking error locator reader `v_poly[a]` for `t - (K - 1) ≤ a ≤ t` (`gabidulin_bitsliced_ct.rs:713-717`). -/
def unpackVMin (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (K t : Nat) (win : BitSliceVec m) (a : Nat) : GF2Mod f :=
  if h : t - (K - 1) ≤ a ∧ a ≤ t ∧ 2 * a < 256 then
    getSlotMod f hfLen win ⟨2 * a, h.2.2⟩
  else
    { poly := pZero, lt := by have h0 : pZero.val.length = 0 := rfl; rw [h0, hfLen]; exact Nat.zero_lt_succ m }

/-- Minimal-unpacking message-product reader `n_poly[b]` for `t ≤ b < K + t` (`gabidulin_bitsliced_ct.rs:718-721`). -/
def unpackNMin (f : F2Poly) {m : Nat} (hfLen : f.val.length = m + 1)
    (K t : Nat) (win : BitSliceVec m) (b : Nat) : GF2Mod f :=
  if h : t ≤ b ∧ b < K + t ∧ 2 * b + 1 < 256 then
    getSlotMod f hfLen win ⟨2 * b + 1, h.2.2⟩
  else
    { poly := pZero, lt := by have h0 : pZero.val.length = 0 := rfl; rw [h0, hfLen]; exact Nat.zero_lt_succ m }

/-- Reverse Ore back-substitution inner sum over `i ∈ [j + 1 .. min (K - 1) (t + j)]` (`gabidulin_bitsliced_ct.rs:733-740`). -/
def oreBacksubSumFrom {F : Type} [IsCharTwoField F]
    (V mu : Nat → F) (K t j : Nat) : Nat → F
  | 0 => 0
  | i + 1 =>
      let prev := oreBacksubSumFrom V mu K t j i
      if j < i + 1 ∧ i + 1 ≤ min (K - 1) (t + j) then
        let a := t + j - (i + 1)
        prev + V a * frobPow a (mu (i + 1))
      else prev

private theorem oreBacksubSumFrom_tail {F : Type} [IsCharTwoField F]
    (V mu : Nat → F) (K t j : Nat) :
    ∀ u : Nat, min (K - 1) (t + j) ≤ u →
      oreBacksubSumFrom V mu K t j u = oreBacksubSumFrom V mu K t j (min (K - 1) (t + j))
  | 0, hu => by
      have heq : min (K - 1) (t + j) = 0 := by omega
      rw [heq]
  | u' + 1, hu => by
      by_cases heq : u' + 1 = min (K - 1) (t + j)
      · rw [heq]
      · have hgt : ¬ (j < u' + 1 ∧ u' + 1 ≤ min (K - 1) (t + j)) := by omega
        have hstep : oreBacksubSumFrom V mu K t j (u' + 1) = oreBacksubSumFrom V mu K t j u' := by
          change (if j < u' + 1 ∧ u' + 1 ≤ min (K - 1) (t + j) then _ else
            oreBacksubSumFrom V mu K t j u') = oreBacksubSumFrom V mu K t j u'
          rw [ite_eq_right (fun h => False.elim (hgt h))]
        rw [hstep]
        exact oreBacksubSumFrom_tail V mu K t j u' (by omega)

private theorem oreBacksubSumFrom_congr_V {F : Type} [IsCharTwoField F]
    (V1 V2 mu : Nat → F) (K t j : Nat)
    (hV : ∀ a, t - (K - 1) ≤ a → a < t → V1 a = V2 a) :
    ∀ u : Nat, oreBacksubSumFrom V1 mu K t j u = oreBacksubSumFrom V2 mu K t j u
  | 0 => rfl
  | u' + 1 => by
      unfold oreBacksubSumFrom
      rw [oreBacksubSumFrom_congr_V V1 V2 mu K t j hV u']
      split
      · rename_i hc
        dsimp only
        have ha1 : t - (K - 1) ≤ t + j - (u' + 1) := by omega
        have ha2 : t + j - (u' + 1) < t := by omega
        rw [hV _ ha1 ha2]
      · rfl

private theorem oreBacksubSumFrom_eq_oreBacksubSum {F : Type} [IsCharTwoField F]
    (V mu : Nat → F) (K t j : Nat) (hmu : ∀ idx, K ≤ idx → mu idx = 0) :
    oreBacksubSumFrom V mu K t j (min (K - 1) (t + j)) = oreBacksubSum V mu t j t := by
  have hInv : ∀ a : Nat, a ≤ t →
      oreBacksubSum V mu t j a + oreBacksubSumFrom V mu K t j (t + j - a) =
        oreBacksubSumFrom V mu K t j (t + j) := by
    intro a ha
    induction a with
    | zero =>
        change 0 + oreBacksubSumFrom V mu K t j (t + j) = oreBacksubSumFrom V mu K t j (t + j)
        exact IsField.zero_add _
    | succ a' ih =>
        have ih' := ih (by omega)
        have hstep : t + j - a' = (t + j - (a' + 1)) + 1 := by omega
        have hgt : j < (t + j - (a' + 1)) + 1 := by omega
        have hsub : t + j - ((t + j - (a' + 1)) + 1) = a' := by omega
        have hrem : oreBacksubSumFrom V mu K t j (t + j - a') =
            oreBacksubSumFrom V mu K t j (t + j - (a' + 1)) + V a' * frobPow a' (mu (t + j - a')) := by
          have h1 : oreBacksubSumFrom V mu K t j (t + j - a') =
              if j < (t + j - (a' + 1)) + 1 ∧ (t + j - (a' + 1)) + 1 ≤ min (K - 1) (t + j) then
                oreBacksubSumFrom V mu K t j (t + j - (a' + 1)) +
                  V (t + j - ((t + j - (a' + 1)) + 1)) * frobPow (t + j - ((t + j - (a' + 1)) + 1))
                    (mu ((t + j - (a' + 1)) + 1))
              else oreBacksubSumFrom V mu K t j (t + j - (a' + 1)) := by
            rw [hstep]; rfl
          rw [h1]
          by_cases hle : (t + j - (a' + 1)) + 1 ≤ min (K - 1) (t + j)
          · have hc : j < (t + j - (a' + 1)) + 1 ∧ (t + j - (a' + 1)) + 1 ≤ min (K - 1) (t + j) := ⟨hgt, hle⟩
            rw [ite_eq_left hc, hsub, ← hstep]
          · have hc : ¬ (j < (t + j - (a' + 1)) + 1 ∧ (t + j - (a' + 1)) + 1 ≤ min (K - 1) (t + j)) := by omega
            rw [ite_eq_right (fun h => False.elim (hc h))]
            have hKidx : K ≤ t + j - a' := by omega
            rw [hmu _ hKidx, frobPow_zero, mul_zero, IsField.add_zero]
        change (oreBacksubSum V mu t j a' + V a' * frobPow a' (mu (t + j - a'))) +
            oreBacksubSumFrom V mu K t j (t + j - (a' + 1)) = oreBacksubSumFrom V mu K t j (t + j)
        rw [← ih', hrem]
        generalize oreBacksubSum V mu t j a' = A
        generalize oreBacksubSumFrom V mu K t j (t + j - (a' + 1)) = B
        generalize V a' * frobPow a' (mu (t + j - a')) = C
        rw [IsField.add_assoc A C B, IsField.add_comm C B, ← IsField.add_assoc A B C]
  have hBase := hInv t (Nat.le_refl t)
  have hj_zero : ∀ u : Nat, u ≤ j → oreBacksubSumFrom V mu K t j u = 0 := by
    intro u hu
    induction u with
    | zero => rfl
    | succ u' ihu =>
        have hnot : ¬ (j < u' + 1 ∧ u' + 1 ≤ min (K - 1) (t + j)) := by omega
        unfold oreBacksubSumFrom
        simp [hnot, ihu (by omega)]
  have htt : t + j - t = j := by omega
  rw [htt, hj_zero j (Nat.le_refl j), IsField.add_zero] at hBase
  rw [← oreBacksubSumFrom_tail V mu K t j (t + j) (Nat.min_le_right _ _), ← hBase]

def oreQDivStepPacked (m : Nat) (f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (hm : 1 ≤ m) (K t : Nat) (win : BitSliceVec m)
    (mu : Nat → GF2Mod f) (j : Nat) : Nat → GF2Mod f :=
  letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
  let tModM := subModLoop m t hm
  let invShift := if tModM = 0 then 0 else m - tModM
  let vt := unpackVMin f hfLen K t win t
  let rhs := unpackNMin f hfLen K t win (t + j) +
    oreBacksubSumFrom (unpackVMin f hfLen K t win) mu K t j (min (K - 1) (t + j))
  let mj := frobPow invShift (gfMul hirr.1 (gfInv hirr.1 vt) rhs)
  fun idx => if idx = j then mj else mu idx

def oreQDivLoopPacked (m : Nat) (f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (hm : 1 ≤ m) (K t : Nat) (win : BitSliceVec m) :
    Nat → (Nat → GF2Mod f) → (Nat → GF2Mod f)
  | 0, mu => mu
  | rem + 1, mu => oreQDivLoopPacked m f hfLen hirr hm K t win rem
      (oreQDivStepPacked m f hfLen hirr hm K t win mu rem)

def oreQDivBacksubPacked (m : Nat) (f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (hm : 1 ≤ m) (K t : Nat) (win : BitSliceVec m) :
    Nat → GF2Mod f :=
  let z := gfZero f hirr.1
  oreQDivLoopPacked m f hfLen hirr hm K t win K (fun _ => z)

theorem oreQDivBacksubPacked_eq (m : Nat) (f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (hm : 1 ≤ m) (K t : Nat) (hBound : 2 * K + 3 * t < 255)
    (win : BitSliceVec m) :
    ∀ idx : Nat,
      oreQDivBacksubPacked m f hfLen hirr hm K t win idx =
        letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
        let P := unpackPair f hfLen hirr (t + 1) (K + t) win
        oreQDivBacksub m K t P.V P.N idx := by
  intro idx
  letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
  dsimp only
  let P := unpackPair f hfLen hirr (t + 1) (K + t) win
  have ht256 : 2 * t < 256 := by omega
  have hkt256 : ∀ b, b < K + t → 2 * b + 1 < 256 := fun b hb => by omega
  have hVt_eq : unpackVMin f hfLen K t win t = P.V t := by
    unfold unpackVMin
    have h1 : t - (K - 1) ≤ t ∧ t ≤ t ∧ 2 * t < 256 := ⟨Nat.sub_le _ _, Nat.le_refl _, ht256⟩
    have h2 : t < t + 1 ∧ 2 * t < 256 := ⟨Nat.lt_succ_self _, ht256⟩
    dsimp only [P, unpackPair]
    rw [dite_eq_left h1, dite_eq_left h2]
  have hV_congr : ∀ a, t - (K - 1) ≤ a → a < t → unpackVMin f hfLen K t win a = P.V a := by
    intro a ha1 ha2
    have ha256 : 2 * a < 256 := by omega
    have h1 : t - (K - 1) ≤ a ∧ a ≤ t ∧ 2 * a < 256 := ⟨ha1, by omega, ha256⟩
    have h2 : a < t + 1 ∧ 2 * a < 256 := ⟨by omega, ha256⟩
    dsimp only [unpackVMin, P, unpackPair]
    rw [dite_eq_left h1, dite_eq_left h2]
  have hInvShift : (if subModLoop m t hm = 0 then 0 else m - subModLoop m t hm) = (m - t % m) % m := by
    rw [subModLoop_eq_mod m t hm]
    have hlt := Nat.mod_lt t hm
    by_cases hz : t % m = 0
    · simp [hz, Nat.mod_self]
    · simp only [hz, ↓reduceIte]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  have hLoop : ∀ (rem : Nat) (hrem : rem ≤ K) (mu : Nat → GF2Mod f)
      (hmu : ∀ idx, K ≤ idx → mu idx = 0),
      oreQDivLoopPacked m f hfLen hirr hm K t win rem mu =
        oreQDivLoop m t P.V P.N rem mu := by
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ r' ih =>
        intro hrem mu hmu
        unfold oreQDivLoopPacked oreQDivLoop
        have hStep : oreQDivStepPacked m f hfLen hirr hm K t win mu r' =
            oreQDivStep m t P.V P.N mu r' := by
          unfold oreQDivStepPacked oreQDivStep
          dsimp only
          have hN_eq : unpackNMin f hfLen K t win (t + r') = P.N (t + r') := by
            have hb : t + r' < K + t := by omega
            have hb256 : 2 * (t + r') + 1 < 256 := hkt256 _ hb
            have h1 : t ≤ t + r' ∧ t + r' < K + t ∧ 2 * (t + r') + 1 < 256 := ⟨Nat.le_add_right _ _, hb, hb256⟩
            have h2 : t + r' < K + t ∧ 2 * (t + r') + 1 < 256 := ⟨hb, hb256⟩
            dsimp only [unpackNMin, P, unpackPair]
            rw [dite_eq_left h1, dite_eq_left h2]
          have hSum_eq : oreBacksubSumFrom (unpackVMin f hfLen K t win) mu K t r' (min (K - 1) (t + r')) =
              oreBacksubSum P.V mu t r' t := by
            rw [oreBacksubSumFrom_congr_V _ P.V mu K t r' hV_congr,
              oreBacksubSumFrom_eq_oreBacksubSum P.V mu K t r' hmu]
          rw [hInvShift, hVt_eq, hN_eq, hSum_eq]
          rfl
        rw [hStep]
        apply ih (by omega)
        intro k hk
        unfold oreQDivStep
        have hne : k ≠ r' := by omega
        simp only [hne, ↓reduceIte]
        exact hmu k hk
  unfold oreQDivBacksubPacked oreQDivBacksub
  have hz0 : gfZero f hirr.1 = (0 : GF2Mod f) := rfl
  rw [hz0, hLoop K (Nat.le_refl K) (fun _ => (0 : GF2Mod f)) (fun _ _ => rfl)]

/-- End-to-end computable packed 4-word bit-sliced Gabidulin decoder (`gabidulin_bitsliced_ct.rs:595-745`). -/
def packedDecode (m : Nat) (r f : F2Poly) (hfLen : f.val.length = m + 1)
    (hirr : IsIrreducible f) (hm : 1 ≤ m) {N : Nat} (K : Nat) (g rVec : Fin N → GF2Mod f) :
    Nat → GF2Mod f :=
  let t := (N - K) / 2
  let rUsed := K + 2 * t
  if h : rUsed ≤ N then
    let st := packedRun m r f hfLen hirr g rVec K t h rUsed (Nat.le_refl _)
    let win := bsAndMask (packedSelectWin st) (lane4VnMask (t + 1) (K + t))
    let norm := packedFrobNormalize m r f hfLen hirr K t t win
    oreQDivBacksubPacked m f hfLen hirr hm K t norm
  else
    fun _ => gfZero f hirr.1

/-- Fast-path `(m = 151, RED = 0x9)` packed decoder matching `bsSq151Fast` in `gabidulin_bitsliced_ct.rs`. -/
def packedDecode151Fast {N : Nat} (K : Nat) (g rVec : Fin N → GF2_151) :
    Nat → GF2_151 :=
  let t := (N - K) / 2
  let rUsed := K + 2 * t
  if h : rUsed ≤ N then
    let st := packedRun151Fast g rVec K t h rUsed (Nat.le_refl _)
    let win := bsAndMask (packedSelectWin st) (lane4VnMask (t + 1) (K + t))
    let norm := packedFrobNormalize151Fast K t t win
    oreQDivBacksubPacked 151 polyF151 polyF151_len polyF151_irreducible (by decide) K t norm
  else
    fun _ => gfZero polyF151 polyF151_irreducible.1

theorem packedDecode151Fast_eq_packedDecode {N : Nat} (K : Nat) (g rVec : Fin N → GF2_151) :
    packedDecode151Fast K g rVec =
      packedDecode 151 r0x9 polyF151 polyF151_len polyF151_irreducible (by decide) K g rVec := by
  unfold packedDecode151Fast packedDecode
  dsimp only
  split
  · simp only [packedRun151Fast_eq_packedRun, packedFrobNormalize151Fast_eq]
  · rfl

/-- **Main Bridge-4 Packed Refinement Theorem:**
    For ANY irreducible field polynomial `f = X^m + r` (`m ≥ 1`), ANY Gabidulin dimension `K ≥ 1`,
    ANY linearly independent generator vector `g : Fin N → GF2Mod f`, ANY message `M` of degree `≤ K - 1`,
    ANY rank-`≤ t` error `e`, whenever `2 * K + 3 * t < 255` (slot capacity bound):
    the packed 4-word bit-sliced decoder `packedDecode` produces the **EXACT SAME** output
    coefficient-by-coefficient as `klTruncDecode` (and hence `klDecode`)! -/
theorem packedDecode_eq_klTruncDecode (m : Nat) (r f : F2Poly) (hr : r.val.length ≤ m)
    (hfLen : f.val.length = m + 1) (hfDef : f = pAdd (pPowX m) r) (hirr : IsIrreducible f)
    (hm : 1 ≤ m) {N : Nat} (K : Nat) (hK : 1 ≤ K) (hKN : K ≤ N)
    (hBound : 2 * K + 3 * ((N - K) / 2) < 255)
    (g : Fin N → GF2Mod f)
    (hg : letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr; F2LinIndep g)
    (M : Nat → GF2Mod f)
    (hM : letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr; HasDegLe M (K - 1))
    (e : Fin N → GF2Mod f)
    (he : letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr; HasRankAtMost ((N - K) / 2) e) :
    letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
    let rVec : Fin N → GF2Mod f := fun i => gabidulinEncode g K M i + e i
    ∀ idx : Nat,
      packedDecode m r f hfLen hirr hm K g rVec idx = klTruncDecode m K g rVec idx := by
  letI : IsCharTwoField (GF2Mod f) := instIsCharTwoFieldGF2Mod f hirr
  let t := (N - K) / 2
  let rUsed := K + 2 * t
  let rVec : Fin N → GF2Mod f := fun i => gabidulinEncode g K M i + e i
  have hrle : rUsed ≤ N := by omega
  have hWinRef := packedSelectWin_refines m r f hr hfLen hfDef hirr g rVec K t hK hBound hrle
  rcases hWinRef with ⟨hWinClean, hWinUnpack⟩
  have hTrWin := klTruncRun_win_eq_klRun_win (N := N) (K := K) hK hKN g rVec
  have hKey := kl_win_key_equation_and_nonzero (N := N) (K := K) hK hKN g hg M hM e he
  rcases hKey with ⟨hVt, hNt, hKeyEq, _⟩
  let stP := packedRun m r f hfLen hirr g rVec K t hrle rUsed (Nat.le_refl _)
  let winRaw := packedSelectWin stP
  let winMasked := bsAndMask winRaw (lane4VnMask (t + 1) (K + t))
  have hWinMask_eq : winMasked = winRaw := hWinClean.symm
  have hUnpackMasked : unpackPair f hfLen hirr (t + 1) (K + t) winMasked =
      klTruncSelectWin (klTruncRun g rVec K t rUsed hrle) := by
    rw [hWinMask_eq]; exact hWinUnpack
  rw [hTrWin.1] at hUnpackMasked
  have hNorm := packedFrobNormalize_refines m r f hr hfLen hfDef hirr hK hBound M hM t winMasked
    (by rw [hWinMask_eq]; exact hWinClean)
    (by rw [hUnpackMasked]; exact hVt)
    (by rw [hUnpackMasked]; exact hNt)
    (by rw [hUnpackMasked]; exact hKeyEq)
  dsimp only
  intro idx
  unfold packedDecode klTruncDecode
  have hrle' : K + 2 * ((N - K) / 2) ≤ N := hrle
  simp only [hrle', ↓reduceDIte]
  rw [oreQDivBacksubPacked_eq m f hfLen hirr hm K ((N - K) / 2) hBound]
  dsimp only
  have hNormEq : unpackPair f hfLen hirr (t + 1) (K + t)
      (packedFrobNormalize m r f hfLen hirr K t t winMasked) =
      frobNormalize t t (klTruncSelectWin (klTruncRun g rVec K t rUsed hrle')) := by
    rw [hTrWin.1, ← hUnpackMasked]
    exact hNorm.2
  change oreQDivBacksub m K t
      (unpackPair f hfLen hirr (t + 1) (K + t)
        (packedFrobNormalize m r f hfLen hirr K t t winMasked)).V
      (unpackPair f hfLen hirr (t + 1) (K + t)
        (packedFrobNormalize m r f hfLen hirr K t t winMasked)).N idx =
    oreQDivBacksub m K t
      (frobNormalize t t (klTruncSelectWin (klTruncRun g rVec K t rUsed hrle'))).V
      (frobNormalize t t (klTruncSelectWin (klTruncRun g rVec K t rUsed hrle'))).N idx
  rw [hNormEq]

/-! ## 7. Concrete Production & Test `DFR = 0` Instantiations + Live Witness -/

/-- **CONCRETE PACKED 4-WORD `DFR = 0` (GF(2^{151})/0x9, `[150, 2], t = 74`, `Aliquot-v5/v6`):** -/
theorem packedDecode151_exact_zero_dfr
    (M : Nat → GF2_151) (hM : HasDegLe M 1)
    (e : Fin 150 → GF2_151) (he : HasRankAtMost 74 e) :
    IsMRDCode 150 2 (GabidulinCode gBasis150 2) ∧
    ∀ idx : Nat,
      packedDecode 151 r0x9 polyF151 polyF151_len polyF151_irreducible (by decide) 2
        gBasis150 (fun i => gabidulinEncode gBasis150 2 M i + e i) idx = M idx := by
  have hind : F2LinIndep gBasis150 :=
    gfBasis_f2LinIndep polyF151 polyF151_irreducible 150 (by rw [polyF151_len]; decide)
  have hBridge := gf2_151_gabidulin_150_2_concrete_mrd_bridge M hM e he
  have hEq := packedDecode_eq_klTruncDecode 151 r0x9 polyF151 r0x9_len_151 polyF151_len
    polyF151_eq_tap polyF151_irreducible (by decide) 2 (by decide) (by decide) (by decide)
    gBasis150 hind M hM e he
  exact ⟨hBridge.1, fun idx => (hEq idx).trans (hBridge.2.2.1 idx)⟩

/-- **CONCRETE FAST-PATH PACKED `DFR = 0` (`bsSq151Fast`, `GF(2^{151})/0x9`, `[150, 2], t = 74`):** -/
theorem packedDecode151Fast_exact_zero_dfr
    (M : Nat → GF2_151) (hM : HasDegLe M 1)
    (e : Fin 150 → GF2_151) (he : HasRankAtMost 74 e) :
    IsMRDCode 150 2 (GabidulinCode gBasis150 2) ∧
    ∀ idx : Nat,
      packedDecode151Fast 2 gBasis150 (fun i => gabidulinEncode gBasis150 2 M i + e i) idx = M idx := by
  have h := packedDecode151_exact_zero_dfr M hM e he
  refine ⟨h.1, fun idx => ?_⟩
  rw [packedDecode151Fast_eq_packedDecode]
  exact h.2 idx

/-- **CONCRETE `Aliquot-v6-Dual-Cat1` `K = 1 ↪ [150, 2]` PACKED `DFR = 0` SUBCODE:** -/
theorem packedDecode151_cat1_k1_subcode_zero_dfr
    (m₀ : GF2_151) (e : Fin 150 → GF2_151) (he : HasRankAtMost 74 e) :
    let M1 : Nat → GF2_151 := fun k => if k = 0 then m₀ else 0
    let rVec : Fin 150 → GF2_151 := fun i => gabidulinEncode gBasis150 2 M1 i + e i;
    (packedDecode 151 r0x9 polyF151 polyF151_len polyF151_irreducible (by decide) 2 gBasis150 rVec 0 = m₀ ∧
     packedDecode 151 r0x9 polyF151 polyF151_len polyF151_irreducible (by decide) 2 gBasis150 rVec 1 = 0) ∧
    (packedDecode151Fast 2 gBasis150 rVec 0 = m₀ ∧
     packedDecode151Fast 2 gBasis150 rVec 1 = 0) := by
  let M1 : Nat → GF2_151 := fun k => if k = 0 then m₀ else 0
  have hM1 : HasDegLe M1 1 := fun k hk => by simp [M1, show k ≠ 0 by omega]
  have hDec := packedDecode151_exact_zero_dfr M1 hM1 e he
  have hFast := packedDecode151Fast_exact_zero_dfr M1 hM1 e he
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [M1] using hDec.2 0
  · simpa [M1] using hDec.2 1
  · simpa [M1] using hFast.2 0
  · simpa [M1] using hFast.2 1

/-- **CONCRETE PACKED 4-WORD `DFR = 0` (`GF(2^{173})/0x125`, `[168, 2], t = 83`, `CompactPK` & `StdE2`):** -/
theorem packedDecode173_exact_zero_dfr
    (M : Nat → GF2_173) (hM : HasDegLe M 1)
    (e : Fin 168 → GF2_173) (he : HasRankAtMost 83 e) :
    IsMRDCode 168 2 (GabidulinCode gBasis168 2) ∧
    ∀ idx : Nat,
      packedDecode 173 r173 polyF173 polyF173_len polyF173_irreducible (by decide) 2
        gBasis168 (fun i => gabidulinEncode gBasis168 2 M i + e i) idx = M idx := by
  have hind : F2LinIndep gBasis168 :=
    gfBasis_f2LinIndep polyF173 polyF173_irreducible 168 (by rw [polyF173_len]; decide)
  have hBridge := gf2_173_gabidulin_168_2_concrete_mrd_bridge M hM e he
  have hEq := packedDecode_eq_klTruncDecode 173 r173 polyF173 r173_len polyF173_len
    polyF173_eq_tap polyF173_irreducible (by decide) 2 (by decide) (by decide) (by decide)
    gBasis168 hind M hM e he
  exact ⟨hBridge.1, fun idx => (hEq idx).trans (hBridge.2.2 idx)⟩

/-- **CONCRETE PACKED 4-WORD `DFR = 0` (`Aliquot-Rank-v7-Bal-Lane4` over `GF(2^{173})/0x125`):**
    Connects `AliquotZeroDFR.rankV7BalLane4` & `aliquot_rank_v7_bal_lane4_verified` (`m = 173, n = 44,
    k = 51, d = (9, 8, 11), L = (8, 21), N = 168, t = 83, 9*8+11 = 83 ≤ 83`) directly to
    `packedDecode173_exact_zero_dfr`: for ANY decryption error matrices `R·E_A + E_1·X + E_2`
    (`21 × 8`, row-major `L_B × L_A`) spanning `(F_A F_B + F_2)` of rank `≤ 83`, the packed 4-word
    bit-sliced decoder recovers the entire Gabidulin payload `M` with `DFR = 0`! -/
theorem packedDecode173_rank_v7_bal_lane4_zero_dfr
    (bA : Fin 9 → GF2_173) (bB : Fin 8 → GF2_173) (b2 : Fin 11 → GF2_173)
    (R : Fin 21 → Fin 51 → GF2_173) (EA : Fin 51 → Fin 8 → GF2_173)
    (E1 : Fin 21 → Fin 44 → GF2_173) (X : Fin 44 → Fin 8 → GF2_173)
    (E2 : Fin 21 → Fin 8 → GF2_173)
    (hR : ∀ i r, InF2Span bB (R i r))
    (hEA : ∀ r j, InF2Span bA (EA r j))
    (hE1 : ∀ i r, InF2Span bB (E1 i r))
    (hX : ∀ r j, InF2Span bA (X r j))
    (hE2 : ∀ i j, InF2Span b2 (E2 i j))
    (M : Nat → GF2_173) (hM : HasDegLe M 1) :
    let e : Fin 168 → GF2_173 := fun idx =>
      let i : Fin 21 := ⟨idx.val / 8, by omega⟩
      let j : Fin 8 := ⟨idx.val % 8, by omega⟩
      (algDot (R i) (fun r => EA r j) + algDot (E1 i) (fun r => X r j)) + E2 i j
    rankV7BalLane4.errDimBound ≤ rankV7BalLane4.tgab ∧
    IsMRDCode 168 2 (GabidulinCode gBasis168 2) ∧
    HasRankAtMost 83 e ∧
    ∀ idx : Nat,
      packedDecode 173 r173 polyF173 polyF173_len polyF173_irreducible (by decide) 2
        gBasis168 (fun q => gabidulinEncode gBasis168 2 M q + e q) idx = M idx := by
  have hv7 := aliquot_rank_v7_bal_lane4_verified
  have he_rank := (hv7.2 bA bB b2 R R EA EA E1 E1 X X E2 E2
    (fun i r => ⟨hR i r, hR i r⟩) (fun r j => ⟨hEA r j, hEA r j⟩)
    (fun i r => ⟨hE1 i r, hE1 i r⟩) (fun r j => ⟨hX r j, hX r j⟩)
    (fun i j => ⟨hE2 i j, hE2 i j⟩)).1
  have hDec := packedDecode173_exact_zero_dfr M hM _ he_rank
  exact ⟨hv7.1.2.2.2.2.2.2.2.2.2.2.2.1, hDec.1, he_rank, hDec.2⟩

/-- **CONCRETE PACKED 4-WORD `DFR = 0` (`GF(2^{31})/0x9`, `[30, 9], t = 10`, Toy Profile, odd `N - K`):** -/
theorem packedDecode31_exact_zero_dfr
    (M : Nat → GF2_31) (hM : HasDegLe M 8)
    (e : Fin 30 → GF2_31) (he : HasRankAtMost 10 e) :
    IsMRDCode 30 9 (GabidulinCode gBasis30 9) ∧
    ∀ idx : Nat,
      packedDecode 31 r0x9 polyF31 polyF31_len polyF31_irreducible (by decide) 9
        gBasis30 (fun i => gabidulinEncode gBasis30 9 M i + e i) idx = M idx := by
  have hind : F2LinIndep gBasis30 :=
    gfBasis_f2LinIndep polyF31 polyF31_irreducible 30 (by rw [polyF31_len]; decide)
  have hBridge := gf2_31_gabidulin_30_9_concrete_mrd_bridge M hM e he
  have hEq := packedDecode_eq_klTruncDecode 31 r0x9 polyF31 r0x9_len polyF31_len
    polyF31_eq_tap polyF31_irreducible (by decide) 9 (by decide) (by decide) (by decide)
    gBasis30 hind M hM e he
  exact ⟨hBridge.1, fun idx => (hEq idx).trans (hBridge.2.2 idx)⟩

/-- **LIVE NON-ZERO-ERROR PACKED DECODER WITNESS (`GF(2^5)/(X^5+X^2+1)`, `[5, 2], t = 1`, `e ≠ 0`, `elim = true`):**
    Proves `packedDecode 5` recovers `M = (1 + X, X^2)` from a rank-1 corrupted codeword! -/
theorem packedDecode_gf2_5_live_verified :
    let g : Fin 5 → GF2_5 := gfBasis polyF5 polyF5_irreducible.1 5 (by decide)
    let m0 : GF2_5 := g ⟨0, by decide⟩ + g ⟨1, by decide⟩
    let m1 : GF2_5 := g ⟨2, by decide⟩
    let M : Nat → GF2_5 := fun k => if k = 0 then m0 else if k = 1 then m1 else 0
    let eVal : GF2_5 := g ⟨0, by decide⟩ + g ⟨3, by decide⟩
    let e : Fin 5 → GF2_5 := fun i => if i.val = 1 ∨ i.val = 3 then eVal else 0
    let rVec : Fin 5 → GF2_5 := fun i => gabidulinEncode g 2 M i + e i
    let mHat := packedDecode 5 r5 polyF5 polyF5_len polyF5_irreducible (by decide) 2 g rVec;
    e ⟨1, by decide⟩ ≠ 0 ∧ mHat 0 = m0 ∧ mHat 1 = m1 := by
  let g : Fin 5 → GF2_5 := gfBasis polyF5 polyF5_irreducible.1 5 (by decide)
  let m0 : GF2_5 := g ⟨0, by decide⟩ + g ⟨1, by decide⟩
  let m1 : GF2_5 := g ⟨2, by decide⟩
  let M : Nat → GF2_5 := fun k => if k = 0 then m0 else if k = 1 then m1 else 0
  let eVal : GF2_5 := g ⟨0, by decide⟩ + g ⟨3, by decide⟩
  let e : Fin 5 → GF2_5 := fun i => if i.val = 1 ∨ i.val = 3 then eVal else 0
  let rVec : Fin 5 → GF2_5 := fun i => gabidulinEncode g 2 M i + e i
  have hLive := gf2_5_nonzero_error_live_decode_verified
  have hExecEq := klTruncDecodeExec_eq_klTruncDecode 5 2 g rVec
  have hind : F2LinIndep g :=
    gfBasis_f2LinIndep polyF5 polyF5_irreducible 5 (by rw [polyF5_len]; decide)
  have hM : HasDegLe M 1 := fun k hk => by
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [M, h0, h1]
  have he : HasRankAtMost 1 e := by
    refine ⟨fun _ => eVal, fun i => ?_⟩
    by_cases hc : i.val = 1 ∨ i.val = 3
    · have hi : e i = eVal := by simp [e, hc]
      rw [hi]
      exact inF2Span_basis_elem (fun _ : Fin 1 => eVal) ⟨0, Nat.zero_lt_succ 0⟩
    · have hi : e i = 0 := by simp [e, hc]
      rw [hi]
      exact inF2Span_zero (fun _ : Fin 1 => eVal)
  have hEq := packedDecode_eq_klTruncDecode 5 r5 polyF5 r5_len polyF5_len polyF5_eq_tap
    polyF5_irreducible (by decide) 2 (by decide) (by decide) (by decide) g hind M hM e he
  refine ⟨hLive.1, ?_, ?_⟩
  · rw [hEq 0, ← congrFun hExecEq 0]
    exact hLive.2.1
  · rw [hEq 1, ← congrFun hExecEq 1]
    exact hLive.2.2

end InkPoolProofs.Bridge4Packed

