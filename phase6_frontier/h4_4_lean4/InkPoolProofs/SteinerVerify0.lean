import InkPoolProofs.SteinerV0A
import InkPoolProofs.SteinerV0B
import InkPoolProofs.SteinerV0C
import InkPoolProofs.SteinerV0D
import InkPoolProofs.SteinerV0E

set_option exponentiation.threshold 1024

namespace InkPoolProofs.SteinerVerify0

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs
open InkPoolProofs.SteinerFPDefs
open InkPoolProofs.SteinerV0A
open InkPoolProofs.SteinerV0B
open InkPoolProofs.SteinerV0C
open InkPoolProofs.SteinerV0D
open InkPoolProofs.SteinerV0E

theorem shiftRight128_beq_zero_eq (x : Nat) :
    Nat.beq (x >>> 128) 0 = Nat.ble (x + 1) limbBound := by
  have hlb : limbBound = 2 ^ 128 := by unfold limbBound; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.shiftRight_eq_div_pow, hlb]
  by_cases hlt : x < 2 ^ 128
  · rw [Nat.div_eq_of_lt hlt]
    have hble : Nat.ble (x + 1) (2 ^ 128) = true := Nat.ble_eq.mpr hlt
    rw [hble]; rfl
  · have hge : 2 ^ 128 ≤ x := by omega
    have hdiv_pos : 0 < x / (2 ^ 128) := Nat.div_pos hge (Nat.two_pow_pos 128)
    have hbeq : Nat.beq (x / (2 ^ 128)) 0 = false :=
      Bool.eq_false_iff.mpr (fun z => by have := Nat.beq_eq.mp z; omega)
    have hble : Nat.ble (x + 1) (2 ^ 128) = false :=
      Bool.eq_false_iff.mpr (fun z => by have := Nat.ble_eq.mp z; omega)
    rw [hbeq, hble]

theorem fastBoundedPoly_eq : ∀ xs : Poly, fastBoundedPoly xs = checkBoundedPoly xs
  | [] => rfl
  | x :: xs => by simp only [fastBoundedPoly, checkBoundedPoly, shiftRight128_beq_zero_eq, fastBoundedPoly_eq xs]

theorem fastBoundedRows_eq : ∀ rs : PolyTbl, fastBoundedRows rs = checkBoundedRows rs
  | [] => rfl
  | r :: rs => by simp only [fastBoundedRows, checkBoundedRows, fastBoundedPoly_eq, fastBoundedRows_eq rs]

theorem fastBoundedTbl_eq (t : PolyTbl) : fastBoundedTbl t = checkBoundedTbl t := by
  simp only [fastBoundedTbl, checkBoundedTbl, fastBoundedRows_eq]

theorem fastBoundedList_eq : ∀ ts : List PolyTbl, fastBoundedList ts = checkBoundedList ts
  | [] => rfl
  | t :: ts => by simp only [fastBoundedList, checkBoundedList, fastBoundedTbl_eq, fastBoundedList_eq ts]

theorem checkBoundedList_append : ∀ (xs ys : List PolyTbl),
    checkBoundedList (xs ++ ys) = (checkBoundedList xs && checkBoundedList ys)
  | [], _ => by simp [checkBoundedList]
  | x :: xs, ys => by
      simp only [List.cons_append, checkBoundedList, checkBoundedList_append xs ys, Bool.and_assoc]

theorem verify_v0_bounded :
    checkBoundedList certPAll = true ∧
    checkBoundedList certUAll = true ∧
    checkTblLe certP_0 certU_0 = true ∧
    checkTblLe certP_1 certU_0 = true := by
  have hP1 := v0a_bounded_lo.1
  have hU1 := v0a_bounded_lo.2.1
  have hP2 := v0b_bounded_hi.1
  have hU2 := v0b_bounded_hi.2
  rw [fastBoundedList_eq] at hP1 hU1 hP2 hU2
  have hP_split : certPAll =
      [certP_0, certP_1, certP_2, certP_3, certP_4, certP_5, certP_6, certP_7, certP_8, certP_9,
       certP_10, certP_11, certP_12, certP_13, certP_14, certP_15, certP_16, certP_17, certP_18] ++
      [certP_19, certP_20, certP_21, certP_22, certP_23, certP_24,
       certP_25, certP_26, certP_27, certP_28, certP_29, certP_30] := rfl
  have hU_split : certUAll =
      [certU_0, certU_1, certU_2, certU_3, certU_4, certU_5, certU_6, certU_7, certU_8, certU_9,
       certU_10, certU_11, certU_12, certU_13, certU_14, certU_15, certU_16, certU_17, certU_18] ++
      [certU_19, certU_20, certU_21, certU_22, certU_23, certU_24,
       certU_25, certU_26, certU_27, certU_28, certU_29] := rfl
  refine ⟨?_, ?_, v0a_bounded_lo.2.2.1, v0a_bounded_lo.2.2.2⟩
  · rw [hP_split, checkBoundedList_append, hP1, hP2]; rfl
  · rw [hU_split, checkBoundedList_append, hU1, hU2]; rfl

theorem verify_v0_octaves_0_10 :
    checkPSteps [certP_0, certP_1, certP_2, certP_3, certP_4, certP_5, certP_6, certP_7, certP_8, certP_9, certP_10] = true ∧
    checkUSteps [certP_0, certP_1, certP_2, certP_3, certP_4, certP_5, certP_6, certP_7, certP_8, certP_9, certP_10]
                [certU_0, certU_1, certU_2, certU_3, certU_4, certU_5, certU_6, certU_7, certU_8, certU_9, certU_10] = true :=
  v0c_octaves_0_10

theorem verify_v0_fp_tables :
    checkFPRangeS certFPAll = true ∧
    natListEqS (fpMaxTblS certFP_0 certFP_1) certFU_0 = true ∧
    checkFURangeS certFPAll certFUAll = true ∧
    checkFPLengths36 certFPAll = true ∧
    checkFPLengths36 certFUAll = true :=
  ⟨v0d_fp_tables_and_floors.1,
   v0d_fp_tables_and_floors.2.1,
   v0d_fp_tables_and_floors.2.2.1,
   v0d_fp_tables_and_floors.2.2.2.1,
   v0d_fp_tables_and_floors.2.2.2.2.1⟩

theorem walkPolyList_at (chk : PolyTbl → Bool) :
    ∀ (xs ys : List PolyTbl) (h : Nat),
      walkPolyList chk xs = true → h < xs.length →
      chk (getTblAt (xs ++ ys) h) = true
  | [], _, _, _, hh => absurd hh (Nat.not_lt_zero _)
  | _ :: _, _, 0, hw, _ => by
      simp only [walkPolyList, Bool.and_eq_true, List.cons_append, getTblAt] at hw ⊢
      exact hw.1
  | _ :: xs, ys, h + 1, hw, hh => by
      simp only [walkPolyList, Bool.and_eq_true, List.cons_append, getTblAt] at hw ⊢
      exact walkPolyList_at chk xs ys h hw.2 (by simp at hh; omega)

theorem walkFPList_at (chk : FPTbl → Bool) :
    ∀ (xs ys : List FPTbl) (h : Nat),
      walkFPList chk xs = true → h < xs.length →
      chk (getFPAt (xs ++ ys) h) = true
  | [], _, _, _, hh => absurd hh (Nat.not_lt_zero _)
  | _ :: _, _, 0, hw, _ => by
      simp only [walkFPList, Bool.and_eq_true, List.cons_append, getFPAt] at hw ⊢
      exact hw.1
  | _ :: xs, ys, h + 1, hw, hh => by
      simp only [walkFPList, Bool.and_eq_true, List.cons_append, getFPAt] at hw ⊢
      exact walkFPList_at chk xs ys h hw.2 (by simp at hh; omega)

theorem polyFloor20_at (h : Nat) (hh : h < 19) : checkAllPoly20S (getTblAt certUAll h) = true := by
  have hsplit : certUAll =
      [certU_0, certU_1, certU_2, certU_3, certU_4, certU_5, certU_6, certU_7, certU_8, certU_9,
       certU_10, certU_11, certU_12, certU_13, certU_14, certU_15, certU_16, certU_17, certU_18] ++
      [certU_19, certU_20, certU_21, certU_22, certU_23, certU_24,
       certU_25, certU_26, certU_27, certU_28, certU_29] := rfl
  rw [hsplit]
  exact walkPolyList_at checkAllPoly20S _ _ h v0e_poly_floors.1 (by simp; exact hh)

theorem polyFloor30_at (h : Nat) (hh : h < 29) : checkAllPoly30S (getTblAt certUAll h) = true := by
  have hsplit : certUAll =
      [certU_0, certU_1, certU_2, certU_3, certU_4, certU_5, certU_6, certU_7, certU_8, certU_9,
       certU_10, certU_11, certU_12, certU_13, certU_14, certU_15, certU_16, certU_17, certU_18, certU_19,
       certU_20, certU_21, certU_22, certU_23, certU_24, certU_25, certU_26, certU_27, certU_28] ++
      [certU_29] := rfl
  rw [hsplit]
  exact walkPolyList_at checkAllPoly30S _ _ h v0e_poly_floors.2.2.2.2.2.1 (by simp; exact hh)

theorem fpFloor20_at (h : Nat) (hh : h < 20) : fastAllFP20W (getFPAt certFUAll h) = true := by
  have hsplit : certFUAll =
      [certFU_0, certFU_1, certFU_2, certFU_3, certFU_4, certFU_5, certFU_6, certFU_7, certFU_8, certFU_9,
       certFU_10, certFU_11, certFU_12, certFU_13, certFU_14, certFU_15, certFU_16, certFU_17, certFU_18, certFU_19] ++
      [certFU_20, certFU_21, certFU_22, certFU_23, certFU_24,
       certFU_25, certFU_26, certFU_27, certFU_28, certFU_29] := rfl
  rw [hsplit]
  exact walkFPList_at fastAllFP20W _ _ h v0d_fp_tables_and_floors.2.2.2.2.2.1 (by simp; exact hh)

theorem fpFloor30_at (h : Nat) (hh : h < 30) : fastAllFP30W (getFPAt certFUAll h) = true := by
  have hsplit : certFUAll = certFUAll ++ [] := (List.append_nil _).symm
  have hlen : certFUAll.length = 30 := rfl
  rw [hsplit]
  exact walkFPList_at fastAllFP30W certFUAll [] h v0d_fp_tables_and_floors.2.2.2.2.2.2 (by omega)

end InkPoolProofs.SteinerVerify0
