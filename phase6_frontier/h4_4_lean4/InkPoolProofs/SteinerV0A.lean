import InkPoolProofs.SteinerFPDefs

namespace InkPoolProofs.SteinerV0A

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs

def fastBoundedPoly : Poly → Bool
  | [] => true
  | x :: xs => Nat.beq (x >>> 128) 0 && fastBoundedPoly xs

def fastBoundedRows : PolyTbl → Bool
  | [] => true
  | r :: rs => Nat.ble r.length 117 && fastBoundedPoly r && fastBoundedRows rs

def fastBoundedTbl (tbl : PolyTbl) : Bool :=
  Nat.beq tbl.length 12 && fastBoundedRows tbl

def fastBoundedList : List PolyTbl → Bool
  | [] => true
  | t :: ts => fastBoundedTbl t && fastBoundedList ts

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem v0a_bounded_lo :
    fastBoundedList [certP_0, certP_1, certP_2, certP_3, certP_4, certP_5, certP_6, certP_7, certP_8, certP_9,
                     certP_10, certP_11, certP_12, certP_13, certP_14, certP_15, certP_16, certP_17, certP_18] = true ∧
    fastBoundedList [certU_0, certU_1, certU_2, certU_3, certU_4, certU_5, certU_6, certU_7, certU_8, certU_9,
                     certU_10, certU_11, certU_12, certU_13, certU_14, certU_15, certU_16, certU_17, certU_18] = true ∧
    checkTblLe certP_0 certU_0 = true ∧
    checkTblLe certP_1 certU_0 = true := by
  decide

end InkPoolProofs.SteinerV0A
