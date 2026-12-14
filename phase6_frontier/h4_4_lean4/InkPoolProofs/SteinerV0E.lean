import InkPoolProofs.SteinerFPDefs

namespace InkPoolProofs.SteinerV0E

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerFPDefs

def walkPolyList (chk : PolyTbl → Bool) : List PolyTbl → Bool
  | [] => true
  | t :: ts => chk t && walkPolyList chk ts

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem v0e_poly_floors :
    walkPolyList checkAllPoly20S [certU_0, certU_1, certU_2, certU_3, certU_4, certU_5, certU_6, certU_7, certU_8, certU_9,
                                  certU_10, certU_11, certU_12, certU_13, certU_14, certU_15, certU_16, certU_17, certU_18] = true ∧
    checkAllPoly20S certD19_leaf0 = true ∧
    checkAllPoly20S certD19_leaf1 = true ∧
    checkAllPoly20S certD19_leaf2 = true ∧
    checkAllPoly20S certD19_leaf3 = true ∧
    walkPolyList checkAllPoly30S [certU_0, certU_1, certU_2, certU_3, certU_4, certU_5, certU_6, certU_7, certU_8, certU_9,
                                  certU_10, certU_11, certU_12, certU_13, certU_14, certU_15, certU_16, certU_17, certU_18, certU_19,
                                  certU_20, certU_21, certU_22, certU_23, certU_24, certU_25, certU_26, certU_27, certU_28] = true ∧
    checkAllPoly30S certD29_leaf0 = true ∧
    checkAllPoly30S certD29_leaf1 = true ∧
    checkAllPoly30S certD29_leaf2 = true ∧
    checkAllPoly30S certD29_leaf3 = true := by
  decide

end InkPoolProofs.SteinerV0E
