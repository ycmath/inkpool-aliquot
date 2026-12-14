import InkPoolProofs.SteinerKDefs

namespace InkPoolProofs.SteinerVerify1

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem verify_chunk1_octaves_10_15 :
    checkPSteps [certP_10, certP_11, certP_12, certP_13, certP_14, certP_15] = true ∧
    checkUSteps [certP_10, certP_11, certP_12, certP_13, certP_14, certP_15]
                [certU_10, certU_11, certU_12, certU_13, certU_14, certU_15] = true := by
  decide

end InkPoolProofs.SteinerVerify1
