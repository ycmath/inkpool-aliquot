import InkPoolProofs.SteinerKDefs

namespace InkPoolProofs.SteinerVerify3

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem verify_chunk3_octaves_19_23 :
    checkPSteps [certP_19, certP_20, certP_21, certP_22, certP_23] = true ∧
    checkUSteps [certP_19, certP_20, certP_21, certP_22, certP_23]
                [certU_19, certU_20, certU_21, certU_22, certU_23] = true := by
  decide

end InkPoolProofs.SteinerVerify3
