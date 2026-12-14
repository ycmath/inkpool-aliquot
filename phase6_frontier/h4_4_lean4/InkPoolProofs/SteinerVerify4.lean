import InkPoolProofs.SteinerKDefs

namespace InkPoolProofs.SteinerVerify4

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem verify_chunk4_octaves_23_27 :
    checkPSteps [certP_23, certP_24, certP_25, certP_26, certP_27] = true ∧
    checkUSteps [certP_23, certP_24, certP_25, certP_26, certP_27]
                [certU_23, certU_24, certU_25, certU_26, certU_27] = true := by
  decide

end InkPoolProofs.SteinerVerify4
