import InkPoolProofs.SteinerKDefs

namespace InkPoolProofs.SteinerV0C

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem v0c_octaves_0_10 :
    checkPSteps [certP_0, certP_1, certP_2, certP_3, certP_4, certP_5, certP_6, certP_7, certP_8, certP_9, certP_10] = true ∧
    checkUSteps [certP_0, certP_1, certP_2, certP_3, certP_4, certP_5, certP_6, certP_7, certP_8, certP_9, certP_10]
                [certU_0, certU_1, certU_2, certU_3, certU_4, certU_5, certU_6, certU_7, certU_8, certU_9, certU_10] = true := by
  decide

end InkPoolProofs.SteinerV0C
