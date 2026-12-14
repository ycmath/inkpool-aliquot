import InkPoolProofs.SteinerKDefs

namespace InkPoolProofs.SteinerVerify5

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem verify_chunk5_octaves_27_30_and_D29 :
    checkPSteps [certP_27, certP_28, certP_29, certP_30] = true ∧
    checkUSteps [certP_27, certP_28, certP_29]
                [certU_27, certU_28, certU_29] = true ∧
    checkDyadic9
      certU_26 certU_27 certU_28
      certP_26 certP_27 certP_28 certP_29
      certD29_hm1_0_s2 certD29_hm2_0_s3 certD29_hm2_1_s3 certD29_hm1_2_s3 certD29_hm1_3_s3
      certD29_leaf0 certD29_leaf1 certD29_leaf2 certD29_leaf3 = true := by
  decide

end InkPoolProofs.SteinerVerify5
