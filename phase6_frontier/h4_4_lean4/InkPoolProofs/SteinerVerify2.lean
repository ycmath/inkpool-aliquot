import InkPoolProofs.SteinerKDefs

namespace InkPoolProofs.SteinerVerify2

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem verify_chunk2_octaves_15_19_and_D19 :
    checkPSteps [certP_15, certP_16, certP_17, certP_18, certP_19] = true ∧
    checkUSteps [certP_15, certP_16, certP_17, certP_18, certP_19]
                [certU_15, certU_16, certU_17, certU_18, certU_19] = true ∧
    checkDyadic9
      certU_16 certU_17 certU_18
      certP_16 certP_17 certP_18 certP_19
      certD19_hm1_0_s2 certD19_hm2_0_s3 certD19_hm2_1_s3 certD19_hm1_2_s3 certD19_hm1_3_s3
      certD19_leaf0 certD19_leaf1 certD19_leaf2 certD19_leaf3 = true := by
  decide

end InkPoolProofs.SteinerVerify2
