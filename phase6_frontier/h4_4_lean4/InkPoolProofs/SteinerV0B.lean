import InkPoolProofs.SteinerV0A

namespace InkPoolProofs.SteinerV0B

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerV0A

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem v0b_bounded_hi :
    fastBoundedList [certP_19, certP_20, certP_21, certP_22, certP_23, certP_24,
                     certP_25, certP_26, certP_27, certP_28, certP_29, certP_30] = true ∧
    fastBoundedList [certU_19, certU_20, certU_21, certU_22, certU_23, certU_24,
                     certU_25, certU_26, certU_27, certU_28, certU_29] = true := by
  decide

end InkPoolProofs.SteinerV0B
