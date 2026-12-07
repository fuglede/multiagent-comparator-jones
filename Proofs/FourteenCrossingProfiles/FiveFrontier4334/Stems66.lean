import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Inputs

namespace Jones.FourteenCrossing.FiveFrontier4334

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems66_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (66, 4) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4334
