import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3254

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems12_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (12, 2) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3254
