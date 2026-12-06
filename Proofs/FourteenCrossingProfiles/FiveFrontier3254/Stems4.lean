import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3254

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems4_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (4, 4) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3254
