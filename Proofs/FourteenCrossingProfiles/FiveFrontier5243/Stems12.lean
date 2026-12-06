import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Inputs

namespace Jones.FourteenCrossing.FiveFrontier5243

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems12_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (12, 6) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5243
