import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3344

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stems18_checked :
    checkFiveStemOrders profile (exclusions ++ kept) (18, 6) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3344
