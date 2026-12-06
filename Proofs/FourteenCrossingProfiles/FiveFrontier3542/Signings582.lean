import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3542

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings582_checked :
    ((kept.drop 582).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542
