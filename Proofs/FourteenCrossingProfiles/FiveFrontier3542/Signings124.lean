import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3542

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings124_checked :
    ((kept.drop 124).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542
