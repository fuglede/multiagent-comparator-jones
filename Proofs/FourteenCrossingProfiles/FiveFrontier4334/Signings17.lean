import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Inputs

namespace Jones.FourteenCrossing.FiveFrontier4334

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings17_checked :
    ((kept.drop 17).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4334
