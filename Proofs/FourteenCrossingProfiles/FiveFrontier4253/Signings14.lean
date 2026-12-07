import Proofs.FourteenCrossingProfiles.FiveFrontier4253.Inputs

namespace Jones.FourteenCrossing.FiveFrontier4253

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings14_checked :
    ((kept.drop 14).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4253
