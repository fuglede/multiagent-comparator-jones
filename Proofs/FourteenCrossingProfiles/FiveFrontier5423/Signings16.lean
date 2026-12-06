import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Inputs

namespace Jones.FourteenCrossing.FiveFrontier5423

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings16_checked :
    ((kept.drop 16).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5423
