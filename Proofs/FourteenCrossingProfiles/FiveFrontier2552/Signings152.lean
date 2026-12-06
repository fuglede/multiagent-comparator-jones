import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Inputs

namespace Jones.FourteenCrossing.FiveFrontier2552

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings152_checked :
    ((kept.drop 152).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552
