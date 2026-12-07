import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3542

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings504_checked :
    ((kept.drop 504).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542
