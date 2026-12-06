import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3452

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings191_checked :
    ((kept.drop 191).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452
