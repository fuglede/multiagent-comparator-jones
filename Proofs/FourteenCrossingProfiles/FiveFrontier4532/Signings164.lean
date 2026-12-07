import Proofs.FourteenCrossingProfiles.FiveFrontier4532.Inputs

namespace Jones.FourteenCrossing.FiveFrontier4532

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings164_checked :
    ((kept.drop 164).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4532
