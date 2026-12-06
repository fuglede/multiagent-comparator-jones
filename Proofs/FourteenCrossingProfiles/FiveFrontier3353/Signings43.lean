import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3353

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings43_checked :
    ((kept.drop 43).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353
