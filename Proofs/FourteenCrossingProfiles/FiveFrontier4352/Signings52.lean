import Proofs.FourteenCrossingProfiles.FiveFrontier4352.Inputs

namespace Jones.FourteenCrossing.FiveFrontier4352

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings52_checked :
    ((kept.drop 52).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4352
