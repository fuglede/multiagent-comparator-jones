import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Inputs

namespace Jones.FourteenCrossing.FiveFrontier4433

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings148_checked :
    ((kept.drop 148).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4433
