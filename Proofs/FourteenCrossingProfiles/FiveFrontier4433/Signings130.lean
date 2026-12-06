import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Inputs

namespace Jones.FourteenCrossing.FiveFrontier4433

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings130_checked :
    ((kept.drop 130).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4433
