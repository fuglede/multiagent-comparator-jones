import Proofs.FourteenCrossingProfiles.FiveFrontier5342.Inputs

namespace Jones.FourteenCrossing.FiveFrontier5342

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings104_checked :
    ((kept.drop 104).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5342
