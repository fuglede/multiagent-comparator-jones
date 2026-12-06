import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3353

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings222_checked :
    ((kept.drop 222).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353
