import Proofs.FourteenCrossingProfiles.FiveFrontier5522.Inputs

namespace Jones.FourteenCrossing.FiveFrontier5522

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings90_checked :
    ((kept.drop 90).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5522
