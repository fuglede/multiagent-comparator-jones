import Proofs.FourteenCrossingProfiles.FiveFrontier5522.Inputs

namespace Jones.FourteenCrossing.FiveFrontier5522

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings66_checked :
    ((kept.drop 66).take 1).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5522
