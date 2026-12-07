import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs

namespace Jones.FourteenCrossing.FiveFrontier3443

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings228_checked :
    ((kept.drop 228).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443
