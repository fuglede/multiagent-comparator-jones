import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Inputs

namespace Jones.FourteenCrossing.FiveFrontier2543

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings18_checked :
    ((kept.drop 18).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2543
