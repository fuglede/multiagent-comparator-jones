import Proofs.FourteenCrossingProfiles.FiveFrontier5432.Inputs

namespace Jones.FourteenCrossing.FiveFrontier5432

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings136_checked :
    ((kept.drop 136).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5432
