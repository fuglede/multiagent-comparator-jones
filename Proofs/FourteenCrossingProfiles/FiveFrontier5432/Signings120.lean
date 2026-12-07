import Proofs.FourteenCrossingProfiles.FiveFrontier5432.Inputs

namespace Jones.FourteenCrossing.FiveFrontier5432

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signings120_checked :
    ((kept.drop 120).take 2).all (FiveBandCases.checkOrder hints replayCodes) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5432
