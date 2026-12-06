import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Signings215Inputs

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings215Inputs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice1_checked : checkFiveSigningInputSlice cachedHints listed order (512, 512) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings215Inputs
