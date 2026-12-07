import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings41Inputs

namespace Jones.FourteenCrossing.FiveFrontier2552.Signings41Inputs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice1_checked : checkFiveSigningInputSlice cachedHints listed order (256, 256) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552.Signings41Inputs
