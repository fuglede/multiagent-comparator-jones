import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Signings10Inputs

namespace Jones.FourteenCrossing.FiveFrontier2552.Signings10Inputs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice2_checked : checkFiveSigningInputSlice cachedHints listed order (512, 256) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552.Signings10Inputs
