import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Signings528Inputs

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings528Inputs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice1_checked : checkFiveSigningInputSlice cachedHints listed order (512, 512) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings528Inputs
