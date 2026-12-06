import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings84Inputs

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings84Inputs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice5_checked : checkFiveSigningInputSlice cachedHints listed order (1280, 256) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings84Inputs
