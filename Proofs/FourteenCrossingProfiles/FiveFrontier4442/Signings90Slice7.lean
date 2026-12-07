import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Signings90Inputs

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings90Inputs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice7_checked : checkFiveSigningInputSlice cachedHints listed order (1792, 256) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings90Inputs
