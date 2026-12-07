import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Signings160Inputs

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings160Inputs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice6_checked : checkFiveSigningInputSlice cachedHints listed order (1536, 256) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings160Inputs
