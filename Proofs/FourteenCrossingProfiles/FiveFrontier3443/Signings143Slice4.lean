import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings143Inputs

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings143Inputs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice4_checked : checkFiveSigningInputSlice cachedHints listed order (1024, 256) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings143Inputs
