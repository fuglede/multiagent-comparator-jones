import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Signings150Inputs

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings150Inputs

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice0_checked : checkFiveSigningInputSlice cachedHints listed order (0, 512) = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings150Inputs
