import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order30Data

namespace Jones.FourteenCrossing.SevenFrontier.Order30

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice0 : checkSevenPackedSlice order declared (0, 16) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order30
