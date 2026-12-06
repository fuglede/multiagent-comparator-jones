import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order28Data

namespace Jones.FourteenCrossing.SevenFrontier.Order28

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice0 : checkSevenPackedSlice order declared (0, 15) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order28
