import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order18Data

namespace Jones.FourteenCrossing.SevenFrontier.Order18

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice0 : checkSevenPackedSlice order declared (0, 15) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order18
