import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Data

namespace Jones.FourteenCrossing.SevenFrontier.Order15

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice40 : checkSevenPackedSlice order declared (40, 10) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order15
