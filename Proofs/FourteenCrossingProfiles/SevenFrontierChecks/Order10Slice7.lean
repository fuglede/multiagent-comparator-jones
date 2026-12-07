import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order10Data

namespace Jones.FourteenCrossing.SevenFrontier.Order10

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice7 : checkSevenPackedSlice order declared (7, 8) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order10
