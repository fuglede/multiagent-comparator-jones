import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order10Data

namespace Jones.FourteenCrossing.SevenFrontier.Order10

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice45 : checkSevenPackedSlice order declared (45, 15) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order10
