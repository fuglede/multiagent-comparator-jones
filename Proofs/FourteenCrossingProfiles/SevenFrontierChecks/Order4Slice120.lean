import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order4Data

namespace Jones.FourteenCrossing.SevenFrontier.Order4

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice120 : checkSevenPackedSlice order declared (120, 60) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order4
