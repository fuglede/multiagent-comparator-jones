import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order15Data

namespace Jones.FourteenCrossing.SevenFrontier.Order15

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice120 : checkSevenPackedSlice order declared (120, 1) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order15
