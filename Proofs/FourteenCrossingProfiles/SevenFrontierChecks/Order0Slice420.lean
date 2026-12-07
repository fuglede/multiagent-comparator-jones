import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order0Data

namespace Jones.FourteenCrossing.SevenFrontier.Order0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice420 : checkSevenPackedSlice order declared (420, 44) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order0
