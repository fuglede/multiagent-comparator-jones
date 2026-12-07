import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order11Data

namespace Jones.FourteenCrossing.SevenFrontier.Order11

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice7 : checkSevenPackedSlice order declared (7, 8) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order11
