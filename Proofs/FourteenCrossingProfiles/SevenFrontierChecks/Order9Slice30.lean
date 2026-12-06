import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Data

namespace Jones.FourteenCrossing.SevenFrontier.Order9

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice30 : checkSevenPackedSlice order declared (30, 15) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order9
