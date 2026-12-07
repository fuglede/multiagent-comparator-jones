import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order9Data

namespace Jones.FourteenCrossing.SevenFrontier.Order9

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice45 : checkSevenPackedSlice order declared (45, 7) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order9
