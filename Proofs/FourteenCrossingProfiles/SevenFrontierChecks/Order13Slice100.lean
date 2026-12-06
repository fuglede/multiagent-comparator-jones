import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Data

namespace Jones.FourteenCrossing.SevenFrontier.Order13

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice100 : checkSevenPackedSlice order declared (100, 10) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order13
