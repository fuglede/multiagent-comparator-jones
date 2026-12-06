import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order12Data

namespace Jones.FourteenCrossing.SevenFrontier.Order12

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice50 : checkSevenPackedSlice order declared (50, 10) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order12
