import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order13Data

namespace Jones.FourteenCrossing.SevenFrontier.Order13

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice60 : checkSevenPackedSlice order declared (60, 5) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order13
