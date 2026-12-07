import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order8Data

namespace Jones.FourteenCrossing.SevenFrontier.Order8

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice60 : checkSevenPackedSlice order declared (60, 3) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order8
