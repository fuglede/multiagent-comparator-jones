import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order8Data

namespace Jones.FourteenCrossing.SevenFrontier.Order8

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice52 : checkSevenPackedSlice order declared (52, 8) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order8
