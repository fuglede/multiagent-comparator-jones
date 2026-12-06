import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order32Data

namespace Jones.FourteenCrossing.SevenFrontier.Order32

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice14 : checkSevenPackedSlice order declared (14, 15) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order32
