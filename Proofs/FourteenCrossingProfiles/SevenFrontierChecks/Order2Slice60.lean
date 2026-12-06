import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order2Data

namespace Jones.FourteenCrossing.SevenFrontier.Order2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice60 : checkSevenPackedSlice order declared (60, 57) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order2
