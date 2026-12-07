import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order19Data

namespace Jones.FourteenCrossing.SevenFrontier.Order19

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice12 : checkSevenPackedSlice order declared (12, 12) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order19
