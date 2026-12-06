import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order19Data

namespace Jones.FourteenCrossing.SevenFrontier.Order19

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice24 : checkSevenPackedSlice order declared (24, 12) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order19
