import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22Data

namespace Jones.FourteenCrossing.SevenFrontier.Order22

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice15 : checkSevenPackedSlice order declared (15, 15) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order22
