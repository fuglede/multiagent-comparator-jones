import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order29Data

namespace Jones.FourteenCrossing.SevenFrontier.Order29

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice21 : checkSevenPackedSlice order declared (21, 8) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order29
