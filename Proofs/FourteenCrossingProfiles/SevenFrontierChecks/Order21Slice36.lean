import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order21Data

namespace Jones.FourteenCrossing.SevenFrontier.Order21

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice36 : checkSevenPackedSlice order declared (36, 12) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order21
