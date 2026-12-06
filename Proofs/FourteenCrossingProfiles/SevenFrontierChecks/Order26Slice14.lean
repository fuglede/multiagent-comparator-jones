import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order26Data

namespace Jones.FourteenCrossing.SevenFrontier.Order26

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slice14 : checkSevenPackedSlice order declared (14, 14) = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order26
