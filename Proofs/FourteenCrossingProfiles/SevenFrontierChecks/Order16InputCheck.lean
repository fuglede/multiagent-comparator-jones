import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order16Data

namespace Jones.FourteenCrossing.SevenFrontier.Order16

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem declared_eq : sevenWordsWithoutCodes order codes = declared := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order16
