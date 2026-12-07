import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order17Data

namespace Jones.FourteenCrossing.SevenFrontier.Order17

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem declared_eq : sevenWordsWithoutCodes order codes = declared := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order17
