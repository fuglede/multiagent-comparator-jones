import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order20Data

namespace Jones.FourteenCrossing.SevenFrontier.Order20

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem declared_eq : sevenWordsWithoutCodes order codes = declared := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order20
