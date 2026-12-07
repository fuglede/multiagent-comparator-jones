import Proofs.ThirteenCrossingHintedProfiles.Profile544Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed544_1 : ordersFromReflectedLastSeeds 3 [5, 4, 4] seeds544_1 =
    (orders544.drop 17).take 28 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
