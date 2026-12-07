import Proofs.ThirteenCrossingHintedProfiles.Profile544Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed544_0 : ordersFromReflectedLastSeeds 3 [5, 4, 4] seeds544_0 =
    (orders544.drop 0).take 17 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
