import Proofs.ThirteenCrossingHintedProfiles.Profile544Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed544_3 : ordersFromReflectedLastSeeds 3 [5, 4, 4] seeds544_3 =
    (orders544.drop 80).take 73 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
