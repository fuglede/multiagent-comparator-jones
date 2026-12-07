import Proofs.ThirteenCrossingHintedProfiles.Profile373Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed373_2 : ordersFromReflectedLastSeeds 3 [3, 7, 3] seeds373_2 =
    (orders373.drop 17).take 1 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
