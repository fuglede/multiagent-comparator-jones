import Proofs.ThirteenCrossingHintedProfiles.Profile373Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed373_1 : ordersFromReflectedLastSeeds 3 [3, 7, 3] seeds373_1 =
    (orders373.drop 0).take 17 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
