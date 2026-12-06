import Proofs.ThirteenCrossingHintedProfiles.Profile373Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed373_3 : ordersFromReflectedLastSeeds 3 [3, 7, 3] seeds373_3 =
    (orders373.drop 18).take 27 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
