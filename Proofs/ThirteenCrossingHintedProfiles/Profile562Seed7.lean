import Proofs.ThirteenCrossingHintedProfiles.Profile562Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed562_7 : ordersFromReflectedLastSeeds 3 [5, 6, 2] seeds562_7 =
    (orders562.drop 94).take 22 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
