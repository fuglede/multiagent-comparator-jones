import Proofs.ThirteenCrossingHintedProfiles.Profile562Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed562_0 : ordersFromReflectedLastSeeds 3 [5, 6, 2] seeds562_0 =
    (orders562.drop 0).take 5 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
