import Proofs.ThirteenCrossingHintedProfiles.Profile562Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed562_8 : ordersFromReflectedLastSeeds 3 [5, 6, 2] seeds562_8 =
    (orders562.drop 116).take 27 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
