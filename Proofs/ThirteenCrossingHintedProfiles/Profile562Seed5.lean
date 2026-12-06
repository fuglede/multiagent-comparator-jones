import Proofs.ThirteenCrossingHintedProfiles.Profile562Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed562_5 : ordersFromReflectedLastSeeds 3 [5, 6, 2] seeds562_5 =
    (orders562.drop 50).take 19 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
