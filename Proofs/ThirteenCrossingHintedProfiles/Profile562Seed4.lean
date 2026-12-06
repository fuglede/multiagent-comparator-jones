import Proofs.ThirteenCrossingHintedProfiles.Profile562Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed562_4 : ordersFromReflectedLastSeeds 3 [5, 6, 2] seeds562_4 =
    (orders562.drop 38).take 12 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
