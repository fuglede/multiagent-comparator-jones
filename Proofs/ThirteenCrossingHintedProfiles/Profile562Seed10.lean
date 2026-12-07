import Proofs.ThirteenCrossingHintedProfiles.Profile562Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed562_10 : ordersFromReflectedLastSeeds 3 [5, 6, 2] seeds562_10 =
    (orders562.drop 175).take 37 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
