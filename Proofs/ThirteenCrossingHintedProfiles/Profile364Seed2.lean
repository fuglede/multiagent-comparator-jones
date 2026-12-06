import Proofs.ThirteenCrossingHintedProfiles.Profile364Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed364_2 : ordersFromReflectedLastSeeds 3 [3, 6, 4] seeds364_2 =
    (orders364.drop 23).take 13 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
