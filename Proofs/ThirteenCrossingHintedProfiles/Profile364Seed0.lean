import Proofs.ThirteenCrossingHintedProfiles.Profile364Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed364_0 : ordersFromReflectedLastSeeds 3 [3, 6, 4] seeds364_0 =
    (orders364.drop 0).take 11 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
