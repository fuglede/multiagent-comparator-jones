import Proofs.ThirteenCrossingHintedProfiles.Profile364Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed364_3 : ordersFromReflectedLastSeeds 3 [3, 6, 4] seeds364_3 =
    (orders364.drop 36).take 18 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
