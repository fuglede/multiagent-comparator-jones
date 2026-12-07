import Proofs.ThirteenCrossingHintedProfiles.Profile472Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed472_1 : ordersFromReflectedLastSeeds 3 [4, 7, 2] seeds472_1 =
    (orders472.drop 1).take 8 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
