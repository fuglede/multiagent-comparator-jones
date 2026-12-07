import Proofs.ThirteenCrossingHintedProfiles.Profile472Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed472_9 : ordersFromReflectedLastSeeds 3 [4, 7, 2] seeds472_9 =
    (orders472.drop 147).take 12 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
