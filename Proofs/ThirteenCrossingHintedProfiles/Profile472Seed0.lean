import Proofs.ThirteenCrossingHintedProfiles.Profile472Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed472_0 : ordersFromReflectedLastSeeds 3 [4, 7, 2] seeds472_0 =
    (orders472.drop 0).take 1 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
