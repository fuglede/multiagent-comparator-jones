import Proofs.ThirteenCrossingHintedProfiles.Profile472Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed472_8 : ordersFromReflectedLastSeeds 3 [4, 7, 2] seeds472_8 =
    (orders472.drop 119).take 28 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
