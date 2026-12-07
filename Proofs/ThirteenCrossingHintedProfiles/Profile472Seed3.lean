import Proofs.ThirteenCrossingHintedProfiles.Profile472Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed472_3 : ordersFromReflectedLastSeeds 3 [4, 7, 2] seeds472_3 =
    (orders472.drop 20).take 9 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
