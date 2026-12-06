import Proofs.ThirteenCrossingHintedProfiles.Profile472Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed472_7 : ordersFromReflectedLastSeeds 3 [4, 7, 2] seeds472_7 =
    (orders472.drop 92).take 27 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
