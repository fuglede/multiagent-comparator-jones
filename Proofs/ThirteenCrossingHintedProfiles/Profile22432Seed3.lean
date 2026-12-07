import Proofs.ThirteenCrossingHintedProfiles.Profile22432Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed22432_3 : ordersFromReflectedSeeds 5 3 [2, 2, 4, 3, 2] seeds22432_3 =
    (orders22432.drop 0).take 9 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
