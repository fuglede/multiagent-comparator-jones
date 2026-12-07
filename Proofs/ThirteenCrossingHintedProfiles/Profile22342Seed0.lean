import Proofs.ThirteenCrossingHintedProfiles.Profile22342Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed22342_0 : ordersFromReflectedSeeds 5 3 [2, 2, 3, 4, 2] seeds22342_0 =
    (orders22342.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
