import Proofs.ThirteenCrossingHintedProfiles.Profile22252Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed22252_0 : ordersFromReflectedSeeds 5 3 [2, 2, 2, 5, 2] seeds22252_0 =
    (orders22252.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
