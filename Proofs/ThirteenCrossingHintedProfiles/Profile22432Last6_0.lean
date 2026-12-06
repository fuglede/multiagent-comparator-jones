import Proofs.ThirteenCrossingHintedProfiles.Profile22432LastSeeds6

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromLast22432_6_0 : ordersFromReflectedLastSeeds 5 [2, 2, 4, 3, 2] lastSeeds22432_6_0 =
    (orders22432.drop 23).take 3 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
