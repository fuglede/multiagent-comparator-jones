import Proofs.ThirteenCrossingHintedProfiles.Profile22432LastSeeds5

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromLast22432_5_3 : ordersFromReflectedLastSeeds 5 [2, 2, 4, 3, 2] lastSeeds22432_5_3 =
    (orders22432.drop 16).take 7 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
