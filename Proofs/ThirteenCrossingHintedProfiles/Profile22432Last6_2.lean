import Proofs.ThirteenCrossingHintedProfiles.Profile22432LastSeeds6

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromLast22432_6_2 : ordersFromReflectedLastSeeds 5 [2, 2, 4, 3, 2] lastSeeds22432_6_2 =
    (orders22432.drop 31).take 8 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
