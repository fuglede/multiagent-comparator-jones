import Proofs.ThirteenCrossingHintedProfiles.Profile22342LastSeeds3

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromLast22342_3_3 : ordersFromReflectedLastSeeds 5 [2, 2, 3, 4, 2] lastSeeds22342_3_3 =
    (orders22342.drop 12).take 11 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
