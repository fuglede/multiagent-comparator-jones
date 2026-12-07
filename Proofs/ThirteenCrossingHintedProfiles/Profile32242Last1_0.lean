import Proofs.ThirteenCrossingHintedProfiles.Profile32242LastSeeds1

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromLast32242_1_0 : ordersFromReflectedLastSeeds 5 [3, 2, 2, 4, 2] lastSeeds32242_1_0 =
    (orders32242.drop 0).take 35 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
