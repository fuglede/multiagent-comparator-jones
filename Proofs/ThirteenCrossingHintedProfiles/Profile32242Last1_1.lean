import Proofs.ThirteenCrossingHintedProfiles.Profile32242LastSeeds1

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromLast32242_1_1 : ordersFromReflectedLastSeeds 5 [3, 2, 2, 4, 2] lastSeeds32242_1_1 =
    (orders32242.drop 35).take 12 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
