import Proofs.ThirteenCrossingHintedProfiles.Profile32332Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed32332_2 : ordersFromReflectedSeeds 5 3 [3, 2, 3, 3, 2] seeds32332_2 =
    (orders32332.drop 0).take 15 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
