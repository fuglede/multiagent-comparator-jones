import Proofs.ThirteenCrossingHintedProfiles.Profile32332Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed32332_3 : ordersFromReflectedSeeds 5 3 [3, 2, 3, 3, 2] seeds32332_3 =
    (orders32332.drop 15).take 27 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
