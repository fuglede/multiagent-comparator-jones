import Proofs.ThirteenCrossingHintedProfiles.Profile32233Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed32233_1 : ordersFromReflectedSeeds 5 3 [3, 2, 2, 3, 3] seeds32233_1 =
    (orders32233.drop 0).take 33 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
