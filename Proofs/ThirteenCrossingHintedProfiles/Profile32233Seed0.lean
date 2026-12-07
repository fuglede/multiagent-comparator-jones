import Proofs.ThirteenCrossingHintedProfiles.Profile32233Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed32233_0 : ordersFromReflectedSeeds 5 3 [3, 2, 2, 3, 3] seeds32233_0 =
    (orders32233.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
