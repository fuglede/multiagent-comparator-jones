import Proofs.ThirteenCrossingHintedProfiles.Profile32242Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed32242_0 : ordersFromReflectedSeeds 5 3 [3, 2, 2, 4, 2] seeds32242_0 =
    (orders32242.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
