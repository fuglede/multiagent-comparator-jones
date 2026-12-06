import Proofs.ThirteenCrossingHintedProfiles.Profile553Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed553_0 : ordersFromReflectedLastSeeds 3 [5, 5, 3] seeds553_0 =
    (orders553.drop 0).take 15 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
