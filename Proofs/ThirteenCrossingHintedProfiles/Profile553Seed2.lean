import Proofs.ThirteenCrossingHintedProfiles.Profile553Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed553_2 : ordersFromReflectedLastSeeds 3 [5, 5, 3] seeds553_2 =
    (orders553.drop 36).take 38 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
