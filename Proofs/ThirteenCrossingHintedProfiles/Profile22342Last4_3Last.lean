import Proofs.ThirteenCrossingHintedProfiles.Profile22342LastSeeds4

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromLast22342_4_3_last : ordersFromReflectedLastSeeds 5 [2, 2, 3, 4, 2] (lastSeeds22342_4_3.drop 3) =
    (orders22342.drop 54).take 9 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
