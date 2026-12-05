import Proofs.ThirteenCrossingHintedProfiles.Profile652Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed652_2 : ordersFromReflectedLastSeeds 3 [6, 5, 2] seeds652_2 =
    (orders652.drop 13).take 23 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
