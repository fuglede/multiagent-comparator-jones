import Proofs.ThirteenCrossingHintedProfiles.Profile652Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed652_6 : ordersFromReflectedLastSeeds 3 [6, 5, 2] seeds652_6 =
    (orders652.drop 101).take 17 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
