import Proofs.ThirteenCrossingHintedProfiles.Profile733Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed733_0 : ordersFromReflectedLastSeeds 3 [7, 3, 3] seeds733_0 =
    (orders733.drop 0).take 11 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
