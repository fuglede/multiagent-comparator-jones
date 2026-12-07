import Proofs.ThirteenCrossingHintedProfiles.Profile733Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed733_2 : ordersFromReflectedLastSeeds 3 [7, 3, 3] seeds733_2 =
    (orders733.drop 20).take 13 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
