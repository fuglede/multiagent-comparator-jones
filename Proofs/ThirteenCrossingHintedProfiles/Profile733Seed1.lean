import Proofs.ThirteenCrossingHintedProfiles.Profile733Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed733_1 : ordersFromReflectedLastSeeds 3 [7, 3, 3] seeds733_1 =
    (orders733.drop 11).take 9 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
