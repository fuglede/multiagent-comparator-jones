import Proofs.ThirteenCrossingHintedProfiles.Profile535Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed535_1 : ordersFromReflectedLastSeeds 3 [5, 3, 5] seeds535_1 =
    (orders535.drop 9).take 15 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
