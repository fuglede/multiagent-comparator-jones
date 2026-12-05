import Proofs.ThirteenCrossingHintedProfiles.Profile535Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed535_2 : ordersFromReflectedLastSeeds 3 [5, 3, 5] seeds535_2 =
    (orders535.drop 24).take 12 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
