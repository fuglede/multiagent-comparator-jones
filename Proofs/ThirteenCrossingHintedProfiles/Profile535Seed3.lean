import Proofs.ThirteenCrossingHintedProfiles.Profile535Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed535_3 : ordersFromReflectedLastSeeds 3 [5, 3, 5] seeds535_3 =
    (orders535.drop 36).take 24 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
