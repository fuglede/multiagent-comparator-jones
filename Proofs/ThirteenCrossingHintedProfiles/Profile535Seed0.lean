import Proofs.ThirteenCrossingHintedProfiles.Profile535Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed535_0 : ordersFromReflectedLastSeeds 3 [5, 3, 5] seeds535_0 =
    (orders535.drop 0).take 9 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
