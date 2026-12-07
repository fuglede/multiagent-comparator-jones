import Proofs.ThirteenCrossingHintedProfiles.Profile23242Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed23242_1 : ordersFromReflectedSeeds 5 3 [2, 3, 2, 4, 2] seeds23242_1 =
    (orders23242.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
