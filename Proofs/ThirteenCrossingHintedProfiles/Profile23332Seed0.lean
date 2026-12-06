import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed23332_0 : ordersFromReflectedSeeds 5 3 [2, 3, 3, 3, 2] seeds23332_0 =
    (orders23332.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
