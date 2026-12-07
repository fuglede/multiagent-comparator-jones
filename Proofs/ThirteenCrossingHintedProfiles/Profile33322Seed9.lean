import Proofs.ThirteenCrossingHintedProfiles.Profile33322Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed33322_9 : ordersFromReflectedSeeds 5 3 [3, 3, 3, 2, 2] seeds33322_9 =
    (orders33322.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
