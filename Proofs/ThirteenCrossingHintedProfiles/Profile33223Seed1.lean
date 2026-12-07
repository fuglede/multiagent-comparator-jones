import Proofs.ThirteenCrossingHintedProfiles.Profile33223Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed33223_1 : ordersFromReflectedSeeds 5 3 [3, 3, 2, 2, 3] seeds33223_1 =
    (orders33223.drop 0).take 0 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
