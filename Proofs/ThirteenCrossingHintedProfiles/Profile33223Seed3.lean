import Proofs.ThirteenCrossingHintedProfiles.Profile33223Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed33223_3 : ordersFromReflectedSeeds 5 3 [3, 3, 2, 2, 3] seeds33223_3 =
    (orders33223.drop 1).take 1 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
