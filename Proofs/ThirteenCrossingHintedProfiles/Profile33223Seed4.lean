import Proofs.ThirteenCrossingHintedProfiles.Profile33223Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed33223_4 : ordersFromReflectedSeeds 5 3 [3, 3, 2, 2, 3] seeds33223_4 =
    (orders33223.drop 2).take 22 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
