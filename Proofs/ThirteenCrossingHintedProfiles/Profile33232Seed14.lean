import Proofs.ThirteenCrossingHintedProfiles.Profile33232Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed33232_14 : ordersFromReflectedSeeds 5 3 [3, 3, 2, 3, 2] seeds33232_14 =
    (orders33232.drop 56).take 14 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
