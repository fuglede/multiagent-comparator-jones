import Proofs.ThirteenCrossingHintedProfiles.Profile24232Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed24232_6 : ordersFromReflectedSeeds 5 3 [2, 4, 2, 3, 2] seeds24232_6 =
    (orders24232.drop 23).take 14 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
