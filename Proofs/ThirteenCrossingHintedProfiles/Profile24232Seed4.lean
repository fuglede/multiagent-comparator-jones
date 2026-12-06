import Proofs.ThirteenCrossingHintedProfiles.Profile24232Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed24232_4 : ordersFromReflectedSeeds 5 3 [2, 4, 2, 3, 2] seeds24232_4 =
    (orders24232.drop 7).take 4 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
