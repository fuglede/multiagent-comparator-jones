import Proofs.ThirteenCrossingHintedProfiles.Profile42232Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed42232_1 : ordersFromReflectedSeeds 5 3 [4, 2, 2, 3, 2] seeds42232_1 =
    (orders42232.drop 0).take 14 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
