import Proofs.ThirteenCrossingHintedProfiles.Profile382Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed382_3 : ordersFromReflectedLastSeeds 3 [3, 8, 2] seeds382_3 =
    (orders382.drop 18).take 11 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
