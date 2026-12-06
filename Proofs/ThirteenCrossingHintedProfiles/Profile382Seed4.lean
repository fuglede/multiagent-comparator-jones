import Proofs.ThirteenCrossingHintedProfiles.Profile382Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed382_4 : ordersFromReflectedLastSeeds 3 [3, 8, 2] seeds382_4 =
    (orders382.drop 29).take 19 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
