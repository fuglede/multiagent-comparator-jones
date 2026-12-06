import Proofs.ThirteenCrossingHintedProfiles.Profile382Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed382_6 : ordersFromReflectedLastSeeds 3 [3, 8, 2] seeds382_6 =
    (orders382.drop 73).take 41 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
