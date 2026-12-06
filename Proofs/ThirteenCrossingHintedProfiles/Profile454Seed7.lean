import Proofs.ThirteenCrossingHintedProfiles.Profile454Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed454_7 : ordersFromReflectedLastSeeds 3 [4, 5, 4] seeds454_7 =
    (orders454.drop 109).take 38 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
