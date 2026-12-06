import Proofs.ThirteenCrossingHintedProfiles.Profile454Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed454_4 : ordersFromReflectedLastSeeds 3 [4, 5, 4] seeds454_4 =
    (orders454.drop 59).take 16 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
